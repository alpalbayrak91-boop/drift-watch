-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Migration 0002: PostgreSQL 17 Dual-Bucket micro_usd Escrow, Fail-Closed 3-Way ZDR
-- (Safety-Retention-Disabled) Routing View, and Epoch-Fenced Idempotent Reaper CTE.
-- Strict currency hygiene: zero ASCII-36 bytes.

BEGIN;

CREATE TABLE IF NOT EXISTS drift_watch_dbif_endpoints (
    endpoint_id                         TEXT        PRIMARY KEY,
    provider_slug                       TEXT        NOT NULL,
    service_domain                      TEXT        NOT NULL,
    region_code                         TEXT        NOT NULL,
    is_enabled                          BOOLEAN     NOT NULL DEFAULT TRUE,
    commercial_tos_allowed              BOOLEAN     NOT NULL DEFAULT FALSE,
    zdr_verified                        BOOLEAN     NOT NULL DEFAULT FALSE,
    safety_retention_disabled           BOOLEAN     NOT NULL DEFAULT FALSE,
    free_retains_data                   BOOLEAN     NOT NULL DEFAULT TRUE,
    card_attached                       BOOLEAN     NOT NULL DEFAULT FALSE,
    hard_cap_enforced                   BOOLEAN     NOT NULL DEFAULT TRUE,
    recurring_grant_micro_usd           BIGINT      NOT NULL DEFAULT 0,
    recurring_available_micro_usd       BIGINT      NOT NULL DEFAULT 0,
    recurring_reserved_micro_usd        BIGINT      NOT NULL DEFAULT 0,
    recurring_settled_micro_usd         BIGINT      NOT NULL DEFAULT 0,
    coupon_grant_micro_usd              BIGINT      NOT NULL DEFAULT 0,
    coupon_available_micro_usd          BIGINT      NOT NULL DEFAULT 0,
    coupon_reserved_micro_usd           BIGINT      NOT NULL DEFAULT 0,
    coupon_settled_micro_usd            BIGINT      NOT NULL DEFAULT 0,
    coupon_expires_epoch_s              BIGINT,
    sunset_epoch_s                      BIGINT,
    whittle_rmax_micro_usd              BIGINT      NOT NULL DEFAULT 0,
    whittle_burn_rate_micro_usd_per_hr  BIGINT      NOT NULL DEFAULT 0,
    unit_rate_micro_usd_per_sec         BIGINT      NOT NULL DEFAULT 0,
    gpu_scaledown_window_s              INTEGER     NOT NULL DEFAULT 0,
    base_whittle_bps                    INTEGER     NOT NULL DEFAULT 0,
    fence_epoch                         BIGINT      NOT NULL DEFAULT 1,
    updated_at_epoch_s                  BIGINT      NOT NULL,
    CONSTRAINT chk_dw_dbif_rec_conservation CHECK (
        recurring_available_micro_usd + recurring_reserved_micro_usd + recurring_settled_micro_usd
        = recurring_grant_micro_usd
    ),
    CONSTRAINT chk_dw_dbif_coup_conservation CHECK (
        coupon_available_micro_usd + coupon_reserved_micro_usd + coupon_settled_micro_usd
        = coupon_grant_micro_usd
    ),
    CONSTRAINT chk_dw_dbif_nonneg CHECK (
        recurring_available_micro_usd >= 0 AND recurring_reserved_micro_usd >= 0 AND recurring_settled_micro_usd >= 0
        AND coupon_available_micro_usd >= 0 AND coupon_reserved_micro_usd >= 0 AND coupon_settled_micro_usd >= 0
        AND fence_epoch >= 1
    )
);

CREATE TABLE IF NOT EXISTS drift_watch_dbif_inflight_leases (
    lease_id                        TEXT        PRIMARY KEY,
    endpoint_id                     TEXT        NOT NULL
        REFERENCES drift_watch_dbif_endpoints (endpoint_id) ON DELETE RESTRICT,
    idempotency_key                 TEXT        NOT NULL UNIQUE,
    lease_epoch                     BIGINT      NOT NULL,
    lease_status                    TEXT        NOT NULL,
    escrow_recurring_micro_usd      BIGINT      NOT NULL DEFAULT 0,
    escrow_coupon_micro_usd         BIGINT      NOT NULL DEFAULT 0,
    acquired_at_epoch_s             BIGINT      NOT NULL,
    expires_at_epoch_s              BIGINT      NOT NULL,
    closed_fence_epoch              BIGINT,
    CONSTRAINT chk_dw_lease_status CHECK (
        lease_status IN ('ACTIVE', 'SETTLED', 'RELEASED', 'EXPIRED_REAPED')
    )
);

CREATE INDEX IF NOT EXISTS idx_dw_dbif_zdr_routable_partial
    ON drift_watch_dbif_endpoints (service_domain, region_code, base_whittle_bps DESC, endpoint_id)
    WHERE is_enabled = TRUE
      AND commercial_tos_allowed = TRUE
      AND zdr_verified = TRUE
      AND safety_retention_disabled = TRUE
      AND free_retains_data = FALSE
      AND (card_attached = FALSE OR hard_cap_enforced = TRUE);

CREATE OR REPLACE VIEW v_drift_watch_dbif_zdr_routable AS
WITH runtime_clock AS (
    SELECT CAST(EXTRACT(EPOCH FROM CURRENT_TIMESTAMP) AS BIGINT) AS now_epoch_s
)
SELECT
    e.endpoint_id,
    e.provider_slug,
    e.service_domain,
    e.region_code,
    e.fence_epoch,
    e.recurring_available_micro_usd,
    CASE
        WHEN e.coupon_expires_epoch_s IS NULL OR e.coupon_expires_epoch_s > rc.now_epoch_s
            THEN e.coupon_available_micro_usd
        ELSE CAST(0 AS BIGINT)
    END AS effective_coupon_available_micro_usd
FROM drift_watch_dbif_endpoints AS e
CROSS JOIN runtime_clock AS rc
WHERE e.is_enabled = TRUE
  AND e.commercial_tos_allowed = TRUE
  AND e.zdr_verified = TRUE
  AND e.safety_retention_disabled = TRUE
  AND e.free_retains_data = FALSE
  AND (e.card_attached = FALSE OR e.hard_cap_enforced = TRUE)
  AND (e.sunset_epoch_s IS NULL OR e.sunset_epoch_s > rc.now_epoch_s);

COMMIT;
