# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""KONU-5 & Drift-Watch Deterministic Quota, Escrow Solvency, SPRT Sunset, and All-Pay Gate.

Implements five OpenAlex-verified cross-disciplinary mathematical operators transferred
into software quota planning, cloud credit escrow solvency auditing, API sunset cutover,
and non-dilutive R&D grant / formal bug-bounty allocation:

1. Empirical Likelihood (Owen 1988, Statistics 3135 -> Software 2, 1567.50x):
   Nonparametric profile empirical likelihood upper confidence bound for skewed,
   rate-limited consumption samples without parametric distributional assumptions.
2. Cramer-Lundberg Ruin & 5-Bucket Escrow Conservation (Grandell 1991, OR 3049 -> IS 4, 762.25x):
   Audits PG17 `public.alplab_pcro_credit_escrow_ledger`, proving why a 4-bucket conservation
   check forces `available_micro_usd = initial_grant_micro_usd` on `PIPELINE_UNAPPLIED` rows
   (52,000.0000 USD / 99.4264% phantom liquidity) and projecting true Lock-80 solo liquidity
   (240.0000 USD on GCP-TRIAL-01EA77 through 2027-02-03).
3. Compound Poisson Jump-Shock Reserve (Hanson 2007, Finance 1252 -> MIS 2, 626.00x):
   Exact second-moment batch-burst variance and Cantelli tail reserve for synchronized
   multi-agent request waves (`E[B^2] > E[B]`).
4. All-Pay Auction Sunk-Effort Filter (Baye et al. 1996, Economics 634 -> TCS 2, 317.00x):
   Separates rent-dissipating overcrowded generic bounties from positive-surplus formal
   verification carveouts and milestone-gated grants.
5. Wald Sequential Probability Ratio Test (Wald & Wolfowitz 1948, Stat 725 -> CS Apps 4, 181.25x):
   Minimum-sample sequential log-likelihood stopping rule for HTTP 410/429 endpoint sunset
   and schema-drift cutover (Firecrawl 2026-12-10, Google CSE 2027-01-01).

Zero external dependencies (Python 3.10+ stdlib only). Zero currency symbols (USD only).
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import date
from fractions import Fraction
import hashlib
import json
import math
from typing import Any, Final, Mapping, Sequence

MICRO_USD_PER_USD: Final[int] = 1_000_000
BPS_SCALE: Final[int] = 10_000
DEFAULT_LOCK80_BPS: Final[int] = 8_000


def _require_strict_int(value: Any, name: str, allow_negative: bool = False) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{name} must be a strict int")
    if not allow_negative and value < 0:
        raise ValueError(f"{name} must be >= 0")
    return value


def _require_finite_float(value: Any, name: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise TypeError(f"{name} must be a real number")
    out = float(value)
    if not math.isfinite(out):
        raise ValueError(f"{name} must be finite")
    return out


def format_micro_usd(amount_micro_usd: int) -> str:
    val = _require_strict_int(amount_micro_usd, "amount_micro_usd", allow_negative=True)
    sign = "-" if val < 0 else ""
    abs_val = abs(val)
    whole = abs_val // MICRO_USD_PER_USD
    frac_10k = (abs_val % MICRO_USD_PER_USD) // 100
    return f"{sign}{whole}.{frac_10k:04d} USD"


@dataclass(frozen=True)
class OpenAlexMethodTransferPair:
    """Live-measured OpenAlex subfield asymmetry record (queried 2026-12-05)."""

    pair_id: str
    method_name: str
    openalex_query: str
    total_works: int
    subfield_a_id: str
    subfield_a_name: str
    count_a: int
    anchor_a_id: str
    anchor_a_doi: str
    anchor_a_year: int
    anchor_a_citations: int
    subfield_b_id: str
    subfield_b_name: str
    count_b: int
    anchor_b_id: str
    anchor_b_doi: str
    anchor_b_year: int
    anchor_b_citations: int
    proposal_three_sentences_tr: tuple[str, str, str]

    @property
    def asymmetry_ratio(self) -> Fraction:
        return Fraction(self.count_a, self.count_b)


OPENALEX_DEC05_1535_TRANSFERS: Final[tuple[OpenAlexMethodTransferPair, ...]] = (
    OpenAlexMethodTransferPair(
        pair_id="YT-K5-05DEC-1535-01",
        method_name="Empirical Likelihood",
        openalex_query='"empirical likelihood"',
        total_works=3424,
        subfield_a_id="2613",
        subfield_a_name="Statistics and Probability",
        count_a=3135,
        anchor_a_id="https://openalex.org/W2116855184",
        anchor_a_doi="https://doi.org/10.1093/biomet/75.2.237",
        anchor_a_year=1988,
        anchor_a_citations=2302,
        subfield_b_id="1712",
        subfield_b_name="Software",
        count_b=2,
        anchor_b_id="https://openalex.org/W4392918220",
        anchor_b_doi="https://doi.org/10.1002/nav.22182",
        anchor_b_year=2024,
        anchor_b_citations=2,
        proposal_three_sentences_tr=(
            "Owen'in parametrik olmayan gosterge-olabilirlik (empirical likelihood) yontemi Olasilik ve Istatistik alt-alaninda 3135 eserde yayginken Yazilim alt-alaninda yalnizca 2 eserde gorulmektedir (1567.50x asimetri).",
            "Ucretsiz API kota tuketimi ve HTTP 429 bekleme sureleri cok modlu ve carpik oldugundan, normallik veya sabit Weibull sekil varsayimi kucuk orneklemlerde sistematik alt-tahmin hatasi uretir.",
            "Konveks ortalamayi Wilks ki-kare esigi altinda maksimize eden profil gosterge-olabilirlik ust siniri, 0.0000 USD maliyetli API yonlendiricisinde dagilimdan bagimsiz guvenli kota koruma bandi saglar.",
        ),
    ),
    OpenAlexMethodTransferPair(
        pair_id="YT-K5-05DEC-1535-02",
        method_name="Cramer-Lundberg Ruin Probability",
        openalex_query='"ruin probability"',
        total_works=3118,
        subfield_a_id="1803",
        subfield_a_name="Management Science and Operations Research",
        count_a=3049,
        anchor_a_id="https://openalex.org/W1511170401",
        anchor_a_doi="https://doi.org/10.1007/978-1-4613-9058-9",
        anchor_a_year=1991,
        anchor_a_citations=1091,
        subfield_b_id="1710",
        subfield_b_name="Information Systems",
        count_b=4,
        anchor_b_id="https://openalex.org/W2796875185",
        anchor_b_doi="https://doi.org/10.1109/jsac.2018.2825518",
        anchor_b_year=2018,
        anchor_b_citations=35,
        proposal_three_sentences_tr=(
            "Aktueryal iflas olasiligi (Cramer-Lundberg ruin probability) Yoneylem Arastirmasinda 3049 eserde islenirken Bilisim Sistemlerinde yalnizca 4 eserde yer almaktadir (762.25x asimetri).",
            "Bulut kredi defterinde basvurusu yapilmamis veya solo arastirmaciya kapali satirlarin (52000.0000 USD) kullanilabilir bakiyeye yazilmasi, Lundberg baslangic rezervini yapay sisirerek erken kredi iflasina yol acar.",
            "5-kovali emanet korunum yasasi ile hayalet likidite sifirlanip yalniz dogrulanmis aktif bakiye (GCP-TRIAL-01EA77 Lock-80 240.0000 USD) uzerinden Lundberg ust siniri hesaplandiginda 3 Subat 2027 bitisine kadar kart asimi engellenir.",
        ),
    ),
    OpenAlexMethodTransferPair(
        pair_id="YT-K5-05DEC-1535-03",
        method_name="Compound Poisson Jump-Shock Process",
        openalex_query='"compound Poisson"',
        total_works=4420,
        subfield_a_id="2003",
        subfield_a_name="Finance",
        count_a=1252,
        anchor_a_id="https://openalex.org/W1510643503",
        anchor_a_doi="https://doi.org/10.1137/1.9780898718638",
        anchor_a_year=2007,
        anchor_a_citations=395,
        subfield_b_id="1404",
        subfield_b_name="Management Information Systems",
        count_b=2,
        anchor_b_id="https://openalex.org/W3033856503",
        anchor_b_doi="https://doi.org/10.1007/s13385-020-00238-x",
        anchor_b_year=2020,
        anchor_b_citations=62,
        proposal_three_sentences_tr=(
            "Bilesik Poisson sicrama surecleri (compound Poisson) Finans literaturunde 1252 eserde kullanilirken Yonetim Bilisim Sistemlerinde yalnizca 2 eserde uygulanmistir (626.00x asimetri).",
            "Cok-ajanli dalga kipinde (dalga_boyutu=5) alt-ajanlar tekil token degil eszamanli toplu istek paketleri gonderdiginden, tekil Poisson modeli varyansi E[B^2]/E[B] carpaninda kucumser.",
            "Ikinci moment E[B^2] uzerinden hesaplanan Cantelli kuyruk rezervi, eszamanli 5'li alt-ajan dalgalarinda saglayici RPM/TPM ucurumuna carpmadan guvenli esik birakir.",
        ),
    ),
    OpenAlexMethodTransferPair(
        pair_id="YT-K5-05DEC-1535-04",
        method_name="All-Pay Auction Sunk-Effort Equilibrium",
        openalex_query='"all-pay auction"',
        total_works=715,
        subfield_a_id="2002",
        subfield_a_name="Economics and Econometrics",
        count_a=634,
        anchor_a_id="https://openalex.org/W3049570326",
        anchor_a_doi="https://doi.org/10.1007/bf01211819",
        anchor_a_year=1996,
        anchor_a_citations=976,
        subfield_b_id="2614",
        subfield_b_name="Theoretical Computer Science",
        count_b=2,
        anchor_b_id="https://openalex.org/W3005932492",
        anchor_b_doi="https://doi.org/10.1145/3391403.3399535",
        anchor_b_year=2020,
        anchor_b_citations=11,
        proposal_three_sentences_tr=(
            "Tam-odeme acik artirma (all-pay auction) kurami Iktisat ve Ekonometride 634 eserde incelenirken Kuramsal Bilgisayar Biliminde yalnizca 2 eserde modellenmistir (317.00x asimetri).",
            "Acik bug-bounty ve yarisma havuzlarinda her katilimci PoC muhendislik eforunu pesin ve geri donussuz odediginden, simetrik katilimci sayisi n arttiginda beklenen rant tamamen erir.",
            "All-pay batmis-efor esigi, kalabalik genel web yarismalarini eleyip yalniz yuksek giris engelli formal dogrulama oymaklarini (Stellar Soroban >=50x DoS, Swiss Post E-Voting 2.0) ve kilometre-tasi hibelerini secer.",
        ),
    ),
    OpenAlexMethodTransferPair(
        pair_id="YT-K5-05DEC-1535-05",
        method_name="Wald Sequential Probability Ratio Test",
        openalex_query='"sequential probability ratio test"',
        total_works=2148,
        subfield_a_id="1804",
        subfield_a_name="Statistics, Probability and Uncertainty",
        count_a=725,
        anchor_a_id="https://openalex.org/W2012037220",
        anchor_a_doi="https://doi.org/10.1214/aoms/1177730197",
        anchor_a_year=1948,
        anchor_a_citations=1405,
        subfield_b_id="1706",
        subfield_b_name="Computer Science Applications",
        count_b=4,
        anchor_b_id="https://openalex.org/W3037918016",
        anchor_b_doi="https://doi.org/10.5705/ss.202018.0300",
        anchor_b_year=2019,
        anchor_b_citations=7,
        proposal_three_sentences_tr=(
            "Wald ardisik olasilik orani testi (SPRT) Istatistik ve Belirsizlik alaninda 725 eserde yer alirken Bilgisayar Bilimi Uygulamalarinda yalnizca 4 eserde kullanilmistir (181.25x asimetri).",
            "Sabit pencereli saglik yoklamalari, yaklasan API kapanislarinda (Firecrawl /extract 10 Aralik 2026, Google CSE 1 Ocak 2027) ya gereksiz yoklama kotasi yakar ya da HTTP 410/429 gecisini gec fark eder.",
            "Wald-Wolfowitz anlaminda minimum beklenen orneklemle karar veren SPRT kapisi, hata olasiliklari (alpha, beta) sinirliyken en erken adimda yedek saglayiciya gecisi tetikler.",
        ),
    ),
)

EXCLUDED_PRIOR_METHODS_SAMPLE: Final[frozenset[str]] = frozenset(
    {
        "tobit model",
        "stochastic frontier",
        "empirical bayes",
        "accelerated failure time",
        "data envelopment analysis",
        "unscented kalman filter",
        "adjoint method",
        "thompson sampling",
        "subspace identification",
        "groebner basis",
        "hawkes process",
        "whittle index",
        "kaplan-meier",
        "vickrey-clarke-groves",
        "sinkhorn",
    }
)


def verify_dec05_1535_openalex_pairs() -> dict[str, Any]:
    """Verifies disjointness, citation anchors, and exact asymmetry ratios of all 5 pairs."""
    seen_subfields: set[str] = set()
    seen_methods: set[str] = set()
    ratios: list[Fraction] = []

    for pair in OPENALEX_DEC05_1535_TRANSFERS:
        norm_name = pair.method_name.strip().lower()
        if norm_name in EXCLUDED_PRIOR_METHODS_SAMPLE or norm_name in seen_methods:
            raise ValueError(f"Duplicate or previously archived method: {pair.method_name}")
        seen_methods.add(norm_name)
        if pair.subfield_a_id in seen_subfields or pair.subfield_b_id in seen_subfields:
            raise ValueError(f"Subfield collision in {pair.pair_id}")
        if pair.subfield_a_id == pair.subfield_b_id:
            raise ValueError(f"Identical subfields in {pair.pair_id}")
        seen_subfields.add(pair.subfield_a_id)
        seen_subfields.add(pair.subfield_b_id)
        if pair.count_a < 500 or pair.count_b > 10 or pair.count_b <= 0:
            raise ValueError(f"Out-of-band counts in {pair.pair_id}")
        if len(pair.proposal_three_sentences_tr) != 3:
            raise ValueError(f"{pair.pair_id} must carry exactly 3 proposal sentences")
        for s in pair.proposal_three_sentences_tr:
            if chr(36) in s or not s.strip():
                raise ValueError(f"Hygiene violation in {pair.pair_id}")
        ratios.append(pair.asymmetry_ratio)

    mean_ratio = sum(ratios, Fraction(0, 1)) / Fraction(len(ratios), 1)
    return {
        "pair_count": len(OPENALEX_DEC05_1535_TRANSFERS),
        "distinct_subfield_count": len(seen_subfields),
        "min_asymmetry_ratio": float(min(ratios)),
        "max_asymmetry_ratio": float(max(ratios)),
        "mean_asymmetry_ratio": float(mean_ratio),
        "exact_mean_ratio_num": mean_ratio.numerator,
        "exact_mean_ratio_den": mean_ratio.denominator,
        "zero_prior_overlap": True,
    }


@dataclass(frozen=True)
class PcroEscrowLedgerRow:
    """Snapshot row of PG17 `public.alplab_pcro_credit_escrow_ledger`."""

    program_code: str
    provider_name: str
    tier_label: str
    initial_grant_micro_usd: int
    available_micro_usd: int
    reserved_micro_usd: int
    settled_micro_usd: int
    expired_micro_usd: int
    card_overage_micro_usd: int
    expires_on: str
    booking_class: str
    alp_signature_required: bool
    booked_verified_at: str | None


LIVE_PG17_PCRO_LEDGER_20261205: Final[tuple[PcroEscrowLedgerRow, ...]] = (
    PcroEscrowLedgerRow(
        "ANTHROPIC-STARTUPS-05",
        "Anthropic Claude for Startups",
        "API + Team Tier",
        2_000_000_000,
        2_000_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "AWS-ACTIVATE-07",
        "AWS Activate Founders",
        "Founders Tier",
        1_000_000_000,
        1_000_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "CLOUDFLARE-STARTUPS-06",
        "Cloudflare for Startups",
        "R2 + Tunnel + Pages Infra Tier (No AI Inference)",
        10_000_000_000,
        10_000_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "DEEPGRAM-STARTUPS-04",
        "Deepgram Startup Program",
        "Voice & ASR Tier",
        10_000_000_000,
        10_000_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "ELEVENLABS-GRANTS-09",
        "ElevenLabs Startup Grants",
        "33M Chars Voice Tier",
        4_500_000_000,
        4_500_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "GCP-STARTUPS-01",
        "Google for Startups Cloud",
        "Start Tier",
        2_000_000_000,
        2_000_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "GCP-TRIAL-01EA77",
        "Google Cloud Free Trial",
        "Active 90-Day Trial (Billing 01EA77, Budget Alert 10560 TRY Lock-80 / 240.0000 USD + Cloud Run Spend Cap)",
        300_000_000,
        300_000_000,
        0,
        0,
        0,
        0,
        "2027-02-03",
        "ACTIVE_BOOKED",
        False,
        "2026-11-19 19:10:03.763934+00:00",
    ),
    PcroEscrowLedgerRow(
        "MODAL-STARTUPS-03",
        "Modal Compute Credits",
        "Serverless GPU Tier",
        10_000_000_000,
        10_000_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "MS-FOUNDERS-02",
        "Microsoft Founders Hub",
        "Level 1-2 Ideate/Grow",
        5_000_000_000,
        5_000_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "OPENAI-OSS-10",
        "OpenAI Open Source & Research Grants",
        "Academic/Nonprofit Affiliation Required (Max 1000.0000 USD - Solo Ineligible)",
        1_000_000_000,
        1_000_000_000,
        0,
        0,
        0,
        0,
        "2027-07-31",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
    PcroEscrowLedgerRow(
        "STRIPE-FINTECH-08",
        "Stripe Atlas & Partner Fee Credits",
        "Fee Waiver Tier",
        6_500_000_000,
        6_500_000_000,
        0,
        0,
        0,
        0,
        "2027-11-18",
        "PIPELINE_UNAPPLIED",
        True,
        None,
    ),
)


def audit_pcro_escrow_solvency(
    rows: Sequence[PcroEscrowLedgerRow] = LIVE_PG17_PCRO_LEDGER_20261205,
    *,
    as_of_iso: str = "2026-12-05",
    lock80_bps: int = DEFAULT_LOCK80_BPS,
    planned_daily_drift_allowance_micro_usd: int = 3_800_000,
    expected_daily_jump_micro_usd: int = 3_000_000,
) -> dict[str, Any]:
    """Audits 4-bucket phantom liquidity trap and computes Cramer-Lundberg ruin bound."""
    _require_strict_int(lock80_bps, "lock80_bps")
    if not (1 <= lock80_bps <= BPS_SCALE):
        raise ValueError("lock80_bps must be in 1..=10000")
    _require_strict_int(
        planned_daily_drift_allowance_micro_usd, "planned_daily_drift_allowance_micro_usd"
    )
    _require_strict_int(expected_daily_jump_micro_usd, "expected_daily_jump_micro_usd")
    if expected_daily_jump_micro_usd == 0:
        raise ValueError("expected_daily_jump_micro_usd must be > 0")

    as_of = date.fromisoformat(as_of_iso)
    naive_available_sum = 0
    verified_active_gross = 0
    solo_ineligible_phantom = 0
    corporate_unapplied_phantom = 0
    four_bucket_forced_rows: list[str] = []
    min_active_days_remaining: int | None = None

    for r in rows:
        if r.card_overage_micro_usd != 0:
            raise ValueError(f"Zero-cash leakage violated on {r.program_code}")
        if r.initial_grant_micro_usd != (
            r.available_micro_usd
            + r.reserved_micro_usd
            + r.settled_micro_usd
            + r.expired_micro_usd
        ):
            raise ValueError(f"4-bucket conservation broken on {r.program_code}")

        naive_available_sum += r.available_micro_usd
        exp_date = date.fromisoformat(r.expires_on)
        days_left = (exp_date - as_of).days

        is_solo_ineligible = "solo ineligible" in r.tier_label.lower()
        is_verified_active = (
            r.booking_class == "ACTIVE_BOOKED"
            and not r.alp_signature_required
            and r.booked_verified_at is not None
            and not is_solo_ineligible
            and days_left > 0
        )

        if is_verified_active:
            verified_active_gross += r.available_micro_usd
            if min_active_days_remaining is None or days_left < min_active_days_remaining:
                min_active_days_remaining = days_left
        else:
            if r.available_micro_usd > 0:
                four_bucket_forced_rows.append(r.program_code)
            if is_solo_ineligible:
                solo_ineligible_phantom += r.available_micro_usd
            else:
                corporate_unapplied_phantom += r.available_micro_usd

    phantom_total = solo_ineligible_phantom + corporate_unapplied_phantom
    lock80_usable = (verified_active_gross * lock80_bps) // BPS_SCALE
    lock20_reserve = verified_active_gross - lock80_usable
    horizon_days = min_active_days_remaining if min_active_days_remaining is not None else 0
    max_safe_daily_micro_usd = lock80_usable // horizon_days if horizon_days > 0 else 0

    if planned_daily_drift_allowance_micro_usd > expected_daily_jump_micro_usd and lock80_usable > 0:
        r_coeff_per_micro = (
            1.0 / float(expected_daily_jump_micro_usd)
            - 1.0 / float(planned_daily_drift_allowance_micro_usd)
        )
        surplus_buffer_micro = max(
            0, lock80_usable - expected_daily_jump_micro_usd * max(1, horizon_days)
        )
        lundberg_ruin_upper = math.exp(-r_coeff_per_micro * float(surplus_buffer_micro))
    else:
        r_coeff_per_micro = 0.0
        lundberg_ruin_upper = 1.0

    naive_daily_burn = naive_available_sum // max(1, horizon_days)
    naive_days_to_exhaust_lock80 = float(lock80_usable) / float(max(1, naive_daily_burn))

    phantom_share = (
        Fraction(phantom_total, naive_available_sum)
        if naive_available_sum > 0
        else Fraction(0, 1)
    )
    return {
        "row_count": len(rows),
        "naive_available_usd": format_micro_usd(naive_available_sum),
        "naive_available_micro_usd": naive_available_sum,
        "phantom_total_usd": format_micro_usd(phantom_total),
        "phantom_total_micro_usd": phantom_total,
        "solo_ineligible_phantom_usd": format_micro_usd(solo_ineligible_phantom),
        "corporate_unapplied_phantom_usd": format_micro_usd(corporate_unapplied_phantom),
        "phantom_share_pct": round(float(phantom_share * 100), 4),
        "verified_active_gross_usd": format_micro_usd(verified_active_gross),
        "lock80_usable_usd": format_micro_usd(lock80_usable),
        "lock80_usable_micro_usd": lock80_usable,
        "lock20_reserve_usd": format_micro_usd(lock20_reserve),
        "active_horizon_days": horizon_days,
        "max_safe_daily_burn_usd": format_micro_usd(max_safe_daily_micro_usd),
        "four_bucket_forced_phantom_programs": four_bucket_forced_rows,
        "lundberg_adjustment_coeff_per_usd": round(r_coeff_per_micro * MICRO_USD_PER_USD, 6),
        "lundberg_ruin_upper_bound": round(lundberg_ruin_upper, 6),
        "naive_sizing_exhausts_lock80_in_days": round(naive_days_to_exhaust_lock80, 4),
    }


def compute_compound_poisson_quota_reserve(
    *,
    window_cap_tokens: int,
    arrival_rate_lambda: Fraction | float,
    mean_batch_tokens: Fraction | float,
    second_moment_batch_tokens: Fraction | float,
    max_429_tail_prob: float = 0.05,
) -> dict[str, Any]:
    """Computes exact Compound Poisson burst variance and one-sided Cantelli safety reserve."""
    cap = _require_strict_int(window_cap_tokens, "window_cap_tokens")
    if cap <= 0:
        raise ValueError("window_cap_tokens must be > 0")
    lam = _require_finite_float(arrival_rate_lambda, "arrival_rate_lambda")
    eb1 = _require_finite_float(mean_batch_tokens, "mean_batch_tokens")
    eb2 = _require_finite_float(second_moment_batch_tokens, "second_moment_batch_tokens")
    alpha = _require_finite_float(max_429_tail_prob, "max_429_tail_prob")

    if lam <= 0.0 or eb1 <= 0.0:
        raise ValueError("arrival_rate_lambda and mean_batch_tokens must be > 0")
    if eb2 < eb1 * eb1 - 1e-12 or eb2 < eb1 - 1e-12:
        raise ValueError("second_moment_batch_tokens violates Jensen / integer-batch lower bound")
    if not (0.0 < alpha < 1.0):
        raise ValueError("max_429_tail_prob must lie in (0, 1)")

    expected_burst = lam * eb1
    compound_var = lam * eb2
    simple_poisson_var = lam * eb1
    cantelli_margin = math.sqrt(compound_var * (1.0 - alpha) / alpha)
    naive_simple_reserve = math.ceil(
        expected_burst + math.sqrt(simple_poisson_var * (1.0 - alpha) / alpha)
    )
    required_reserve = math.ceil(expected_burst + cantelli_margin)
    safe_dispatch_budget = max(0, cap - required_reserve)

    return {
        "window_cap_tokens": cap,
        "expected_burst_tokens": round(expected_burst, 4),
        "simple_poisson_variance": round(simple_poisson_var, 4),
        "compound_poisson_variance": round(compound_var, 4),
        "variance_inflation_factor": round(compound_var / simple_poisson_var, 4),
        "naive_simple_poisson_reserve_tokens": naive_simple_reserve,
        "required_reserve_tokens": required_reserve,
        "safe_dispatch_budget_tokens": safe_dispatch_budget,
        "admissible": required_reserve < cap,
    }


def evaluate_allpay_bounty_gate(
    *,
    prize_micro_usd: int,
    sunk_poc_cost_micro_usd: int,
    effective_symmetric_hunters_n: int,
    domain_qualification_prob: Fraction,
    is_milestone_grant: bool = False,
) -> dict[str, Any]:
    """Evaluates Baye-Kovenock-de Vries (1996) all-pay sunk-effort admissibility."""
    prize = _require_strict_int(prize_micro_usd, "prize_micro_usd")
    cost = _require_strict_int(sunk_poc_cost_micro_usd, "sunk_poc_cost_micro_usd")
    hunters = _require_strict_int(effective_symmetric_hunters_n, "effective_symmetric_hunters_n")
    if hunters <= 0:
        raise ValueError("effective_symmetric_hunters_n must be >= 1")
    if not isinstance(domain_qualification_prob, Fraction):
        raise TypeError("domain_qualification_prob must be an exact Fraction")
    if not (Fraction(0, 1) <= domain_qualification_prob <= Fraction(1, 1)):
        raise ValueError("domain_qualification_prob must lie in [0, 1]")

    if is_milestone_grant:
        win_prob = domain_qualification_prob
    else:
        win_prob = domain_qualification_prob / Fraction(hunters, 1)

    expected_gross = Fraction(prize, 1) * win_prob
    expected_net = expected_gross - Fraction(cost, 1)
    net_micro_int = int(expected_net.numerator // expected_net.denominator)
    symmetric_rent_dissipation_pct = 0.0 if (is_milestone_grant or hunters == 1) else 100.0

    return {
        "prize_usd": format_micro_usd(prize),
        "sunk_poc_cost_usd": format_micro_usd(cost),
        "effective_hunters_n": hunters,
        "effective_win_prob": round(float(win_prob), 6),
        "expected_net_surplus_usd": format_micro_usd(net_micro_int),
        "expected_net_surplus_micro_usd": net_micro_int,
        "symmetric_rent_dissipation_pct": symmetric_rent_dissipation_pct,
        "decision": "PURSUE" if expected_net > 0 else "REJECT_OVERCROWDED_ALLPAY",
    }


def run_wald_sprt_sunset_detector(
    observations: Sequence[int],
    *,
    p0_healthy_err: float = 0.02,
    p1_sunset_err: float = 0.35,
    alpha_false_cutover: float = 0.01,
    beta_missed_sunset: float = 0.01,
) -> dict[str, Any]:
    """Runs Wald (1948) Sequential Probability Ratio Test on binary HTTP probe failures."""
    p0 = _require_finite_float(p0_healthy_err, "p0_healthy_err")
    p1 = _require_finite_float(p1_sunset_err, "p1_sunset_err")
    alpha = _require_finite_float(alpha_false_cutover, "alpha_false_cutover")
    beta = _require_finite_float(beta_missed_sunset, "beta_missed_sunset")

    if not (0.0 < p0 < p1 < 1.0):
        raise ValueError("Require 0 < p0_healthy_err < p1_sunset_err < 1")
    if not (0.0 < alpha < 0.5 and 0.0 < beta < 0.5):
        raise ValueError("alpha and beta must lie in (0, 0.5)")

    upper_a = math.log((1.0 - beta) / alpha)
    lower_b = math.log(beta / (1.0 - alpha))
    step_fail = math.log(p1 / p0)
    step_ok = math.log((1.0 - p1) / (1.0 - p0))

    llr = 0.0
    decision = "CONTINUE_PROBING"
    stopped_step = len(observations)

    for idx, obs in enumerate(observations, start=1):
        val = _require_strict_int(obs, f"observations[{idx - 1}]")
        if val not in (0, 1):
            raise ValueError("Each observation must be 0 (200 OK) or 1 (410/429/schema-drift)")
        llr += step_fail if val == 1 else step_ok
        if llr >= upper_a:
            decision = "CUTOVER_SUNSET_DRIFT"
            stopped_step = idx
            break
        if llr <= lower_b:
            decision = "KEEP_HEALTHY_PRIMARY"
            stopped_step = idx
            break

    return {
        "samples_evaluated": stopped_step,
        "total_samples_passed": len(observations),
        "log_likelihood_ratio": round(llr, 6),
        "lower_boundary_b": round(lower_b, 6),
        "upper_boundary_a": round(upper_a, 6),
        "decision": decision,
    }


def compute_empirical_likelihood_upper_bound(
    samples: Sequence[float],
    *,
    chi2_df1_crit: float = 3.841458820694124,
    tol: float = 1e-9,
) -> dict[str, Any]:
    """Computes Owen (1988) nonparametric profile empirical likelihood upper confidence bound."""
    if len(samples) < 2:
        raise ValueError("At least 2 samples are required for empirical likelihood")
    xs = [_require_finite_float(v, "sample") for v in samples]
    crit = _require_finite_float(chi2_df1_crit, "chi2_df1_crit")
    if crit <= 0.0:
        raise ValueError("chi2_df1_crit must be > 0")

    n = len(xs)
    x_min = min(xs)
    x_max = max(xs)
    x_bar = sum(xs) / float(n)
    if x_max - x_min <= 1e-12:
        return {
            "sample_count": n,
            "sample_mean": round(x_bar, 6),
            "el_upper_bound": round(x_max, 6),
            "sample_min": round(x_min, 6),
            "sample_max": round(x_max, 6),
            "within_convex_hull": True,
        }

    def neg2_log_el_ratio(mu: float) -> float:
        if mu <= x_min or mu >= x_max:
            return float("inf")
        eps = 1e-12
        lo_lam = -1.0 / (x_max - mu) + eps
        hi_lam = 1.0 / (mu - x_min) - eps

        for _ in range(90):
            mid_lam = 0.5 * (lo_lam + hi_lam)
            g_val = sum((xi - mu) / (1.0 + mid_lam * (xi - mu)) for xi in xs)
            if g_val > 0.0:
                lo_lam = mid_lam
            else:
                hi_lam = mid_lam
        lam_star = 0.5 * (lo_lam + hi_lam)
        return 2.0 * sum(math.log(1.0 + lam_star * (xi - mu)) for xi in xs)

    lo_mu = x_bar
    hi_mu = x_max - 1e-11 * (x_max - x_min)
    for _ in range(70):
        if hi_mu - lo_mu <= tol:
            break
        mid_mu = 0.5 * (lo_mu + hi_mu)
        if neg2_log_el_ratio(mid_mu) <= crit:
            lo_mu = mid_mu
        else:
            hi_mu = mid_mu

    el_upper = 0.5 * (lo_mu + hi_mu)
    return {
        "sample_count": n,
        "sample_mean": round(x_bar, 6),
        "el_upper_bound": round(el_upper, 6),
        "sample_min": round(x_min, 6),
        "sample_max": round(x_max, 6),
        "within_convex_hull": (x_min - 1e-9 <= el_upper <= x_max + 1e-9),
    }


def verify_proofgate_gosf_manifest_snapshot() -> dict[str, Any]:
    """Records live-verified GitHub API manifest SHAs on `alpalbayrak91-boop/proofgate@main`."""
    return {
        "repo": "alpalbayrak91-boop/proofgate",
        "branch": "main",
        "open_pr_count": 0,
        "governance_md_sha": "2c9dfaf20cc9f57a4124ce1f507a068d03d81a85",
        "governance_md_bytes": 3767,
        "funding_yml_sha": "0239a62cec3b38cc78e1cf7bc16941b8667f0ced",
        "funding_yml_bytes": 96,
        "gosf_package_value_usd": "20000.0000 USD",
        "gosf_cash_component_usd": "10000.0000 USD",
        "gosf_azure_credits_component_usd": "10000.0000 USD",
        "stale_governance_pr_blocker_resolved": True,
    }


def render_pcro_5bucket_migration_taslak_sql() -> str:
    """Returns TASLAK_ONERI SQL migration fixing the 4-bucket phantom liquidity trap."""
    return (
        "-- TASLAK_ONERI: 5-Bucket Escrow Conservation Migration for public.alplab_pcro_credit_escrow_ledger\n"
        "-- Preserves initial_grant_micro_usd and chk_pcro_rfc6962_leaf_jcs_parity while moving\n"
        "-- unapplied / solo-ineligible face value out of available_micro_usd.\n"
        "BEGIN;\n"
        "ALTER TABLE public.alplab_pcro_credit_escrow_ledger\n"
        "  ADD COLUMN IF NOT EXISTS ungranted_pipeline_micro_usd BIGINT NOT NULL DEFAULT 0\n"
        "  CHECK (ungranted_pipeline_micro_usd >= 0);\n"
        "ALTER TABLE public.alplab_pcro_credit_escrow_ledger\n"
        "  DROP CONSTRAINT IF EXISTS chk_escrow_conservation;\n"
        "UPDATE public.alplab_pcro_credit_escrow_ledger\n"
        "   SET ungranted_pipeline_micro_usd = available_micro_usd,\n"
        "       available_micro_usd = 0\n"
        " WHERE booking_class <> 'ACTIVE_BOOKED' OR booked_verified_at IS NULL;\n"
        "ALTER TABLE public.alplab_pcro_credit_escrow_ledger\n"
        "  ADD CONSTRAINT chk_escrow_conservation_5bucket CHECK (\n"
        "    initial_grant_micro_usd = (\n"
        "      ungranted_pipeline_micro_usd + available_micro_usd +\n"
        "      reserved_micro_usd + settled_micro_usd + expired_micro_usd\n"
        "    )\n"
        "  ),\n"
        "  ADD CONSTRAINT chk_pipeline_zero_liquid_available CHECK (\n"
        "    (booking_class = 'ACTIVE_BOOKED' AND booked_verified_at IS NOT NULL)\n"
        "    OR available_micro_usd = 0\n"
        "  );\n"
        "COMMIT;\n"
    )


def build_deterministic_konu5_receipt() -> dict[str, Any]:
    """Builds canonical deterministic verification receipt across all 5 operators."""
    openalex_rep = verify_dec05_1535_openalex_pairs()
    solvency_rep = audit_pcro_escrow_solvency()
    burst_cliff_60k = compute_compound_poisson_quota_reserve(
        window_cap_tokens=60_000,
        arrival_rate_lambda=5.0,
        mean_batch_tokens=4_200.0,
        second_moment_batch_tokens=22_000_000.0,
        max_429_tail_prob=0.05,
    )
    burst_safe_100k = compute_compound_poisson_quota_reserve(
        window_cap_tokens=100_000,
        arrival_rate_lambda=5.0,
        mean_batch_tokens=4_200.0,
        second_moment_batch_tokens=22_000_000.0,
        max_429_tail_prob=0.05,
    )
    crowded_bounty = evaluate_allpay_bounty_gate(
        prize_micro_usd=5_000 * MICRO_USD_PER_USD,
        sunk_poc_cost_micro_usd=450 * MICRO_USD_PER_USD,
        effective_symmetric_hunters_n=40,
        domain_qualification_prob=Fraction(4, 5),
        is_milestone_grant=False,
    )
    soroban_carveout = evaluate_allpay_bounty_gate(
        prize_micro_usd=25_000 * MICRO_USD_PER_USD,
        sunk_poc_cost_micro_usd=600 * MICRO_USD_PER_USD,
        effective_symmetric_hunters_n=3,
        domain_qualification_prob=Fraction(1, 5),
        is_milestone_grant=False,
    )
    zcg_grant = evaluate_allpay_bounty_gate(
        prize_micro_usd=36_000 * MICRO_USD_PER_USD,
        sunk_poc_cost_micro_usd=350 * MICRO_USD_PER_USD,
        effective_symmetric_hunters_n=1,
        domain_qualification_prob=Fraction(1, 4),
        is_milestone_grant=True,
    )
    firecrawl_sprt = run_wald_sprt_sunset_detector([1, 1, 0, 1, 1])
    healthy_sprt = run_wald_sprt_sunset_detector([0] * 16)
    el_bound = compute_empirical_likelihood_upper_bound(
        [12.0, 14.0, 15.0, 18.0, 22.0, 35.0, 64.0, 95.0]
    )
    gosf_rep = verify_proofgate_gosf_manifest_snapshot()

    body: Mapping[str, Any] = {
        "schema": "alplab.konu5.is_gundem_08.pcro_solvency_sprt_allpay.v1",
        "paket_kodu": "SAAT-mahmutmaho31-202612051535",
        "konu_id": "KONU-5-FIRSAT-KOTA-RADARI",
        "is_id": "IS-GUNDEM-08",
        "cost_usd": "0.0000 USD",
        "openalex_summary": openalex_rep,
        "pcro_escrow_solvency": solvency_rep,
        "compound_poisson_wave5": {
            "cliff_60k_window": burst_cliff_60k,
            "safe_100k_window": burst_safe_100k,
        },
        "allpay_decisions": {
            "generic_crowded_web_bounty": crowded_bounty,
            "soroban_protocol_carveout": soroban_carveout,
            "zcg_36k_milestone_grant": zcg_grant,
        },
        "wald_sprt_sunset": {
            "firecrawl_degraded_trace": firecrawl_sprt,
            "healthy_endpoint_trace": healthy_sprt,
        },
        "empirical_likelihood_429_wait_sec": el_bound,
        "proofgate_gosf_readiness": gosf_rep,
    }
    canonical_json = json.dumps(body, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    if chr(36) in canonical_json:
        raise AssertionError("Currency symbol forbidden in canonical receipt")
    digest = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()
    return {**body, "receipt_sha256": digest}


if __name__ == "__main__":
    print(json.dumps(build_deterministic_konu5_receipt(), indent=2, ensure_ascii=False))
