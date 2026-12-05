# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""KotaVerim Pareto Partial-Order, HTTP 429 Trust=0 Quarantine, Zero-Yield Separator,
RFC 8032 Ed25519 JSONL Signer/Verifier, and CHRONO-HYPERMEM Bitemporal 429 Analyzer.

Package: HIBRIT-KESIF-202612052135-94AF3A
Track:   KONU-5-FIRSAT-KOTA-RADARI
Cost:    0.0000 USD (KURAL-3 compliant: zero ASCII-36 bytes)
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
from typing import Any, Final, Sequence

_P: Final[int] = (1 << 255) - 19
_L: Final[int] = (1 << 252) + 27742317777372353535851937790883648493
_D: Final[int] = (-121665 * pow(121666, _P - 2, _P)) % _P
_I_SQRT_M1: Final[int] = pow(2, (_P - 1) // 4, _P)


def _recover_x(y: int, sign: int) -> int | None:
    if y >= _P:
        return None
    x2 = ((y * y - 1) * pow(_D * y * y + 1, _P - 2, _P)) % _P
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P != 0:
        x = (x * _I_SQRT_M1) % _P
    if (x * x - x2) % _P != 0:
        return None
    if (x & 1) != sign:
        x = _P - x
    return x


_BY: Final[int] = (4 * pow(5, _P - 2, _P)) % _P
_BX_RAW = _recover_x(_BY, 0)
assert _BX_RAW is not None
_B_PT: Final[tuple[int, int, int, int]] = (_BX_RAW, _BY, 1, (_BX_RAW * _BY) % _P)
_NEUTRAL_PT: Final[tuple[int, int, int, int]] = (0, 1, 1, 0)


def _point_add(
    pt1: tuple[int, int, int, int],
    pt2: tuple[int, int, int, int],
) -> tuple[int, int, int, int]:
    x1, y1, z1, t1 = pt1
    x2, y2, z2, t2 = pt2
    a = ((y1 - x1) * (y2 - x2)) % _P
    b = ((y1 + x1) * (y2 + x2)) % _P
    c = (t1 * 2 * _D * t2) % _P
    d = (z1 * 2 * z2) % _P
    e = (b - a) % _P
    f = (d - c) % _P
    g = (d + c) % _P
    h = (b + a) % _P
    return ((e * f) % _P, (g * h) % _P, (f * g) % _P, (e * h) % _P)


def _scalar_mult(scalar: int, pt: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    res = _NEUTRAL_PT
    cur = pt
    k = scalar
    while k > 0:
        if k & 1:
            res = _point_add(res, cur)
        cur = _point_add(cur, cur)
        k >>= 1
    return res


def _point_encode(pt: tuple[int, int, int, int]) -> bytes:
    x, y, z, _ = pt
    zinv = pow(z, _P - 2, _P)
    xa = (x * zinv) % _P
    ya = (y * zinv) % _P
    out = bytearray(ya.to_bytes(32, "little"))
    out[31] |= (xa & 1) << 7
    return bytes(out)


def _point_decode(encoded: bytes) -> tuple[int, int, int, int] | None:
    if len(encoded) != 32:
        return None
    raw_int = int.from_bytes(encoded, "little")
    y = raw_int & ((1 << 255) - 1)
    if y >= _P:
        return None
    sign = (encoded[31] >> 7) & 1
    x = _recover_x(y, sign)
    if x is None:
        return None
    return (x, y, 1, (x * y) % _P)


def _point_equal(pt1: tuple[int, int, int, int], pt2: tuple[int, int, int, int]) -> bool:
    x1, y1, z1, _ = pt1
    x2, y2, z2, _ = pt2
    return ((x1 * z2 - x2 * z1) % _P == 0) and ((y1 * z2 - y2 * z1) % _P == 0)


def ed25519_public_key_from_seed(seed32: bytes) -> bytes:
    if len(seed32) != 32:
        raise ValueError("Ed25519 seed must be exactly 32 bytes")
    digest = hashlib.sha512(seed32).digest()
    a = int.from_bytes(digest[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return _point_encode(_scalar_mult(a, _B_PT))


def ed25519_sign(seed32: bytes, message: bytes) -> bytes:
    if len(seed32) != 32:
        raise ValueError("Ed25519 seed must be exactly 32 bytes")
    digest = hashlib.sha512(seed32).digest()
    a = int.from_bytes(digest[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    prefix = digest[32:]
    pk = _point_encode(_scalar_mult(a, _B_PT))
    r = int.from_bytes(hashlib.sha512(prefix + message).digest(), "little") % _L
    r_bytes = _point_encode(_scalar_mult(r, _B_PT))
    k = int.from_bytes(hashlib.sha512(r_bytes + pk + message).digest(), "little") % _L
    s = (r + k * a) % _L
    return r_bytes + s.to_bytes(32, "little")


def ed25519_verify(public_key32: bytes, message: bytes, signature64: bytes) -> bool:
    if len(public_key32) != 32 or len(signature64) != 64:
        return False
    r_bytes = signature64[:32]
    s = int.from_bytes(signature64[32:], "little")
    if s >= _L:
        return False
    a_pt = _point_decode(public_key32)
    r_pt = _point_decode(r_bytes)
    if a_pt is None or r_pt is None:
        return False
    k = int.from_bytes(hashlib.sha512(r_bytes + public_key32 + message).digest(), "little") % _L
    lhs = _scalar_mult(s, _B_PT)
    rhs = _point_add(r_pt, _scalar_mult(k, a_pt))
    return _point_equal(lhs, rhs)


def canonical_jcs_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def rfc6962_merkle_root(leaves: Sequence[bytes]) -> str:
    if not leaves:
        return hashlib.sha256(b"").hexdigest()
    level = [hashlib.sha256(b"\x00" + leaf).digest() for leaf in leaves]
    while len(level) > 1:
        nxt: list[bytes] = []
        i = 0
        while i < len(level):
            if i + 1 < len(level):
                nxt.append(hashlib.sha256(b"\x01" + level[i] + level[i + 1]).digest())
                i += 2
            else:
                nxt.append(level[i])
                i += 1
        level = nxt
    return level[0].hex()


@dataclass(frozen=True, slots=True)
class KotaVerim:
    sure_ms: int
    sonuc_sayisi: int

    def __post_init__(self) -> None:
        if type(self.sure_ms) is not int or type(self.sonuc_sayisi) is not int:
            raise TypeError("KotaVerim fields must be exact ints")
        if self.sure_ms < 0 or self.sonuc_sayisi < 0:
            raise ValueError("KotaVerim fields must be non-negative")


def pareto_le(worse_or_eq: KotaVerim, better_or_eq: KotaVerim) -> bool:
    return (better_or_eq.sure_ms <= worse_or_eq.sure_ms) and (
        worse_or_eq.sonuc_sayisi <= better_or_eq.sonuc_sayisi
    )


def pareto_dominates(better: KotaVerim, worse: KotaVerim) -> bool:
    return pareto_le(worse, better) and (
        (better.sure_ms < worse.sure_ms) or (worse.sonuc_sayisi < better.sonuc_sayisi)
    )


def classify_source_observation(durum: str, sonuc_sayisi: int) -> tuple[int, str]:
    if type(sonuc_sayisi) is not int or sonuc_sayisi < 0:
        raise ValueError("sonuc_sayisi must be non-negative exact int")
    norm = durum.strip().upper()
    if "429" in norm:
        return (0, "kanitsiz")
    if norm != "BASARILI":
        return (0, "kanitsiz")
    if sonuc_sayisi == 0:
        return (1, "sifir-getiri")
    return (1, "pozitif-verimli")


def compute_pareto_frontier_indices(records: Sequence[dict[str, Any]]) -> list[int]:
    eligible = [
        r for r in records if r["trust"] == 1 and r["verim_sinifi"] == "pozitif-verimli"
    ]
    frontier: list[int] = []
    for cand in eligible:
        cv = KotaVerim(cand["sure_ms"], cand["sonuc_sayisi"])
        dominated = False
        for other in eligible:
            if other["kaynak_id"] == cand["kaynak_id"]:
                continue
            ov = KotaVerim(other["sure_ms"], other["sonuc_sayisi"])
            if pareto_dominates(ov, cv):
                dominated = True
                break
        if not dominated:
            frontier.append(int(cand["kaynak_id"]))
    return sorted(frontier)


SOURCE_ORDER: Final[tuple[str, ...]] = (
    "hackernews",
    "openalex",
    "huggingface_models",
    "arxiv",
    "github",
    "zenodo",
    "gitlab",
    "europepmc",
)

LIVE_SCAN_1_RAW: Final[dict[str, Any]] = {
    "scan_id": "CHRONO-SCAN-94AF3A-T1",
    "tarama_no": 1,
    "sorgu": "rate limit quota Whittle index Bayesian",
    "valid_time_utc": "2026-12-05T21:43:15Z",
    "valid_time_ms": 1796506995000,
    "tx_time_utc": "2026-12-05T21:43:25Z",
    "tx_time_ms": 1796507005000,
    "onbellekten": False,
    "toplam_sure_ms_raw": 9406.59,
    "kaynak_durumlari": {
        "hackernews": {"durum": "BASARILI", "sure_ms_raw": 666.57, "sonuc_sayisi": 0},
        "openalex": {
            "durum": "HATA_429_ATLANDI",
            "sure_ms_raw": 748.68,
            "sonuc_sayisi": 0,
            "hata": "HTTP 429 hiz siniri",
        },
        "huggingface_models": {"durum": "BASARILI", "sure_ms_raw": 770.63, "sonuc_sayisi": 0},
        "arxiv": {"durum": "BASARILI", "sure_ms_raw": 825.57, "sonuc_sayisi": 3},
        "github": {"durum": "BASARILI", "sure_ms_raw": 901.33, "sonuc_sayisi": 0},
        "zenodo": {"durum": "BASARILI", "sure_ms_raw": 1172.17, "sonuc_sayisi": 3},
        "gitlab": {"durum": "BASARILI", "sure_ms_raw": 1425.30, "sonuc_sayisi": 0},
        "europepmc": {"durum": "BASARILI", "sure_ms_raw": 9352.05, "sonuc_sayisi": 3},
    },
}

LIVE_SCAN_2_RAW: Final[dict[str, Any]] = {
    "scan_id": "CHRONO-SCAN-94AF3A-T2",
    "tarama_no": 2,
    "sorgu": "API rate limit backoff token bucket Whittle",
    "valid_time_utc": "2026-12-05T21:45:10Z",
    "valid_time_ms": 1796507110000,
    "tx_time_utc": "2026-12-05T21:45:18Z",
    "tx_time_ms": 1796507118000,
    "onbellekten": False,
    "toplam_sure_ms_raw": 7418.23,
    "kaynak_durumlari": {
        "hackernews": {"durum": "BASARILI", "sure_ms_raw": 637.52, "sonuc_sayisi": 1},
        "openalex": {
            "durum": "HATA_429_ATLANDI",
            "sure_ms_raw": 759.96,
            "sonuc_sayisi": 0,
            "hata": "HTTP 429 hiz siniri",
        },
        "huggingface_models": {"durum": "BASARILI", "sure_ms_raw": 722.86, "sonuc_sayisi": 0},
        "arxiv": {"durum": "BASARILI", "sure_ms_raw": 991.25, "sonuc_sayisi": 3},
        "github": {"durum": "BASARILI", "sure_ms_raw": 1180.74, "sonuc_sayisi": 0},
        "zenodo": {"durum": "BASARILI", "sure_ms_raw": 871.30, "sonuc_sayisi": 3},
        "gitlab": {"durum": "BASARILI", "sure_ms_raw": 1616.93, "sonuc_sayisi": 0},
        "europepmc": {"durum": "BASARILI", "sure_ms_raw": 7372.96, "sonuc_sayisi": 0},
    },
}

DOMAIN_SEED_PHRASE: Final[bytes] = b"ALPLAB-KONU5-KOTAVERIM-94AF3A-ED25519-V1"


def deterministic_ed25519_seed() -> bytes:
    return hashlib.sha256(DOMAIN_SEED_PHRASE).digest()


def build_bitemporal_signed_records(
    seed32: bytes | None = None,
    cooldown_ms: int = 600_000,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    sk = seed32 if seed32 is not None else deterministic_ed25519_seed()
    pk = ed25519_public_key_from_seed(sk)
    pk_hex = pk.hex()

    all_rows: list[dict[str, Any]] = []
    scan_frontiers: dict[int, list[int]] = {}
    last_429_bitemporal: dict[str, tuple[int, int]] = {}

    for scan in (LIVE_SCAN_1_RAW, LIVE_SCAN_2_RAW):
        t_no = int(scan["tarama_no"])
        temp_rows: list[dict[str, Any]] = []
        for idx, src in enumerate(SOURCE_ORDER):
            obs = scan["kaynak_durumlari"][src]
            durum = str(obs["durum"])
            sure_raw = float(obs["sure_ms_raw"])
            sure_int = int(round(sure_raw))
            sonuc = int(obs["sonuc_sayisi"])
            trust, sinif = classify_source_observation(durum, sonuc)

            prior_429 = last_429_bitemporal.get(src)
            if prior_429 is not None:
                v0_ms, tx0_ms = prior_429
                chrono_would_quarantine = (tx0_ms <= int(scan["valid_time_ms"])) and (
                    int(scan["valid_time_ms"]) < v0_ms + cooldown_ms
                )
            else:
                chrono_would_quarantine = False

            if trust == 0 and "429" in durum:
                last_429_bitemporal[src] = (int(scan["valid_time_ms"]), int(scan["tx_time_ms"]))

            row_unsigned = {
                "schema": "alplab.konu5.chrono_hypermem.kotaverim.v1",
                "paket_kodu": "HIBRIT-KESIF-202612052135-94AF3A",
                "scan_id": scan["scan_id"],
                "tarama_no": t_no,
                "kaynak_id": idx,
                "kaynak": src,
                "durum": durum,
                "sure_ms": sure_int,
                "sure_ms_raw": round(sure_raw, 2),
                "sonuc_sayisi": sonuc,
                "trust": trust,
                "verim_sinifi": sinif,
                "valid_time_utc": scan["valid_time_utc"],
                "valid_time_ms": int(scan["valid_time_ms"]),
                "tx_time_utc": scan["tx_time_utc"],
                "tx_time_ms": int(scan["tx_time_ms"]),
                "chrono_cooldown_ms": cooldown_ms,
                "chrono_guard_quarantine_active": chrono_would_quarantine,
                "maliyet_usd": "0.0000 USD",
            }
            temp_rows.append(row_unsigned)

        frontier_ids = compute_pareto_frontier_indices(temp_rows)
        scan_frontiers[t_no] = frontier_ids

        for row in temp_rows:
            row["pareto_cephesinde"] = row["kaynak_id"] in frontier_ids
            payload_bytes = canonical_jcs_bytes(row)
            sig_hex = ed25519_sign(sk, payload_bytes).hex()
            signed_row = dict(row)
            signed_row["ed25519_pubkey"] = pk_hex
            signed_row["ed25519_sig"] = sig_hex
            all_rows.append(signed_row)

    leaves = [
        canonical_jcs_bytes({k: v for k, v in r.items() if k not in ("ed25519_pubkey", "ed25519_sig")})
        for r in all_rows
    ]
    merkle_root = rfc6962_merkle_root(leaves)
    root_sig_hex = ed25519_sign(sk, merkle_root.encode("ascii")).hex()

    t1_by_src = {r["kaynak"]: r for r in all_rows if r["tarama_no"] == 1}
    t2_by_src = {r["kaynak"]: r for r in all_rows if r["tarama_no"] == 2}

    s429_t1 = {s for s in SOURCE_ORDER if t1_by_src[s]["trust"] == 0}
    s429_t2 = {s for s in SOURCE_ORDER if t2_by_src[s]["trust"] == 0}
    both_429 = sorted(s429_t1 & s429_t2)
    union_429 = sorted(s429_t1 | s429_t2)
    healthy_t1 = [s for s in SOURCE_ORDER if s not in s429_t1]
    new_429_t2 = [s for s in healthy_t1 if s in s429_t2]

    cond_repeat_rate = (len(both_429) / len(s429_t1)) if s429_t1 else 0.0
    jaccard_429 = (len(both_429) / len(union_429)) if union_429 else 0.0
    wasted_429_ms_t2 = round(sum(t2_by_src[s]["sure_ms_raw"] for s in both_429), 2)

    summary = {
        "schema": "alplab.konu5.kotaverim.ed25519_chrono_receipt.v1",
        "paket_kodu": "HIBRIT-KESIF-202612052135-94AF3A",
        "is_id": "IS-K5-KOTAVERIM-PARETO-ED25519-CHRONO-94AF3A",
        "konu_id": "KONU-5-FIRSAT-KOTA-RADARI",
        "maliyet_usd": "0.0000 USD",
        "ed25519_pubkey": pk_hex,
        "row_count": len(all_rows),
        "rfc6962_merkle_root": merkle_root,
        "merkle_root_ed25519_sig": root_sig_hex,
        "scan1_pareto_frontier": [SOURCE_ORDER[i] for i in scan_frontiers[1]],
        "scan2_pareto_frontier": [SOURCE_ORDER[i] for i in scan_frontiers[2]],
        "scan1_class_counts": {
            "kanitsiz": sum(1 for r in t1_by_src.values() if r["verim_sinifi"] == "kanitsiz"),
            "sifir_getiri": sum(1 for r in t1_by_src.values() if r["verim_sinifi"] == "sifir-getiri"),
            "pozitif_verimli": sum(1 for r in t1_by_src.values() if r["verim_sinifi"] == "pozitif-verimli"),
        },
        "scan2_class_counts": {
            "kanitsiz": sum(1 for r in t2_by_src.values() if r["verim_sinifi"] == "kanitsiz"),
            "sifir_getiri": sum(1 for r in t2_by_src.values() if r["verim_sinifi"] == "sifir-getiri"),
            "pozitif_verimli": sum(1 for r in t2_by_src.values() if r["verim_sinifi"] == "pozitif-verimli"),
        },
        "chrono_429_repeat_metrics": {
            "scan1_429_count": len(s429_t1),
            "scan2_429_count": len(s429_t2),
            "total_429_probes": len(s429_t1) + len(s429_t2),
            "total_probes": len(all_rows),
            "overall_429_rate_bps": int(round(10000 * (len(s429_t1) + len(s429_t2)) / len(all_rows))),
            "conditional_429_repeat_prob": round(cond_repeat_rate, 6),
            "conditional_429_repeat_bps": int(round(10000 * cond_repeat_rate)),
            "new_429_from_healthy_bps": int(round(10000 * (len(new_429_t2) / len(healthy_t1)))),
            "jaccard_429_overlap": round(jaccard_429, 6),
            "repeated_429_sources": both_429,
            "chrono_preventable_429_in_scan2": sum(
                1 for r in t2_by_src.values() if r["trust"] == 0 and r["chrono_guard_quarantine_active"]
            ),
            "chrono_saved_latency_ms_in_scan2": wasted_429_ms_t2,
            "inter_scan_delta_ms": int(LIVE_SCAN_2_RAW["valid_time_ms"]) - int(LIVE_SCAN_1_RAW["valid_time_ms"]),
        },
    }
    return all_rows, summary


def verify_jsonl_bundle(jsonl_text: str, expected_merkle_root: str | None = None) -> dict[str, Any]:
    lines = [ln.strip() for ln in jsonl_text.splitlines() if ln.strip()]
    if not lines:
        return {"valid": False, "verified_rows": 0, "reason": "empty_jsonl"}

    leaves: list[bytes] = []
    pubkeys: set[str] = set()
    for idx, line in enumerate(lines):
        row = json.loads(line)
        pk_hex = row.get("ed25519_pubkey", "")
        sig_hex = row.get("ed25519_sig", "")
        if len(pk_hex) != 64 or len(sig_hex) != 128:
            return {"valid": False, "verified_rows": idx, "reason": f"bad_hex_len_row_{idx}"}
        unsigned = {k: v for k, v in row.items() if k not in ("ed25519_pubkey", "ed25519_sig")}
        payload = canonical_jcs_bytes(unsigned)
        if not ed25519_verify(bytes.fromhex(pk_hex), payload, bytes.fromhex(sig_hex)):
            return {"valid": False, "verified_rows": idx, "reason": f"bad_signature_row_{idx}"}
        leaves.append(payload)
        pubkeys.add(pk_hex)

    computed_root = rfc6962_merkle_root(leaves)
    if expected_merkle_root is not None and computed_root != expected_merkle_root:
        return {"valid": False, "verified_rows": len(lines), "reason": "merkle_root_mismatch"}

    return {
        "valid": True,
        "verified_rows": len(lines),
        "unique_pubkeys": sorted(pubkeys),
        "rfc6962_merkle_root": computed_root,
    }


def serialize_jsonl(rows: Sequence[dict[str, Any]]) -> str:
    return "\n".join(
        json.dumps(r, sort_keys=True, separators=(",", ":"), ensure_ascii=False) for r in rows
    ) + "\n"
