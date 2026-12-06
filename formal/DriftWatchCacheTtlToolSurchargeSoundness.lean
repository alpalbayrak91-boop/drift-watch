/-
================================================================================
Dosya   : DriftWatchCacheTtlToolSurchargeSoundness.lean
Hedef   : Lean 4.36.0 (Pure-Init, sifir Mathlib importu)
Bayrak  : --trust=0 -DwarningAsError=true (2 saniyenin altinda derlenir)
Aksiyom : Yalniz propext (sifir yarim kanit, sifir decide, sifir Classical.choice)
Tipler  : Yalniz Nat, Int, Bool (ve kanit ifadeleri icin Prop)
Taktik  : Yalniz yapisal tumevarim ve insaci Init aritmetik lemmalari / rfl
Kisiti  : Dosya icinde ASCII 36 karakteri hicbir yerde kullanilmamistir.
================================================================================

BU DOSYA NEYI KANITLAR (KAPSAM VE FORMAL GARANTILER):
1. (T1-T4) Prompt Cache TTL Maliyet Zarfi Saglamligi:
   5 dakikalik onbellek (ttl = 300 sn, write_5m_bps = 12500, hit_bps = 1000),
   1 saatlik onbellek (ttl = 3600 sn, write_1h_bps = 20000, hit_bps = 1000),
   Uncached senkron cagri (10000 bps) ve Batch50 asenkron cagri (5000 bps)
   modellerini N adimli yapisal cagri izi (trace) uzerinden simule eder:
   - (T1) Gelisler arasi sure delta_s > 300 ve delta_s <= 3600 bandinda iken,
     5m onbellek her ardil cagrida suresi doldugu icin tam N * 12500 bps yazma
     maliyeti uretir; 1h onbellek ise N >= 1 icin ilk yazmadan sonraki tum
     (N - 1) cagrida onbellek isabeti yakalayarak 20000 + (N - 1) * 1000 bps
     maliyet uretir.
   - (T2) 300 < delta_s <= 3600 bandinda her N >= 2 icin 1h onbellek, 5m
     tekrar-yazma stratejisinden kesin ucuzdur:
     20000 + (N - 1) * 1000 < N * 12500.
   - (T3) delta_s <= 3600 kosulunda her N >= 3 icin 1h onbellek, Uncached
     (N * 10000 bps) cagridan kesin ucuzdur:
     20000 + (N - 1) * 1000 < N * 10000.
   - (T4) Buna karsin N = 1 (tek atis) durumunda her gelis araligi delta_s ve
     her pozitif yuk carpani base_units > 0 icin
     Batch50 (5000) < Uncached (10000) < 5m (12500) < 1h (20000) kesin siralamasi
     evrensel olarak gecerlidir.

2. (T5-T7, T14, T16) Saatlik Depolama Maliyeti, CACHE_BYPASS ve Gemini Basa-Bas:
   - (T5) Net tasarrufun kesin pozitif olmasi (ve CACHE_BYPASS tetiklenmemesi)
     icin gerek ve yeter esigin
     token_cached_micro_usd + storage_micro_usd_per_hr * hold_hours < uncached_micro_usd
     oldugunu kanitlar.
   - (T6) Saatlik depolama maliyeti net tasarrufu negatife dusurdugunde
     otomatik olarak CACHE_BYPASS = true kararinin uretildigini kanitlar.
   - (T7) Otomatik CACHE_BYPASS korumasi altinda yonlendirilen efektif maliyetin
     hicbir depolama suresi veya saatlik ucret altinda Uncached taban maliyetini
     asmadigini kanitlar.
   - (T14) Tutma suresi (hold_hours) arttikca CACHE_BYPASS kararinin monoton
     olarak korundugunu kanitlar.
   - (T16) Gemini Explicit Context Caching saatlik depolama basa-bas esigi:
     p_hit <= p_in iken expected_hits * (p_in - p_hit) * 3600 > storage_hr * ttl_seconds
     kosulu saglanmadiginda, 0-depolamali implicit/uncached yolun 3600-olcekli
     toplam maliyetinin explicit onbellek + depolama maliyetinden kesin daha ucuz
     veya esit oldugunu ve secim kapisinin explicit onbellegi reddettigini
     yapisal tumevarimla kanitlar.

3. (T8-T10) Sunucu-Tarafi Yerlesik Arac (web_search / grounding) Kota Kapisi:
   - (T8) Gunluk ucretsiz kota tukendiginde (free_limit <= used_today) ve
     zero_card_lock = true oldugunda cagrinin fail-closed (false) bloklandigini
     kanitlar.
   - (T9) zero_card_lock = true iken hem tekil cagrida hem de keyfi uzunluktaki
     num_requests adimli cagri izinde overage_micro_usd = 0 degismezinin
     kirilmaz bicimde korundugunu yapisal tumevarimla kanitlar.
   - (T10) Gunluk ucretsiz kota free_limit arttirildiginda kabul kararinin
     monoton olarak korundugunu kanitlar.

4. (T11-T13, T15) Aylik Kohort Hibeleri ve Sessiz-Ret Yanlis Siniflama Siniri:
   - (T11) Ayni kohort penceresine dusen iki gonderim zamaninin ayni kohort
     karar gunune eslendigini ve kohort gecikmesinin 0 oldugunu kanitlar.
   - (T12) Gozlem suresi d = t - T_prev arttikca sessiz-ret yanlis siniflama
     ust sinirinin monoton azaldigini (<=) yapisal tumevarimla kanitlar.
   - (T13) Ust sinir sifir tabanina ulasmadan once gozlem suresindeki her kesin
     artisin yanlis siniflama ust sinirini kesin azalttigini (<) kanitlar.
   - (T15) Kesim siniri asildiginda (t1 <= T_prev < t2 <= T_next) karar gununun
     kesin pozitif (T_next - T_prev > 0) kohort gecikmesi urettigini kanitlar.

BU DOSYA NEYI KANITLAMAZ (MODEL SINIRLARI VE VARSAYIMLAR):
1. Saglayici API sunucularinin canli erisilebilirligini, ag gecikme sapmalarini
   (jitter) veya delta_s suresinin (300, 3600] araligi disina cikma olasiligini.
2. Saglayicinin onceden duyurulmamis tarife degisikliklerini, nominal TTL suresi
   dolmadan once kapasite baskisiyla yapilan erken LRU onbellek tahliyelerini
   veya istemci-sunucu tokenizer farkliliklarini.
3. Dagitik dugumler arasindaki NTP saat kaymalarini (clock skew) ve harici veri
   tabani kilit (distributed lock) yarisi hatalarini.
4. Hibe komitelerinin insan degerlendirme kalitesini, kabul olasiligini veya
   step_decay_bps ve expected_hits parametrelerinin ampirik dagilim hatasini.
================================================================================
-/

namespace DriftWatchCacheTtlToolSurchargeSoundness

def natLeBool : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

def natLtBool : Nat → Nat → Bool
  | 0, 0 => false
  | _ + 1, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natLtBool a b

def intLeZeroBool (x : Int) : Bool :=
  natLtBool 0 (1 - x).toNat

theorem natLeBool_true_of_le : forall (a b : Nat), a ≤ b → natLeBool a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => natLeBool_true_of_le a b (Nat.le_of_succ_le_succ h)

#print axioms natLeBool_true_of_le

theorem natLeBool_false_of_gt : forall (a b : Nat), b < a → natLeBool a b = false
  | 0, _, h => nomatch h
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => natLeBool_false_of_gt a b (Nat.lt_of_succ_lt_succ h)

#print axioms natLeBool_false_of_gt

theorem natLtBool_true_of_lt : forall (a b : Nat), a < b → natLtBool a b = true
  | 0, 0, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => natLtBool_true_of_lt a b (Nat.lt_of_succ_lt_succ h)

#print axioms natLtBool_true_of_lt

theorem natLtBool_false_of_ge : forall (a b : Nat), b ≤ a → natLtBool a b = false
  | 0, 0, _ => rfl
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => natLtBool_false_of_ge a b (Nat.le_of_succ_le_succ h)

#print axioms natLtBool_false_of_ge

theorem natLtBool_lt_of_true : forall (a b : Nat), natLtBool a b = true → a < b
  | 0, 0, h => nomatch h
  | _ + 1, 0, h => nomatch h
  | 0, b + 1, _ => Nat.zero_lt_succ b
  | a + 1, b + 1, h => Nat.succ_lt_succ (natLtBool_lt_of_true a b h)

#print axioms natLtBool_lt_of_true

theorem natLtBool_ge_of_false : forall (a b : Nat), natLtBool a b = false → b ≤ a
  | 0, 0, _ => Nat.le_refl 0
  | a + 1, 0, _ => Nat.zero_le (a + 1)
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => Nat.succ_le_succ (natLtBool_ge_of_false a b h)

#print axioms natLtBool_ge_of_false

theorem toNat_pos_of_le_zero : forall (x : Int), x ≤ 0 → 0 < (1 - x).toNat
  | Int.ofNat 0, _ => Nat.zero_lt_succ 0
  | Int.ofNat (_ + 1), h => nomatch h
  | Int.negSucc k, _ => Nat.zero_lt_succ (1 + k)

#print axioms toNat_pos_of_le_zero

theorem le_zero_of_toNat_pos : forall (x : Int), 0 < (1 - x).toNat → x ≤ 0
  | Int.ofNat 0, _ => Int.le_refl 0
  | Int.ofNat 1, h => nomatch h
  | Int.ofNat (_ + 2), h => nomatch h
  | Int.negSucc k, _ => Int.le_of_lt (Int.negSucc_lt_zero k)

#print axioms le_zero_of_toNat_pos

theorem toNat_le_zero_of_pos : forall (x : Int), 0 < x → (1 - x).toNat ≤ 0
  | Int.ofNat 0, h => nomatch h
  | Int.ofNat 1, _ => Nat.le_refl 0
  | Int.ofNat (_ + 2), _ => Nat.le_refl 0
  | Int.negSucc _, h => nomatch h

#print axioms toNat_le_zero_of_pos

theorem pos_of_toNat_le_zero : forall (x : Int), (1 - x).toNat ≤ 0 → 0 < x
  | Int.ofNat 0, h => nomatch h
  | Int.ofNat (k + 1), _ => Int.ofNat_lt.mpr (Nat.zero_lt_succ k)
  | Int.negSucc _, h => nomatch h

#print axioms pos_of_toNat_le_zero

theorem intLeZeroBool_true_of_le : forall (x : Int), x ≤ 0 → intLeZeroBool x = true
  | x, h => natLtBool_true_of_lt 0 (1 - x).toNat (toNat_pos_of_le_zero x h)

#print axioms intLeZeroBool_true_of_le

theorem intLeZeroBool_false_of_pos : forall (x : Int), 0 < x → intLeZeroBool x = false
  | x, h => natLtBool_false_of_ge 0 (1 - x).toNat (toNat_le_zero_of_pos x h)

#print axioms intLeZeroBool_false_of_pos

theorem intLeZeroBool_le_of_true : forall (x : Int), intLeZeroBool x = true → x ≤ 0
  | x, h => le_zero_of_toNat_pos x (natLtBool_lt_of_true 0 (1 - x).toNat h)

#print axioms intLeZeroBool_le_of_true

theorem intLeZeroBool_pos_of_false : forall (x : Int), intLeZeroBool x = false → 0 < x
  | x, h => pos_of_toNat_le_zero x (natLtBool_ge_of_false 0 (1 - x).toNat h)

#print axioms intLeZeroBool_pos_of_false

theorem add_le_add_step : forall (x y a b : Nat), a ≤ b → x ≤ y → x + a ≤ y + b
  | _, _, _, _, hab, hxy => Nat.add_le_add hxy hab

#print axioms add_le_add_step

theorem mul_le_mul_left_nat : forall (k a b : Nat), a ≤ b → k * a ≤ k * b
  | k, _, _, h => Nat.mul_le_mul_left k h

#print axioms mul_le_mul_left_nat

def write5mBps : Nat := 12500
def write1hBps : Nat := 20000
def hitBps : Nat := 1000
def uncachedBps : Nat := 10000
def batch50Bps : Nat := 5000
def ttl5mSec : Nat := 300
def ttl1hSec : Nat := 3600

def cacheStepBps (ttlSec writeBps hitRateBps deltaSec : Nat) (isFirst : Bool) : Nat :=
  match isFirst with
  | true => writeBps
  | false =>
    match natLeBool deltaSec ttlSec with
    | true => hitRateBps
    | false => writeBps

def simCacheTraceBps (ttlSec writeBps hitRateBps deltaSec : Nat) : Nat → Nat
  | 0 => 0
  | 1 => cacheStepBps ttlSec writeBps hitRateBps deltaSec true
  | m + 2 =>
    simCacheTraceBps ttlSec writeBps hitRateBps deltaSec (m + 1) +
    cacheStepBps ttlSec writeBps hitRateBps deltaSec false

def simCache5mBps (deltaSec n : Nat) : Nat :=
  simCacheTraceBps ttl5mSec write5mBps hitBps deltaSec n

def simCache1hBps (deltaSec n : Nat) : Nat :=
  simCacheTraceBps ttl1hSec write1hBps hitBps deltaSec n

def simUncachedBps : Nat → Nat
  | 0 => 0
  | k + 1 => simUncachedBps k + uncachedBps

def simBatch50Bps : Nat → Nat
  | 0 => 0
  | k + 1 => simBatch50Bps k + batch50Bps

theorem simUncachedBps_closed : forall (n : Nat), simUncachedBps n = n * 10000
  | 0 => rfl
  | k + 1 => by
    rw [simUncachedBps, uncachedBps, simUncachedBps_closed k, ← Nat.succ_mul]

#print axioms simUncachedBps_closed

theorem simBatch50Bps_closed : forall (n : Nat), simBatch50Bps n = n * 5000
  | 0 => rfl
  | k + 1 => by
    rw [simBatch50Bps, batch50Bps, simBatch50Bps_closed k, ← Nat.succ_mul]

#print axioms simBatch50Bps_closed

theorem simCacheTrace5m_expired :
    forall (n delta_s : Nat),
      300 < delta_s →
      simCacheTraceBps 300 12500 1000 delta_s n = n * 12500
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | m + 2, delta_s, hgt => by
    unfold simCacheTraceBps
    rw [simCacheTrace5m_expired (m + 1) delta_s hgt]
    unfold cacheStepBps
    rw [natLeBool_false_of_gt delta_s 300 hgt, ← Nat.succ_mul]

#print axioms simCacheTrace5m_expired

theorem simCache5mBps_expired_closed :
    forall (n delta_s : Nat), 300 < delta_s → simCache5mBps delta_s n = n * 12500
  | n, delta_s, hgt => simCacheTrace5m_expired n delta_s hgt

#print axioms simCache5mBps_expired_closed

theorem m_add_one_ge_one : forall (m : Nat), 1 ≤ m + 1
  | m => Nat.succ_le_succ (Nat.zero_le m)

#print axioms m_add_one_ge_one

theorem simCacheTrace1h_hit :
    forall (n delta_s : Nat),
      1 ≤ n → delta_s ≤ 3600 →
      simCacheTraceBps 3600 20000 1000 delta_s n = 20000 + (n - 1) * 1000
  | 0, _, hn, _ => nomatch hn
  | 1, _, _, _ => rfl
  | m + 2, delta_s, _, hle => by
    rw [simCacheTraceBps, cacheStepBps, natLeBool_true_of_le delta_s 3600 hle,
      simCacheTrace1h_hit (m + 1) delta_s (m_add_one_ge_one m) hle]
    show (20000 + m * 1000) + 1000 = 20000 + (m + 1) * 1000
    rw [Nat.add_assoc, ← Nat.succ_mul]

#print axioms simCacheTrace1h_hit

theorem simCache1hBps_hit_closed :
    forall (n delta_s : Nat),
      1 ≤ n → delta_s ≤ 3600 →
      simCache1hBps delta_s n = 20000 + (n - 1) * 1000
  | n, delta_s, hn, hle => simCacheTrace1h_hit n delta_s hn hle

#print axioms simCache1hBps_hit_closed

theorem T1_cache_5m_vs_1h_interarrival_envelope :
    forall (n delta_s : Nat),
      1 ≤ n → 300 < delta_s → delta_s ≤ 3600 →
      simCache5mBps delta_s n = n * 12500 ∧
      simCache1hBps delta_s n = 20000 + (n - 1) * 1000
  | n, delta_s, hn, hgt, hle =>
    ⟨simCache5mBps_expired_closed n delta_s hgt, simCache1hBps_hit_closed n delta_s hn hle⟩

#print axioms T1_cache_5m_vs_1h_interarrival_envelope

theorem one_le_of_two_le : forall (n : Nat), 2 ≤ n → 1 ≤ n
  | _, h => Nat.le_of_succ_le h

#print axioms one_le_of_two_le

theorem bound_1h_lt_5m_aux :
    forall (k : Nat), 20000 + (k + 1) * 1000 < (k + 2) * 12500
  | 0 => Nat.lt_of_sub_eq_succ rfl
  | k + 1 => by
    have ih := bound_1h_lt_5m_aux k
    have hstep : 1000 ≤ 12500 := Nat.le_of_lt (Nat.lt_of_sub_eq_succ rfl)
    have hsum := Nat.add_lt_add_of_lt_of_le ih hstep
    rw [Nat.add_assoc, ← Nat.succ_mul (k + 1) 1000, ← Nat.succ_mul (k + 2) 12500] at hsum
    exact hsum

#print axioms bound_1h_lt_5m_aux

theorem bound_1h_lt_5m_ge_2 :
    forall (n : Nat), 2 ≤ n → 20000 + (n - 1) * 1000 < n * 12500
  | 0, h => nomatch h
  | 1, h => nomatch h
  | k + 2, _ => bound_1h_lt_5m_aux k

#print axioms bound_1h_lt_5m_ge_2

theorem T2_cache_1h_strictly_cheaper_than_5m_ge_2 :
    forall (n delta_s : Nat),
      2 ≤ n → 300 < delta_s → delta_s ≤ 3600 →
      simCache1hBps delta_s n < simCache5mBps delta_s n ∧
      20000 + (n - 1) * 1000 < n * 12500
  | n, delta_s, hn, hgt, hle => by
    have hb := bound_1h_lt_5m_ge_2 n hn
    refine ⟨?_, hb⟩
    rw [simCache1hBps_hit_closed n delta_s (one_le_of_two_le n hn) hle,
      simCache5mBps_expired_closed n delta_s hgt]
    exact hb

#print axioms T2_cache_1h_strictly_cheaper_than_5m_ge_2

theorem one_le_of_three_le : forall (n : Nat), 3 ≤ n → 1 ≤ n
  | _, h => Nat.le_of_succ_le (Nat.le_of_succ_le h)

#print axioms one_le_of_three_le

theorem bound_1h_lt_uncached_aux :
    forall (k : Nat), 20000 + (k + 2) * 1000 < (k + 3) * 10000
  | 0 => Nat.lt_of_sub_eq_succ rfl
  | k + 1 => by
    have ih := bound_1h_lt_uncached_aux k
    have hstep : 1000 ≤ 10000 := Nat.le_of_lt (Nat.lt_of_sub_eq_succ rfl)
    have hsum := Nat.add_lt_add_of_lt_of_le ih hstep
    rw [Nat.add_assoc, ← Nat.succ_mul (k + 2) 1000, ← Nat.succ_mul (k + 3) 10000] at hsum
    exact hsum

#print axioms bound_1h_lt_uncached_aux

theorem bound_1h_lt_uncached_ge_3 :
    forall (n : Nat), 3 ≤ n → 20000 + (n - 1) * 1000 < n * 10000
  | 0, h => nomatch h
  | 1, h => nomatch h
  | 2, h => nomatch h
  | k + 3, _ => bound_1h_lt_uncached_aux k

#print axioms bound_1h_lt_uncached_ge_3

theorem T3_cache_1h_strictly_cheaper_than_uncached_ge_3 :
    forall (n delta_s : Nat),
      3 ≤ n → delta_s ≤ 3600 →
      simCache1hBps delta_s n < simUncachedBps n ∧
      20000 + (n - 1) * 1000 < n * 10000
  | n, delta_s, hn, hle => by
    have hb := bound_1h_lt_uncached_ge_3 n hn
    refine ⟨?_, hb⟩
    rw [simCache1hBps_hit_closed n delta_s (one_le_of_three_le n hn) hle,
      simUncachedBps_closed n]
    exact hb

#print axioms T3_cache_1h_strictly_cheaper_than_uncached_ge_3

theorem single_shot_step1 : forall (u : Nat), 0 < u → 5000 * u < 10000 * u
  | _, hpos => Nat.mul_lt_mul_of_pos_right (Nat.lt_of_sub_eq_succ rfl) hpos

#print axioms single_shot_step1

theorem single_shot_step2 : forall (u : Nat), 0 < u → 10000 * u < 12500 * u
  | _, hpos => Nat.mul_lt_mul_of_pos_right (Nat.lt_of_sub_eq_succ rfl) hpos

#print axioms single_shot_step2

theorem single_shot_step3 : forall (u : Nat), 0 < u → 12500 * u < 20000 * u
  | _, hpos => Nat.mul_lt_mul_of_pos_right (Nat.lt_of_sub_eq_succ rfl) hpos

#print axioms single_shot_step3

theorem T4_single_shot_cost_hierarchy :
    forall (delta_s base_units : Nat),
      0 < base_units →
      simBatch50Bps 1 * base_units < simUncachedBps 1 * base_units ∧
      simUncachedBps 1 * base_units < simCache5mBps delta_s 1 * base_units ∧
      simCache5mBps delta_s 1 * base_units < simCache1hBps delta_s 1 * base_units
  | _delta_s, base_units, hpos =>
    ⟨single_shot_step1 base_units hpos,
      ⟨single_shot_step2 base_units hpos, single_shot_step3 base_units hpos⟩⟩

#print axioms T4_single_shot_cost_hierarchy

def storageSurchargeMicroUsd (storage_micro_usd_per_hr hold_hours : Nat) : Nat :=
  storage_micro_usd_per_hr * hold_hours

def totalCachedCostMicroUsd
    (token_cached_micro_usd storage_micro_usd_per_hr hold_hours : Nat) : Nat :=
  token_cached_micro_usd + storageSurchargeMicroUsd storage_micro_usd_per_hr hold_hours

def netCacheSavingsMicroUsd
    (uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours : Nat) : Int :=
  (uncached_micro_usd : Int) -
  (totalCachedCostMicroUsd token_cached_micro_usd storage_micro_usd_per_hr hold_hours : Int)

def shouldCacheBypass
    (uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours : Nat) : Bool :=
  intLeZeroBool
    (netCacheSavingsMicroUsd uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours)

def routedEffectiveCostMicroUsd
    (uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours : Nat) : Nat :=
  match shouldCacheBypass uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours with
  | true => uncached_micro_usd
  | false => totalCachedCostMicroUsd token_cached_micro_usd storage_micro_usd_per_hr hold_hours

theorem t5_dir1 :
    forall (u c r h : Nat),
      0 < netCacheSavingsMicroUsd u c r h → c + r * h < u
  | _, _, _, _, hpos => Int.ofNat_lt.mp (Int.lt_of_sub_pos hpos)

#print axioms t5_dir1

theorem t5_dir2 :
    forall (u c r h : Nat),
      c + r * h < u → 0 < netCacheSavingsMicroUsd u c r h
  | _, _, _, _, hlt => Int.sub_pos_of_lt (Int.ofNat_lt.mpr hlt)

#print axioms t5_dir2

theorem t5_dir3 :
    forall (u c r h : Nat),
      shouldCacheBypass u c r h = false → c + r * h < u
  | u, c, r, h, hf =>
    t5_dir1 u c r h (intLeZeroBool_pos_of_false (netCacheSavingsMicroUsd u c r h) hf)

#print axioms t5_dir3

theorem t5_dir4 :
    forall (u c r h : Nat),
      c + r * h < u → shouldCacheBypass u c r h = false
  | u, c, r, h, hlt =>
    intLeZeroBool_false_of_pos (netCacheSavingsMicroUsd u c r h) (t5_dir2 u c r h hlt)

#print axioms t5_dir4

theorem T5_storage_net_savings_positive_threshold :
    forall (uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours : Nat),
      (0 < netCacheSavingsMicroUsd uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours →
        token_cached_micro_usd + storage_micro_usd_per_hr * hold_hours < uncached_micro_usd) ∧
      (token_cached_micro_usd + storage_micro_usd_per_hr * hold_hours < uncached_micro_usd →
        0 < netCacheSavingsMicroUsd uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours) ∧
      (shouldCacheBypass uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours = false →
        token_cached_micro_usd + storage_micro_usd_per_hr * hold_hours < uncached_micro_usd) ∧
      (token_cached_micro_usd + storage_micro_usd_per_hr * hold_hours < uncached_micro_usd →
        shouldCacheBypass uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours = false)
  | u, c, r, h => ⟨t5_dir1 u c r h, ⟨t5_dir2 u c r h, ⟨t5_dir3 u c r h, t5_dir4 u c r h⟩⟩⟩

#print axioms T5_storage_net_savings_positive_threshold

theorem le_zero_of_neg : forall (x : Int), x < 0 → x ≤ 0
  | _, h => Int.le_of_lt h

#print axioms le_zero_of_neg

theorem T6_negative_net_savings_triggers_cache_bypass :
    forall (uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours : Nat),
      netCacheSavingsMicroUsd uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours < 0 →
      shouldCacheBypass uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours = true
  | u, c, r, h, hneg =>
    intLeZeroBool_true_of_le (netCacheSavingsMicroUsd u c r h)
      (le_zero_of_neg (netCacheSavingsMicroUsd u c r h) hneg)

#print axioms T6_negative_net_savings_triggers_cache_bypass

theorem le_of_sub_pos : forall (u total : Nat), 0 < (u : Int) - (total : Int) → total ≤ u
  | _, _, h => Nat.le_of_lt (Int.ofNat_lt.mp (Int.lt_of_sub_pos h))

#print axioms le_of_sub_pos

theorem routed_branch_le :
    forall (b : Bool) (u total : Nat),
      intLeZeroBool ((u : Int) - (total : Int)) = b →
      (match b with | true => u | false => total) ≤ u
  | true, u, _, _ => Nat.le_refl u
  | false, u, total, hb =>
    le_of_sub_pos u total (intLeZeroBool_pos_of_false ((u : Int) - (total : Int)) hb)

#print axioms routed_branch_le

theorem T7_cache_bypass_caps_routed_cost_at_uncached :
    forall (uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours : Nat),
      routedEffectiveCostMicroUsd uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_hours ≤
      uncached_micro_usd
  | u, c, r, h =>
    routed_branch_le (shouldCacheBypass u c r h) u (totalCachedCostMicroUsd c r h) rfl

#print axioms T7_cache_bypass_caps_routed_cost_at_uncached

def allowBuiltinToolCall (used_today free_limit : Nat) (zero_card_lock : Bool) : Bool :=
  match natLtBool used_today free_limit with
  | true => true
  | false =>
    match zero_card_lock with
    | true => false
    | false => true

def stepOverageMicroUsd
    (used_today free_limit : Nat) (zero_card_lock : Bool) (fee_micro_usd : Nat) : Nat :=
  match allowBuiltinToolCall used_today free_limit zero_card_lock with
  | false => 0
  | true =>
    match natLtBool used_today free_limit with
    | true => 0
    | false => fee_micro_usd

def nextUsedCount (used_today free_limit : Nat) (zero_card_lock : Bool) : Nat :=
  match allowBuiltinToolCall used_today free_limit zero_card_lock with
  | true => used_today + 1
  | false => used_today

def traceOverageMicroUsd
    (used_today free_limit : Nat) (zero_card_lock : Bool) (fee_micro_usd : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    stepOverageMicroUsd used_today free_limit zero_card_lock fee_micro_usd +
    traceOverageMicroUsd
      (nextUsedCount used_today free_limit zero_card_lock)
      free_limit zero_card_lock fee_micro_usd k

theorem T8_exhausted_free_quota_zero_card_lock_fail_closed :
    forall (used_today free_limit : Nat),
      free_limit ≤ used_today →
      allowBuiltinToolCall used_today free_limit true = false
  | used_today, free_limit, hexh => by
    unfold allowBuiltinToolCall
    rw [natLtBool_false_of_ge used_today free_limit hexh]

#print axioms T8_exhausted_free_quota_zero_card_lock_fail_closed

theorem stepOverage_zero_card_branch :
    forall (inFree : Bool) (fee_micro_usd : Nat),
      (match (match inFree with | true => true | false => false) with
        | false => 0
        | true => match inFree with | true => 0 | false => fee_micro_usd) = 0
  | true, _ => rfl
  | false, _ => rfl

#print axioms stepOverage_zero_card_branch

theorem stepOverage_zero_card_eq_zero :
    forall (used_today free_limit fee_micro_usd : Nat),
      stepOverageMicroUsd used_today free_limit true fee_micro_usd = 0
  | used_today, free_limit, fee_micro_usd =>
    stepOverage_zero_card_branch (natLtBool used_today free_limit) fee_micro_usd

#print axioms stepOverage_zero_card_eq_zero

theorem traceOverage_zero_card_eq_zero :
    forall (num_requests used_today free_limit fee_micro_usd : Nat),
      traceOverageMicroUsd used_today free_limit true fee_micro_usd num_requests = 0
  | 0, _, _, _ => rfl
  | k + 1, used_today, free_limit, fee_micro_usd => by
    rw [traceOverageMicroUsd,
      stepOverage_zero_card_eq_zero used_today free_limit fee_micro_usd,
      traceOverage_zero_card_eq_zero k
        (nextUsedCount used_today free_limit true) free_limit fee_micro_usd]

#print axioms traceOverage_zero_card_eq_zero

theorem T9_zero_card_lock_overage_zero_invariant :
    forall (num_requests used_today free_limit fee_micro_usd : Nat),
      stepOverageMicroUsd used_today free_limit true fee_micro_usd = 0 ∧
      traceOverageMicroUsd used_today free_limit true fee_micro_usd num_requests = 0
  | num_requests, used_today, free_limit, fee_micro_usd =>
    ⟨stepOverage_zero_card_eq_zero used_today free_limit fee_micro_usd,
      traceOverage_zero_card_eq_zero num_requests used_today free_limit fee_micro_usd⟩

#print axioms T9_zero_card_lock_overage_zero_invariant

theorem allow_unlocked_eq_true :
    forall (inFree : Bool),
      (match inFree with | true => true | false => true) = true
  | true => rfl
  | false => rfl

#print axioms allow_unlocked_eq_true

theorem lt_trans_le : forall (u f1 f2 : Nat), u < f1 → f1 ≤ f2 → u < f2
  | _, _, _, hlt, hle => Nat.lt_of_lt_of_le hlt hle

#print axioms lt_trans_le

theorem allow_locked_in_free :
    forall (inFree : Bool) (u f1 : Nat),
      natLtBool u f1 = inFree →
      (match inFree with | true => true | false => false) = true →
      u < f1
  | true, u, f1, hlt, _ => natLtBool_lt_of_true u f1 hlt
  | false, _, _, _, h => nomatch h

#print axioms allow_locked_in_free

theorem T10_builtin_tool_quota_monotonic_acceptance :
    forall (used_today free_limit_1 free_limit_2 : Nat) (zero_card_lock : Bool),
      free_limit_1 ≤ free_limit_2 →
      allowBuiltinToolCall used_today free_limit_1 zero_card_lock = true →
      allowBuiltinToolCall used_today free_limit_2 zero_card_lock = true
  | used_today, _f1, free_limit_2, false, _, _ =>
    allow_unlocked_eq_true (natLtBool used_today free_limit_2)
  | used_today, free_limit_1, free_limit_2, true, hle, hacc => by
    unfold allowBuiltinToolCall
    rw [natLtBool_true_of_lt used_today free_limit_2
      (lt_trans_le used_today free_limit_1 free_limit_2
        (allow_locked_in_free (natLtBool used_today free_limit_1) used_today free_limit_1 rfl hacc)
        hle)]

#print axioms T10_builtin_tool_quota_monotonic_acceptance

def cohortCutoffTimestamp (T_prev T_next period_days t : Nat) : Nat :=
  match natLeBool t T_prev with
  | true => T_prev
  | false =>
    match natLeBool t T_next with
    | true => T_next
    | false => T_next + period_days

def cohortDecisionDay (T_prev T_next period_days review_sla t : Nat) : Nat :=
  cohortCutoffTimestamp T_prev T_next period_days t + review_sla

def cohortDecisionDelay (T_prev T_next period_days review_sla t1 t2 : Nat) : Int :=
  (cohortDecisionDay T_prev T_next period_days review_sla t2 : Int) -
  (cohortDecisionDay T_prev T_next period_days review_sla t1 : Int)

def misclassBoundByDuration (init_bound_bps step_decay_bps : Nat) : Nat → Nat
  | 0 => init_bound_bps
  | d + 1 => misclassBoundByDuration init_bound_bps step_decay_bps d - step_decay_bps

def silentRejectFalseClassBoundBps
    (init_bound_bps step_decay_bps T_prev t : Nat) : Nat :=
  misclassBoundByDuration init_bound_bps step_decay_bps (t - T_prev)

theorem gt_prev_of_chain : forall (T_prev t1 t2 : Nat), T_prev < t1 → t1 ≤ t2 → T_prev < t2
  | _, _, _, h1, h2 => Nat.lt_of_lt_of_le h1 h2

#print axioms gt_prev_of_chain

theorem le_next_of_chain : forall (t1 t2 T_next : Nat), t1 ≤ t2 → t2 ≤ T_next → t1 ≤ T_next
  | _, _, _, h1, h2 => Nat.le_trans h1 h2

#print axioms le_next_of_chain

theorem cohortCutoff_in_window :
    forall (T_prev T_next period_days t : Nat),
      T_prev < t → t ≤ T_next →
      cohortCutoffTimestamp T_prev T_next period_days t = T_next
  | T_prev, T_next, period_days, t, hgt, hle => by
    unfold cohortCutoffTimestamp
    rw [natLeBool_false_of_gt t T_prev hgt, natLeBool_true_of_le t T_next hle]

#print axioms cohortCutoff_in_window

theorem T11_same_monthly_cohort_zero_decision_delay :
    forall (T_prev T_next period_days review_sla t1 t2 : Nat),
      T_prev < t1 → t1 ≤ t2 → t2 ≤ T_next →
      cohortDecisionDay T_prev T_next period_days review_sla t1 =
        cohortDecisionDay T_prev T_next period_days review_sla t2 ∧
      cohortDecisionDelay T_prev T_next period_days review_sla t1 t2 = 0
  | T_prev, T_next, period_days, review_sla, t1, t2, hprev1, h12, h2next => by
    have hc1 := cohortCutoff_in_window T_prev T_next period_days t1 hprev1
      (le_next_of_chain t1 t2 T_next h12 h2next)
    have hc2 := cohortCutoff_in_window T_prev T_next period_days t2
      (gt_prev_of_chain T_prev t1 t2 hprev1 h12) h2next
    have hday : cohortDecisionDay T_prev T_next period_days review_sla t1 =
        cohortDecisionDay T_prev T_next period_days review_sla t2 := by
      unfold cohortDecisionDay
      rw [hc1, hc2]
    refine ⟨hday, ?_⟩
    unfold cohortDecisionDelay
    rw [hday, Int.sub_self]

#print axioms T11_same_monthly_cohort_zero_decision_delay

theorem sub_le_of_le : forall (x y s : Nat), x ≤ y → x - s ≤ y
  | x, _, s, h => Nat.le_trans (Nat.sub_le x s) h

#print axioms sub_le_of_le

theorem misclassBoundByDuration_step_le :
    forall (init_bound_bps step_decay_bps d k : Nat),
      misclassBoundByDuration init_bound_bps step_decay_bps (d + k) ≤
      misclassBoundByDuration init_bound_bps step_decay_bps d
  | init_bound_bps, step_decay_bps, d, 0 =>
    Nat.le_refl (misclassBoundByDuration init_bound_bps step_decay_bps d)
  | init_bound_bps, step_decay_bps, d, k + 1 =>
    sub_le_of_le
      (misclassBoundByDuration init_bound_bps step_decay_bps (d + k))
      (misclassBoundByDuration init_bound_bps step_decay_bps d)
      step_decay_bps
      (misclassBoundByDuration_step_le init_bound_bps step_decay_bps d k)

#print axioms misclassBoundByDuration_step_le

theorem duration_split_le :
    forall (T_prev t1 t2 : Nat),
      T_prev ≤ t1 → t1 ≤ t2 → t2 - T_prev = (t1 - T_prev) + (t2 - t1)
  | T_prev, t1, t2, hprev, h12 => by
    have hsum : ((t1 - T_prev) + (t2 - t1)) + T_prev = t2 := by
      rw [Nat.add_comm (t1 - T_prev) (t2 - t1), Nat.add_assoc,
        Nat.sub_add_cancel hprev, Nat.sub_add_cancel h12]
    have hsub := congrArg (fun z => z - T_prev) hsum
    rw [Nat.add_sub_cancel] at hsub
    exact hsub.symm

#print axioms duration_split_le

theorem T12_silent_reject_misclass_bound_monotone_decreasing :
    forall (init_bound_bps step_decay_bps T_prev t1 t2 : Nat),
      T_prev ≤ t1 → t1 ≤ t2 →
      silentRejectFalseClassBoundBps init_bound_bps step_decay_bps T_prev t2 ≤
      silentRejectFalseClassBoundBps init_bound_bps step_decay_bps T_prev t1
  | init_bound_bps, step_decay_bps, T_prev, t1, t2, hprev, h12 => by
    unfold silentRejectFalseClassBoundBps
    rw [duration_split_le T_prev t1 t2 hprev h12]
    exact misclassBoundByDuration_step_le init_bound_bps step_decay_bps (t1 - T_prev) (t2 - t1)

#print axioms T12_silent_reject_misclass_bound_monotone_decreasing

theorem duration_split_lt :
    forall (T_prev t1 t2 : Nat),
      T_prev ≤ t1 → t1 < t2 → t2 - T_prev = ((t1 - T_prev) + 1) + (t2 - t1 - 1)
  | T_prev, t1, t2, hprev, hlt => by
    have ht1 : t1 + 1 ≤ t2 := hlt
    have hsub1 : t2 - t1 - 1 = t2 - (t1 + 1) := Nat.sub_sub t2 t1 1
    rw [hsub1]
    have hsum : (((t1 - T_prev) + 1) + (t2 - (t1 + 1))) + T_prev = t2 := by
      rw [Nat.add_comm ((t1 - T_prev) + 1) (t2 - (t1 + 1)), Nat.add_assoc,
        Nat.add_right_comm (t1 - T_prev) 1 T_prev,
        Nat.sub_add_cancel hprev, Nat.sub_add_cancel ht1]
    have hsub := congrArg (fun z => z - T_prev) hsum
    rw [Nat.add_sub_cancel] at hsub
    exact hsub.symm

#print axioms duration_split_lt

theorem strict_sub_chain :
    forall (a b step_decay : Nat),
      0 < step_decay → 0 < b → a ≤ b - step_decay → a < b
  | _, 0, _, _, hb, _ => nomatch hb
  | _, _, 0, hs, _, _ => nomatch hs
  | a, m + 1, k + 1, _, _, hle => by
    rw [Nat.succ_sub_succ] at hle
    exact Nat.lt_succ_of_le (Nat.le_trans hle (Nat.sub_le m k))

#print axioms strict_sub_chain

theorem T13_silent_reject_misclass_bound_strict_decrease_before_floor :
    forall (init_bound_bps step_decay_bps T_prev t1 t2 : Nat),
      T_prev ≤ t1 → t1 < t2 → 0 < step_decay_bps →
      0 < silentRejectFalseClassBoundBps init_bound_bps step_decay_bps T_prev t1 →
      silentRejectFalseClassBoundBps init_bound_bps step_decay_bps T_prev t2 <
      silentRejectFalseClassBoundBps init_bound_bps step_decay_bps T_prev t1
  | init_bound_bps, step_decay_bps, T_prev, t1, t2, hprev, hlt, hdec, hpos => by
    unfold silentRejectFalseClassBoundBps
    rw [duration_split_lt T_prev t1 t2 hprev hlt]
    exact strict_sub_chain
      (misclassBoundByDuration init_bound_bps step_decay_bps (((t1 - T_prev) + 1) + (t2 - t1 - 1)))
      (misclassBoundByDuration init_bound_bps step_decay_bps (t1 - T_prev))
      step_decay_bps hdec hpos
      (misclassBoundByDuration_step_le init_bound_bps step_decay_bps ((t1 - T_prev) + 1) (t2 - t1 - 1))

#print axioms T13_silent_reject_misclass_bound_strict_decrease_before_floor

theorem netSavings_monotone_le_zero :
    forall (u c r h1 h2 : Nat),
      r * h1 ≤ r * h2 →
      netCacheSavingsMicroUsd u c r h1 ≤ 0 →
      netCacheSavingsMicroUsd u c r h2 ≤ 0
  | u, c, r, h1, h2, hm, hle0 => by
    have hu1 : u ≤ c + r * h1 := Int.ofNat_le.mp (Int.le_of_sub_nonpos hle0)
    have hc12 : c + r * h1 ≤ c + r * h2 := Nat.add_le_add_left hm c
    exact Int.sub_nonpos_of_le (Int.ofNat_le.mpr (Nat.le_trans hu1 hc12))

#print axioms netSavings_monotone_le_zero

theorem T14_storage_hold_hours_monotone_bypass :
    forall (uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_1 hold_2 : Nat),
      hold_1 ≤ hold_2 →
      shouldCacheBypass uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_1 = true →
      shouldCacheBypass uncached_micro_usd token_cached_micro_usd storage_micro_usd_per_hr hold_2 = true
  | u, c, r, h1, h2, hle, hb1 =>
    intLeZeroBool_true_of_le
      (netCacheSavingsMicroUsd u c r h2)
      (netSavings_monotone_le_zero u c r h1 h2
        (mul_le_mul_left_nat r h1 h2 hle)
        (intLeZeroBool_le_of_true (netCacheSavingsMicroUsd u c r h1) hb1))

#print axioms T14_storage_hold_hours_monotone_bypass

theorem cohortCutoff_at_or_before_prev :
    forall (T_prev T_next period_days t : Nat),
      t ≤ T_prev →
      cohortCutoffTimestamp T_prev T_next period_days t = T_prev
  | T_prev, T_next, period_days, t, hle => by
    unfold cohortCutoffTimestamp
    rw [natLeBool_true_of_le t T_prev hle]

#print axioms cohortCutoff_at_or_before_prev

theorem natCast_add_sub_right :
    forall (a b k : Nat), ((a + k : Nat) : Int) - ((b + k : Nat) : Int) = (a : Int) - (b : Int)
  | a, b, k => by
    rw [Int.natCast_add, Int.natCast_add, Int.add_sub_add_right]

#print axioms natCast_add_sub_right

theorem rollover_delay_eq :
    forall (T_prev T_next period_days review_sla t1 t2 : Nat),
      cohortCutoffTimestamp T_prev T_next period_days t1 = T_prev →
      cohortCutoffTimestamp T_prev T_next period_days t2 = T_next →
      cohortDecisionDelay T_prev T_next period_days review_sla t1 t2 =
        (T_next : Int) - (T_prev : Int)
  | T_prev, T_next, period_days, review_sla, t1, t2, hc1, hc2 => by
    unfold cohortDecisionDelay cohortDecisionDay
    rw [hc1, hc2]
    exact natCast_add_sub_right T_next T_prev review_sla

#print axioms rollover_delay_eq

theorem rollover_delay_pos :
    forall (T_prev T_next t2 : Nat),
      T_prev < t2 → t2 ≤ T_next → T_prev < T_next
  | _, _, _, h1, h2 => Nat.lt_of_lt_of_le h1 h2

#print axioms rollover_delay_pos

theorem T15_cohort_boundary_rollover_positive_delay :
    forall (T_prev T_next period_days review_sla t1 t2 : Nat),
      t1 ≤ T_prev → T_prev < t2 → t2 ≤ T_next →
      cohortDecisionDelay T_prev T_next period_days review_sla t1 t2 =
        (T_next : Int) - (T_prev : Int) ∧
      0 < cohortDecisionDelay T_prev T_next period_days review_sla t1 t2
  | T_prev, T_next, period_days, review_sla, t1, t2, h1prev, hprev2, h2next => by
    have heq := rollover_delay_eq T_prev T_next period_days review_sla t1 t2
      (cohortCutoff_at_or_before_prev T_prev T_next period_days t1 h1prev)
      (cohortCutoff_in_window T_prev T_next period_days t2 hprev2 h2next)
    refine ⟨heq, ?_⟩
    rw [heq]
    exact Int.sub_pos_of_lt (Int.ofNat_lt.mpr (rollover_delay_pos T_prev T_next t2 hprev2 h2next))

#print axioms T15_cohort_boundary_rollover_positive_delay

def implicitZeroStorageScaledCost3600 (expected_hits p_in : Nat) : Nat :=
  expected_hits * p_in * 3600

def explicitContextCacheScaledCost3600
    (expected_hits p_hit storage_hr ttl_seconds : Nat) : Nat :=
  expected_hits * p_hit * 3600 + storage_hr * ttl_seconds

def shouldUseGeminiExplicitCache
    (expected_hits p_in p_hit storage_hr ttl_seconds : Nat) : Bool :=
  natLtBool (storage_hr * ttl_seconds) (expected_hits * (p_in - p_hit) * 3600)

theorem hits_sub_split_step :
    forall (a b c p_in p_hit : Nat),
      p_hit ≤ p_in →
      a + b = c →
      (a + (p_in - p_hit)) + (b + p_hit) = c + p_in
  | a, b, c, p_in, p_hit, hle, habc => by
    rw [Nat.add_assoc a (p_in - p_hit) (b + p_hit),
      Nat.add_left_comm (p_in - p_hit) b p_hit,
      Nat.sub_add_cancel hle,
      ← Nat.add_assoc a b p_in,
      habc]

#print axioms hits_sub_split_step

theorem hits_mul_sub_split :
    forall (expected_hits p_in p_hit : Nat),
      p_hit ≤ p_in →
      expected_hits * (p_in - p_hit) + expected_hits * p_hit = expected_hits * p_in
  | 0, _, _, _ => by
    rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | k + 1, p_in, p_hit, hle => by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul]
    exact hits_sub_split_step
      (k * (p_in - p_hit)) (k * p_hit) (k * p_in) p_in p_hit hle
      (hits_mul_sub_split k p_in p_hit hle)

#print axioms hits_mul_sub_split

theorem gemini_implicit_le_explicit_aux :
    forall (diff_sum hit_sum in_sum storage_term : Nat),
      diff_sum + hit_sum = in_sum →
      ¬ (diff_sum * 3600 > storage_term) →
      in_sum * 3600 ≤ hit_sum * 3600 + storage_term
  | diff_sum, hit_sum, in_sum, storage_term, hsum, hnotgt => by
    have hle : diff_sum * 3600 ≤ storage_term := Nat.not_lt.mp hnotgt
    rw [← hsum, Nat.add_mul, Nat.add_comm (diff_sum * 3600) (hit_sum * 3600)]
    exact Nat.add_le_add_left hle (hit_sum * 3600)

#print axioms gemini_implicit_le_explicit_aux

theorem gemini_gate_false_of_not_gt :
    forall (lhs rhs : Nat),
      ¬ (lhs > rhs) → natLtBool rhs lhs = false
  | lhs, rhs, hng => natLtBool_false_of_ge rhs lhs (Nat.not_lt.mp hng)

#print axioms gemini_gate_false_of_not_gt

theorem T16_gemini_explicit_cache_storage_breakeven :
    forall (expected_hits p_in p_hit storage_hr ttl_seconds : Nat),
      p_hit ≤ p_in →
      ¬ (expected_hits * (p_in - p_hit) * 3600 > storage_hr * ttl_seconds) →
      implicitZeroStorageScaledCost3600 expected_hits p_in ≤
        explicitContextCacheScaledCost3600 expected_hits p_hit storage_hr ttl_seconds ∧
      shouldUseGeminiExplicitCache expected_hits p_in p_hit storage_hr ttl_seconds = false
  | expected_hits, p_in, p_hit, storage_hr, ttl_seconds, hle, hnotgt =>
    ⟨gemini_implicit_le_explicit_aux
        (expected_hits * (p_in - p_hit))
        (expected_hits * p_hit)
        (expected_hits * p_in)
        (storage_hr * ttl_seconds)
        (hits_mul_sub_split expected_hits p_in p_hit hle)
        hnotgt,
      gemini_gate_false_of_not_gt
        (expected_hits * (p_in - p_hit) * 3600)
        (storage_hr * ttl_seconds)
        hnotgt⟩

#print axioms T16_gemini_explicit_cache_storage_breakeven

end DriftWatchCacheTtlToolSurchargeSoundness
