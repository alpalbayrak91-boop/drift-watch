/-!
# KomutanDalga18GrantQuotaOrthogonalitySoundness.lean
Paket: KOMUTAN-DALGA-20261214-18-faruki985310 | Konu: KONU-5-FIRSAT-KOTA-RADARI
Kunye: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

## Neyi Kanitlar (What This File Proves):
1. `tranche_exact_conservation` & `last_tranche_ge_base`: Her `total k : Nat` (`k >= 1`) icin
   `k - 1` adet taban dilim (`total / k`) ile son kalan dilim (`total - (k - 1) * (total / k)`)
   toplami sifir yuvarlama kaybiyla tam olarak `total` micro-USD degerine esittir ve son dilim
   en az `total / k` buyuklugundedir (CE-1 1-cent / 1-micro-USD catlak onlemi).
2. `dual_window_quota_safe`: Her `used5 cap5 used7 cap7 reserve req : Nat` icin ikili pencere
   kilidi (`req + used5 <= cap5` ve `req + used7 + reserve <= cap7`), hem 5-saatlik kayan pencerede
   hem 7-gunluk haftalik pencerede sifir asim saglar ve acil EDF rezervini (`reserve`) korur.
3. `single_window_starvation_witness`: Tek-pencereli (`5h`) kabul kuralinin `7d` haftalik kotayi
   ve EDF rezervini ihlal ettigini gosteren yapisal karsi-ornek tanigi.
4. `edf_cross_mul_monotone`: Her `ev d1 d2 : Nat` icin `d1 <= d2` iken `ev * d1 <= ev * d2`
   evrensel capraz-carpim monotonlugu (son tarihe kalan saat azaldikca EDF yogunlugu artar).
5. `scope_disjoint_no_double_dip`: Iki hibe is paketinin cikti kumeleri ayriksa
   (`forall x, memA x -> memB x -> False`), hicbir ciktinin ayni anda iki hibeye fatura
   edilmedigi evrensel kapsam-ortogonalligi degismezi (decide/sorry/axiom kullanilmamistir).

## Neyi Kanitlamaz (What This File Does Not Prove):
Dis hibe kurumlarinin hukuki sozlesme metinlerini, canli HTTP portal durumlarini veya surekli
zamanli stokastik varis dagilimlarini bicimsellestirmez; ayrilmis tam-sayi micro-USD ve kota
sayaclari uzerindeki cebirsel degismezleri kanitlar.
-/

namespace KomutanDalga18Konu5

def baseTranche (total k : Nat) : Nat := total / k

def finalTranche (total k : Nat) : Nat := total - (k - 1) * (total / k)

theorem k_pred_mul_div_decomp (total k : Nat) (hk : 1 <= k) :
    k * (total / k) = (k - 1) * (total / k) + (total / k) := by
  have h1 : (k - 1) + 1 = k := by omega
  have h2 : ((k - 1) + 1) * (total / k) = (k - 1) * (total / k) + 1 * (total / k) :=
    Nat.add_mul (k - 1) 1 (total / k)
  rw [h1, Nat.one_mul] at h2
  exact h2

theorem k_pred_mul_div_add_base_le (total k : Nat) (hk : 1 <= k) :
    (k - 1) * (total / k) + (total / k) <= total := by
  have hdecomp : k * (total / k) = (k - 1) * (total / k) + (total / k) :=
    k_pred_mul_div_decomp total k hk
  have hle : k * (total / k) <= total := Nat.mul_div_le total k
  rw [hdecomp] at hle
  exact hle

theorem tranche_exact_conservation (total k : Nat) (hk : 1 <= k) :
    (k - 1) * baseTranche total k + finalTranche total k = total := by
  unfold baseTranche finalTranche
  have hle := k_pred_mul_div_add_base_le total k hk
  generalize (k - 1) * (total / k) = p at hle ⊢
  generalize total / k = q at hle
  omega

theorem last_tranche_ge_base (total k : Nat) (hk : 1 <= k) :
    baseTranche total k <= finalTranche total k := by
  unfold baseTranche finalTranche
  have hle := k_pred_mul_div_add_base_le total k hk
  generalize (k - 1) * (total / k) = p at hle ⊢
  generalize total / k = q at hle ⊢
  omega

def dualWindowAdmit (used5 cap5 used7 cap7 reserve req : Nat) : Prop :=
  req + used5 <= cap5 /\ req + used7 + reserve <= cap7

theorem dual_window_quota_safe
    (used5 cap5 used7 cap7 reserve req : Nat)
    (hAdmit : dualWindowAdmit used5 cap5 used7 cap7 reserve req) :
    used5 + req <= cap5 /\ used7 + req <= cap7 /\ reserve <= cap7 - (used7 + req) := by
  unfold dualWindowAdmit at hAdmit
  omega

theorem single_window_starvation_witness :
    ∃ (used5 cap5 used7 cap7 reserve req : Nat),
      req + used5 <= cap5 /\ cap7 < used7 + req /\ cap7 - (used7 + req) < reserve := by
  refine ⟨0, 100, 990, 1000, 10, 20, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega

theorem edf_cross_mul_monotone (ev d1 d2 : Nat) (hd : d1 <= d2) :
    ev * d1 <= ev * d2 := by
  exact Nat.mul_le_mul_left ev hd

theorem scope_disjoint_no_double_dip {α : Type} (memA memB : α -> Prop)
    (hOrth : ∀ x, memA x -> memB x -> False) :
    ∀ x, ¬ (memA x /\ memB x) := by
  intro x hBoth
  exact hOrth x hBoth.1 hBoth.2

theorem portfolio_budget_sum_exact (b1 b2 b3 : Nat) :
    (b1 + b2 + b3) - b1 - b2 = b3 := by
  omega

end KomutanDalga18Konu5
