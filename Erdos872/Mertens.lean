module

public import Erdos872.LogLoss

@[expose] public section

/-! A reciprocal-prime bound uniform over all bands `(A,X]`. -/

namespace OrderAudit.Elementary

noncomputable section

open Finset Real

private def mertensPrimes (X : ℕ) : Finset ℕ := (X + 1).primesBelow

private lemma mem_mertensPrimes {p X : ℕ} :
    p ∈ mertensPrimes X ↔ p.Prime ∧ p ≤ X := by
  simp [mertensPrimes, Nat.primesBelow, and_comm]

lemma mertensPSeries {s : ℝ} (hs : s < -1) :
    (∑' n : ℕ, (n : ℝ) ^ s) ≤ 1 + 1 / (-s - 1) := by
  have hsum := Real.summable_nat_rpow.mpr hs
  have hsum' := (summable_nat_add_iff 1).mpr hsum
  rw [hsum.tsum_eq_zero_add, hsum'.tsum_eq_zero_add]
  have hint :=
    AntitoneOn.tsum_comp_add_le_integral 1
      (fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (by simpa using hx))
        hxy (by linarith))
      (integrableOn_Ioi_rpow_of_lt hs (by simp))
      (fun x hx => Real.rpow_nonneg (zero_le_one.trans (by simpa using (Set.mem_Ioi.mp hx).le)) _)
  rw [Nat.cast_one, integral_Ioi_rpow_of_lt hs zero_lt_one] at hint
  simp only [Nat.cast_zero, Real.zero_rpow (by linarith : s ≠ 0), zero_add,
    Nat.cast_one, zero_add, Real.one_rpow] at *
  rw [show -s - 1 = -(s + 1) by ring, div_neg, ← neg_div]
  exact add_le_add (le_refl 1) hint

private def mertensProduct (X : ℕ) (s : ℝ) : ℝ :=
  ∏ p ∈ mertensPrimes X, (1 - (p : ℝ) ^ s)⁻¹

private lemma mertensProduct_eq (X : ℕ) {s : ℝ} (hs : s < -1) :
    mertensProduct X s = ∑' m : (X + 1).smoothNumbers, (m.val : ℝ) ^ s := by
  have hsum : Summable (fun n : ℕ => ‖(n : ℝ) ^ s‖) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      using Real.summable_nat_rpow.mpr hs
  rw [← EulerProduct.prod_primesBelow_tsum_eq_tsum_smoothNumbers
    (f := fun n : ℕ => (n : ℝ) ^ s) (by simp)
    (fun {_ _} _ => by push_cast; apply Real.mul_rpow <;> positivity) hsum]
  apply prod_congr rfl
  intro p hp
  have he (n : ℕ) : ((p ^ n : ℕ) : ℝ) ^ s = ((p : ℝ) ^ s) ^ n := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm,
      Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  simp_rw [he]
  exact (tsum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg p) s)
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (mem_mertensPrimes.mp hp).1.one_lt)
      (by linarith))).symm

private lemma mertensProduct_le (X : ℕ) {s : ℝ} (hs : s < -1) :
    mertensProduct X s ≤ 1 + 1 / (-s - 1) := by
  rw [mertensProduct_eq X hs]
  have hsum := Real.summable_nat_rpow.mpr hs
  exact (Summable.tsum_subtype_le _ _ (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) hsum).trans
    (mertensPSeries hs)

private lemma mertensProduct_ge (X : ℕ) {s : ℝ} (hs : s < -1) :
    (∑ n ∈ Icc 1 X, (n : ℝ) ^ s) ≤ mertensProduct X s := by
  rw [mertensProduct_eq X hs]
  let f : (Icc 1 X : Finset ℕ) → (X + 1).smoothNumbers := fun n =>
    ⟨n.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun m : (X + 1).smoothNumbers => m.val) h)
  rw [← Finset.sum_attach]
  calc
    _ = ∑ n ∈ (Icc 1 X).attach.map ⟨f, hf⟩, (n.val : ℝ) ^ s := by rw [sum_map]; rfl
    _ ≤ _ := (Real.summable_nat_rpow.mpr hs |>.comp_injective Subtype.val_injective).sum_le_tsum _
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n.val) s)

private lemma rpow_neg_one_sub {x d : ℝ} (hx : 0 < x) :
    x ^ (-1 - d) = x⁻¹ * exp (-(d * log x)) := by
  rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one, Real.rpow_def_of_pos hx]
  ring_nf

private lemma mertensHarmonic_ge {X : ℕ} (hX : 1 ≤ X) :
    (1 + log X) / 2 ≤ ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ := by
  have h₁ : 1 ≤ ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ := by
    simpa using single_le_sum (s := Icc 1 X) (f := fun n : ℕ => (n : ℝ)⁻¹)
      (fun n _ => by positivity) (left_mem_Icc.mpr hX)
  have h₂ := log_le_harmonic_floor (X : ℝ) (Nat.cast_nonneg X)
  simp only [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] at h₂
  linarith

private lemma mertensSqSum_le (P : Finset ℕ) :
    (∑ p ∈ P, ((p : ℝ)⁻¹) ^ 2) ≤ 2 := by
  have he (n : ℕ) : ((n : ℝ)⁻¹) ^ 2 = (n : ℝ) ^ (-2 : ℝ) := by
    rw [inv_pow, Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two]
  simp_rw [he]
  refine ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).sum_le_tsum P
    (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans ?_
  have h := mertensPSeries (by norm_num : (-2 : ℝ) < -1)
  norm_num at h
  simpa using h

private lemma mertensPartial {X : ℕ} (hX : 1 ≤ X) :
    log (1 + log X) - 6 ≤ (∑ p ∈ mertensPrimes X, (1 : ℝ) / p) ∧
    (∑ p ∈ mertensPrimes X, (1 : ℝ) / p) ≤ log (1 + log X) + 3 := by
  let A : ℝ := 1 + log X
  let d : ℝ := A⁻¹
  let s : ℝ := -1 - d
  let P := mertensPrimes X
  let Z := mertensProduct X s
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hxlog := Real.log_nonneg hx
  have hA : 0 < A := by dsimp [A]; linarith
  have hd : 0 < d := inv_pos.mpr hA
  have hs : s < -1 := by dsimp [s]; linarith
  have hda : d * A = 1 := inv_mul_cancel₀ hA.ne'
  have hdl : d * log X ≤ 1 := by
    calc
      _ ≤ d * A := mul_le_mul_of_nonneg_left (by dsimp [A]; linarith) hd.le
      _ = _ := hda
  have hpow (n : ℕ) (hn : 1 ≤ n) (hnX : n ≤ X) :
      (0 : ℝ) ≤ d * log n ∧ d * log n ≤ 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnX' : (n : ℝ) ≤ X := by exact_mod_cast hnX
    exact ⟨mul_nonneg hd.le (Real.log_nonneg hn'),
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hnX') hd.le).trans hdl⟩
  have hZlo : exp (-1) * (A / 2) ≤ Z := by
    calc
      _ ≤ exp (-1) * ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (mertensHarmonic_ge hX) (Real.exp_nonneg _)
      _ ≤ ∑ n ∈ Icc 1 X, (n : ℝ) ^ s := by
        rw [mul_sum]
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
        rw [rpow_neg_one_sub (Nat.cast_pos.mpr hn₁), mul_comm (exp (-1))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (neg_le_neg (hpow n hn₁ hn₂).2)) (by positivity)
      _ ≤ _ := mertensProduct_ge X hs
  have hZhi : Z ≤ 2 * A := by
    have h := mertensProduct_le X hs
    have he : -s - 1 = d := by dsimp [s]; ring
    rw [he, one_div, inv_inv] at h
    have hA1 : 1 ≤ A := by dsimp [A]; linarith
    linarith
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) hZlo
  have hp (p : ℕ) (hp : p ∈ P) :
      0 ≤ (p : ℝ) ^ s ∧ (p : ℝ) ^ s ≤ (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 1 / 2 := by
    obtain ⟨hprime, hpX⟩ := mem_mertensPrimes.mp hp
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    refine ⟨by positivity, ?_, by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) hp₂⟩
    rw [rpow_neg_one_sub (by positivity)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (hpow p hprime.one_lt.le hpX).1)) (show 0 ≤ (p : ℝ)⁻¹ by positivity)
  have hlogZ : log Z = ∑ p ∈ P, -log (1 - (p : ℝ) ^ s) := by
    unfold Z mertensProduct
    rw [Real.log_prod (fun p hp' => by
      have h := (hp p hp').2.1.trans (hp p hp').2.2
      exact inv_ne_zero (by linarith))]
    simp only [Real.log_inv, P]
  have hloglo : log A - 2 ≤ log Z := by
    have h := Real.log_le_log (by positivity) hZlo
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp,
      Real.log_div hA.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hloghi : log Z ≤ log A + 1 := by
    have h := Real.log_le_log hZ hZhi
    rw [Real.log_mul (by norm_num) hA.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hc : log Z ≤ (∑ p ∈ P, (p : ℝ)⁻¹) + 4 := by
    rw [hlogZ]
    calc
      _ ≤ ∑ p ∈ P, ((p : ℝ)⁻¹ + 2 * ((p : ℝ)⁻¹) ^ 2) := by
        refine sum_le_sum fun p hp' => ?_
        let z := (p : ℝ) ^ s
        let u := (p : ℝ)⁻¹
        obtain ⟨hz, hzu, hu⟩ := hp p hp'
        have ht : 0 < 1 - z := by dsimp [z]; linarith
        have he : (1 - z)⁻¹ ≤ 1 + z + 2 * z ^ 2 := by
          rw [← one_div, div_le_iff₀ ht]
          nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 - 2 * z by dsimp [z]; linarith)]
        change -log (1 - z) ≤ u + 2 * u ^ 2
        exact (show -log (1 - z) ≤ z + 2 * z ^ 2 by
          linarith [Real.one_sub_inv_le_log_of_pos ht]).trans (by
          have hzu' : z ≤ u := hzu
          have hz' : 0 ≤ z := hz
          gcongr)
      _ ≤ _ := by rw [sum_add_distrib, ← mul_sum]; linarith [mertensSqSum_le P]
  have he : (∑ p ∈ P, (p : ℝ)⁻¹) ≤ log Z + 2 := by
    rw [hlogZ]
    calc
      _ ≤ ∑ p ∈ P, (-log (1 - (p : ℝ) ^ s) + d * (log p / p)) := by
        refine sum_le_sum fun p hp' => ?_
        obtain ⟨hprime, _⟩ := mem_mertensPrimes.mp hp'
        have hzp : (p : ℝ) ^ s ≤ -log (1 - (p : ℝ) ^ s) := by
          have ht : 0 < 1 - (p : ℝ) ^ s := by linarith [(hp p hp').2.1, (hp p hp').2.2]
          linarith [Real.log_le_sub_one_of_pos ht]
        have hsup : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ s + d * (log p / p) := by
          rw [rpow_neg_one_sub (by exact_mod_cast hprime.pos), div_eq_mul_inv]
          nlinarith [mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (d * log p))
            (show 0 ≤ (p : ℝ)⁻¹ by positivity)]
        linarith
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        have h := mul_le_mul_of_nonneg_left (primeLogRatio_bound X hX) hd.le
        change d * (∑ p ∈ P, log p / p) ≤ _ at h
        nlinarith
  simp only [one_div]
  exact ⟨by linarith, by linarith⟩

theorem band_reciprocal : ∀ X K : ℕ, 1 ≤ K → K ≤ X →
    (∑ p ∈ (Finset.Ioc K X).filter Nat.Prime, (1 : ℝ) / p) ≤
      Real.log ((1 + Real.log X) / (1 + Real.log K)) + 9 := by
  intro X K hK hKX
  have hX := hK.trans hKX
  have hs : mertensPrimes K ⊆ mertensPrimes X := fun p hp =>
    mem_mertensPrimes.mpr ⟨(mem_mertensPrimes.mp hp).1, (mem_mertensPrimes.mp hp).2.trans hKX⟩
  have hd : (Ioc K X).filter Nat.Prime = mertensPrimes X \ mertensPrimes K := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_sdiff, mem_mertensPrimes]
    by_cases hp : p.Prime <;> simp [hp, and_comm]
  have hsum := sum_sdiff hs (f := fun p : ℕ => (1 : ℝ) / p)
  rw [hd, Real.log_div (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ X by exact_mod_cast hX)
    positivity) (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ K by exact_mod_cast hK)
    positivity)]
  linarith [(mertensPartial hX).2, (mertensPartial hK).1]

end

end OrderAudit.Elementary
