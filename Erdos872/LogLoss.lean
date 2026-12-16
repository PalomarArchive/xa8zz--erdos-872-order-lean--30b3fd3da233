module

public import Mathlib

@[expose] public section

/-! Average log loss from discarding small primes and extra powers. -/

namespace OrderAudit.Elementary

noncomputable section

open Finset Real

private theorem factorialLog_eq (X : ℕ) :
    log (X.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE X, (X.factorial.factorization p : ℝ) * log p := by
  have h : X.factorial.primeFactors = Nat.primesLE X := by
    ext p
    constructor
    · intro hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hprime).mp hdvd, hprime⟩
    · intro hp
      obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, (Nat.Prime.dvd_factorial hprime).mpr hle, Nat.factorial_ne_zero _⟩
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, h]

private theorem factorialMultiplicity_bounds (X : ℕ) {p : ℕ} (hp : p.Prime) :
    X / p ≤ X.factorial.factorization p ∧
      X.factorial.factorization p ≤ X / p + (X / p) / (p - 1) := by
  let b := Nat.log p X + 1
  have hb : Nat.log p X < b + 1 := by dsimp [b]; omega
  have hb' : 1 < b + 1 := by dsimp [b]; omega
  rw [Nat.factorization_factorial hp hb, Finset.sum_eq_sum_Ico_succ_bot hb', pow_one]
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  rw [← Finset.sum_Ico_add' (fun i : ℕ => X / p ^ i) 1 b 1]
  simp_rw [pow_succ', ← Nat.div_div_eq_div_mul]
  exact Nat.geom_sum_Ico_le hp.two_le _ _

private theorem sumMultiples (X p : ℕ) (a : ℝ) :
    (∑ n ∈ Finset.Icc 1 X, if p ∣ n then a else 0) = ((X / p : ℕ) : ℝ) * a := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le X)), ih,
      Nat.succ_div, Nat.cast_add, add_mul]
    by_cases hd : p ∣ X + 1 <;> simp [hd]

private theorem largePrimeLog_eq (X K : ℕ) :
    (∑ n ∈ Finset.Icc 1 X,
      ∑ p ∈ ((Finset.Ioc K X).filter Nat.Prime).filter (· ∣ n), log p) =
      ∑ p ∈ (Finset.Ioc K X).filter Nat.Prime, ((X / p : ℕ) : ℝ) * log p := by
  calc
    _ = ∑ n ∈ Finset.Icc 1 X,
        ∑ p ∈ (Finset.Ioc K X).filter Nat.Prime, if p ∣ n then log p else 0 := by
      exact Finset.sum_congr rfl fun n _ => Finset.sum_filter ..
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => sumMultiples X p (log p)

private theorem primeFirst_split (X K : ℕ) (hKX : K ≤ X) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE X, f p =
      (∑ p ∈ Nat.primesLE K, f p) + ∑ p ∈ (Ioc K X).filter Nat.Prime, f p := by
  have hlo : (Nat.primesLE X).filter (· ≤ K) = Nat.primesLE K := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hKX, h.2⟩, h.1⟩⟩
  have hhi : (Nat.primesLE X).filter (fun p => ¬ p ≤ K) = (Ioc K X).filter Nat.Prime := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, mem_Ioc, not_le]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.2, h.2⟩, h.1.1⟩⟩
  rw [← hlo, ← hhi, Finset.sum_filter_add_sum_filter_not]

theorem primeLogRatio_bound (K : ℕ) (hK : 1 ≤ K) :
    (∑ p ∈ Nat.primesLE K, log p / (p : ℝ)) ≤ 2 * log K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hterm (p : ℕ) (hp : p ∈ Nat.primesLE K) :
      (K : ℝ) * (log p / (p : ℝ)) ≤ 2 * ((K.factorial.factorization p : ℝ) * log p) := by
    obtain ⟨hpK, hp'⟩ := Nat.mem_primesLE.mp hp
    have hq : 1 ≤ K / p := Nat.div_pos hpK hp'.pos
    have hk : K ≤ (2 * K.factorial.factorization p) * p := calc
      K ≤ p * (K / p + 1) := (Nat.lt_mul_div_succ K hp'.pos).le
      _ ≤ p * (2 * K.factorial.factorization p) := by
        apply Nat.mul_le_mul_left
        have hf := (factorialMultiplicity_bounds K hp').1
        omega
      _ = _ := Nat.mul_comm _ _
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
    have hk' : (K : ℝ) / p ≤ 2 * (K.factorial.factorization p : ℝ) := by
      apply (div_le_iff₀ hpR).mpr
      exact_mod_cast hk
    calc
      _ = ((K : ℝ) / p) * log p := by ring
      _ ≤ (2 * (K.factorial.factorization p : ℝ)) * log p :=
        mul_le_mul_of_nonneg_right hk' hn
      _ = _ := by ring
  have hfac : log (K.factorial : ℝ) ≤ (K : ℝ) * log K := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow K)
  apply (mul_le_mul_iff_of_pos_left hK').mp
  calc
    (K : ℝ) * (∑ p ∈ Nat.primesLE K, log p / (p : ℝ))
        ≤ ∑ p ∈ Nat.primesLE K, 2 * ((K.factorial.factorization p : ℝ) * log p) := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum hterm
    _ = 2 * log (K.factorial : ℝ) := by rw [factorialLog_eq, Finset.mul_sum]
    _ ≤ (K : ℝ) * (2 * log K) := by linarith

private theorem smallPrimeLog_bound (X K : ℕ) (hK : 1 ≤ K) :
    (∑ p ∈ Nat.primesLE K, ((X / p : ℕ) : ℝ) * log p) ≤ X * (2 * log K) := by
  calc
    _ ≤ ∑ p ∈ Nat.primesLE K, (X : ℝ) * (log p / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Nat.mem_primesLE.mp hp).2
      have hn : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_le)
      calc
        ((X / p : ℕ) : ℝ) * log p ≤ ((X : ℝ) / p) * log p :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le hn
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (primeLogRatio_bound K hK) (by positivity)

private theorem primePowerWeight_bound {p : ℕ} (hp : p.Prime) :
    log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hden : (p : ℝ) ^ 2 ≤ 2 * ((p : ℝ) * ((p : ℝ) - 1)) := by
    nlinarith [mul_nonneg hp0.le (sub_nonneg.mpr hp2)]
  calc
    _ ≤ ((p : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((p : ℝ) * ((p : ℝ) - 1)) :=
      div_le_div_of_nonneg_right (Real.log_le_rpow_div hp0.le (by norm_num)) (by positivity)
    _ = 4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (2 * ((p : ℝ) * ((p : ℝ) - 1)))) := by
      field_simp [hp0.ne', hp1.ne']
      ring
    _ ≤ 4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2) := by gcongr
    _ = _ := by
      rw [← Real.rpow_two, ← Real.rpow_sub hp0]
      norm_num

private theorem factorialPrimeWeight_bound (X : ℕ) {p : ℕ} (hp : p.Prime) :
    (X.factorial.factorization p : ℝ) * log p ≤
      ((X / p : ℕ) : ℝ) * log p + X * (4 * (p : ℝ) ^ (-(3 / 2) : ℝ)) := by
  have hl : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hfac : (X.factorial.factorization p : ℝ) ≤
      ((X / p : ℕ) : ℝ) + (((X / p) / (p - 1) : ℕ) : ℝ) := by
    exact_mod_cast (factorialMultiplicity_bounds X hp).2
  have htail : (((X / p) / (p - 1) : ℕ) : ℝ) ≤
      (X : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := calc
    _ ≤ ((X / p : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    _ ≤ ((X : ℝ) / p) / ((p - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right Nat.cast_div_le (by positivity)
    _ = _ := by rw [Nat.cast_sub hp.one_le, Nat.cast_one, div_div]
  calc
    _ ≤ (((X / p : ℕ) : ℝ) + (X : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * log p :=
      mul_le_mul_of_nonneg_right (hfac.trans (add_le_add le_rfl htail)) hl
    _ = ((X / p : ℕ) : ℝ) * log p + X * (log p / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (primePowerWeight_bound hp)
      (Nat.cast_nonneg X))

theorem log_loss (X K : ℕ) (hK : 1 ≤ K) (hKX : K ≤ X) :
    (∑ n ∈ Finset.Icc 1 X,
      (Real.log X - ∑ p ∈ ((Finset.Ioc K X).filter Nat.Prime).filter (· ∣ n), Real.log p)) ≤
      (3 + 4 * (∑' p : ℕ, (p : ℝ) ^ (-(3 / 2) : ℝ))) * X * (1 + Real.log K) := by
  let w : ℕ → ℝ := fun p => (p : ℝ) ^ (-(3 / 2) : ℝ)
  let D : ℝ := ∑' p, w p
  have hw (p : ℕ) : 0 ≤ w p := by dsimp [w]; positivity
  have hsum : Summable w := Real.summable_nat_rpow.mpr (by norm_num)
  have hD : 0 ≤ D := tsum_nonneg hw
  have hX : 1 ≤ X := hK.trans hKX
  have hlogK : 0 ≤ log (K : ℝ) := log_nonneg (by exact_mod_cast hK)
  have hlogX : 0 ≤ log (X : ℝ) := log_nonneg (by exact_mod_cast hX)
  have hπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
  have hlower : (X : ℝ) * log X - X ≤ log (X.factorial : ℝ) := by
    have hs := Stirling.le_log_factorial_stirling (n := X) (by omega)
    linarith
  let f : ℕ → ℝ := fun p => ((X / p : ℕ) : ℝ) * log p
  have hupper : log (X.factorial : ℝ) ≤
      (∑ p ∈ Nat.primesLE X, f p) + X * (4 * D) := calc
    _ = ∑ p ∈ Nat.primesLE X, (X.factorial.factorization p : ℝ) * log p :=
      factorialLog_eq X
    _ ≤ ∑ p ∈ Nat.primesLE X, (f p + X * (4 * w p)) := by
      exact sum_le_sum fun p hp => factorialPrimeWeight_bound X (Nat.mem_primesLE.mp hp).2
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (Nat.primesLE X) (fun p _ => hw p))
          (by norm_num : (0 : ℝ) ≤ 4))
        (Nat.cast_nonneg X))
  have hsplit := primeFirst_split X K hKX f
  have hsmall : (∑ p ∈ Nat.primesLE K, f p) ≤ X * (2 * log K) :=
    smallPrimeLog_bound X K hK
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    largePrimeLog_eq]
  change (X : ℝ) * log X - (∑ p ∈ (Ioc K X).filter Nat.Prime, f p) ≤
    (3 + 4 * D) * X * (1 + log K)
  calc
    _ ≤ (X : ℝ) * (1 + 2 * log K + 4 * D) := by linarith
    _ ≤ (X : ℝ) * ((3 + 4 * D) * (1 + log K)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_nonneg hD hlogK]
    _ = _ := by ring

end

end OrderAudit.Elementary
