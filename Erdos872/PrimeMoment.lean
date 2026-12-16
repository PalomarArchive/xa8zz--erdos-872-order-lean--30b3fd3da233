module

public import Mathlib

@[expose] public section

/-! The exact divisibility moment of the count of distinct primes in a finite band. -/

noncomputable section
namespace OrderAudit.Elementary
open Finset Real

def scale (n : ℕ) : ℝ := 1 + log n

lemma scale_one (n : ℕ) : 1 ≤ scale n := by
  cases n with
  | zero => simp [scale]
  | succ n =>
    exact le_add_of_nonneg_right (log_nonneg (by exact_mod_cast Nat.succ_pos n))

lemma scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_one n)

lemma scale_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : scale m ≤ scale n :=
  add_le_add_right (log_le_log (by positivity) (by exact_mod_cast h)) _

def band (X A : ℕ) := (Ioc A X).filter Nat.Prime

def factors (P : Finset ℕ) (n : ℕ) := P.filter (· ∣ n)

def rank (P : Finset ℕ) (n : ℕ) : ℝ := (13/10 : ℝ) ^ (factors P n).card

lemma rank_nonneg (P : Finset ℕ) (n : ℕ) : 0 ≤ rank P n := by
  unfold rank
  positivity

private lemma rank_multiples {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (hout : p ∉ P)
    (hP : ∀ q ∈ P, q.Prime) (X : ℕ) :
    ∑ n ∈ Icc 1 X with p ∣ n, rank P n = ∑ n ∈ Icc 1 (X/p), rank P n := by
  refine sum_bij' (fun n _ => n / p) (fun m _ => p * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnX⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn1 hd) hp.pos, Nat.div_le_div_right hnX⟩
  · intro m hm
    obtain ⟨hm1, hmX⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hm1,
      by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hmX⟩, dvd_mul_right p m⟩
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro m _
    simp [Nat.mul_div_cancel_left _ hp.pos]
  · intro n hn
    have hd := Nat.mul_div_cancel' (mem_filter.mp hn).2
    have he : factors P n = factors P (n/p) := by
      apply filter_congr
      intro q hq
      have hc := (Nat.coprime_primes (hP q hq) hp).2 (ne_of_mem_of_not_mem hq hout)
      simpa only [hd] using (hc.dvd_mul_left (n := n / p))
    rw [rank, rank, he]

lemma rank_moment (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (X : ℕ) :
    ∑ n ∈ Icc 1 X, rank P n ≤ X * exp ((3/10 : ℝ) * ∑ p ∈ P, (1:ℝ)/p) := by
  induction P using Finset.induction_on generalizing X with
  | empty => simp [rank, factors]
  | @insert p P hp ih =>
    have hp' := hP p (mem_insert_self _ _)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    let B := exp ((3/10 : ℝ) * ∑ q ∈ P, (1:ℝ)/q)
    have hB : 0 ≤ B := (exp_pos _).le
    have he (n : ℕ) : rank (insert p P) n = rank P n +
        (3/10 : ℝ) * (if p ∣ n then rank P n else 0) := by
      by_cases hd : p ∣ n
      · simp only [rank, factors, filter_insert, hd, ↓reduceIte,
          card_insert_of_notMem (show p ∉ P.filter (· ∣ n) by simp [hp]), pow_succ]
        ring
      · simp [rank, factors, filter_insert, hd]
    simp_rw [he]
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, rank_multiples hp' P hp hP',
      sum_insert hp, mul_add, exp_add]
    calc
      _ ≤ (X : ℝ) * B + 3/10 * ((X : ℝ) / p * B) :=
        add_le_add (ih hP' X) (mul_le_mul_of_nonneg_left
          ((ih hP' (X / p)).trans (mul_le_mul_of_nonneg_right Nat.cast_div_le hB)) (by norm_num))
      _ = (X : ℝ) * ((3/10 * (1/p : ℝ) + 1) * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (add_one_le_exp _) hB) (by positivity)

def delta : ℝ := 3/125

lemma delta_pos : 0 < delta := by norm_num [delta]

lemma rank_or_loss {R u : ℝ} (hR : 1 ≤ R) (hu : 0 ≤ u) (k : ℕ)
    (h : R ≤ u * 2 ^ k) :
    R ^ delta ≤ u + (13 / 10 : ℝ) ^ k / R ^ (3 / 10 : ℝ) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  by_cases hl : R ^ delta ≤ u
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le hu
  apply (le_div_iff₀ (by positivity : 0 < R ^ (3/10 : ℝ))).mpr
  apply le_of_not_gt
  intro hlt
  have hp : 2 ^ k ≤ ((13 / 10 : ℝ) ^ k) ^ 3 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hq := hp.trans (pow_le_pow_left₀ (by positivity) hlt.le 3)
  have hs : u * 2 ^ k < R ^ delta * (R ^ delta * R ^ (3 / 10 : ℝ)) ^ 3 :=
    mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (not_le.mp hl) hq (by positivity) (by positivity)
  rw [← rpow_add hR0, ← rpow_mul_natCast hR0.le, ← rpow_add hR0] at hs
  have hr := rpow_le_rpow_of_exponent_le hR
    (show delta + (delta + 3/10) * (↑(3:ℕ) : ℝ) ≤ 1 by norm_num [delta])
  rw [rpow_one] at hr
  exact (h.trans_lt hs).not_ge hr

end OrderAudit.Elementary
end

/-! From a uniform tail to a `6/5` moment by dyadic summation and Bernoulli's inequality. -/

noncomputable section

namespace OrderAudit.Elementary

open Finset Real

private lemma dyadic_layer (y : ℝ) (K : ℕ) :
    min y ((2 : ℝ) ^ K) ≤
      1 + ∑ j ∈ range K, if (2 : ℝ) ^ j ≤ y then (2 : ℝ) ^ j else 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← add_assoc]
    by_cases h : (2 : ℝ) ^ K ≤ y
    · rw [ite_eq_left h]
      rw [min_eq_right h] at ih
      have ht := min_le_right y ((2 : ℝ) ^ (K + 1))
      rw [pow_succ]
      rw [pow_succ] at ht
      linarith
    · rw [ite_eq_right h, add_zero]
      rw [min_eq_left (le_of_not_ge h)] at ih
      exact (min_le_left _ _).trans ih

private lemma half_moment {δ C : ℝ} (hd : 0 < δ) (hC : 0 ≤ C)
    (s : Finset ℕ) (w x : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 1 ≤ x i)
    (hmass : (∑ i ∈ s, w i) ≤ M)
    (htail : ∀ t : ℝ, 1 ≤ t →
      (∑ i ∈ s with t ≤ x i, w i) * t ^ δ ≤ C * M) :
    (∑ i ∈ s, w i * x i ^ (δ / 2)) ≤ (1 + 2 * C) * M := by
  let b := δ / 2
  let y := fun i => x i ^ b
  have hb : 0 < b := by dsimp [b]; positivity
  have hy (i : ℕ) (hi : i ∈ s) : 0 ≤ y i :=
    rpow_nonneg (zero_le_one.trans (hx i hi)) _
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (∑ i ∈ s, y i) (by norm_num : (1 : ℝ) < 2)
  have hbound (i : ℕ) (hi : i ∈ s) : y i ≤ (2 : ℝ) ^ K :=
    (single_le_sum (f := y) (fun j hj => hy j hj) hi).trans hK.le
  have hdy (j : ℕ) :
      (∑ i ∈ s, w i * (if (2 : ℝ) ^ j ≤ y i then (2 : ℝ) ^ j else 0)) ≤
        C * M * (1 / (2 : ℝ)) ^ j := by
    let t := ((2 : ℝ) ^ j) ^ b⁻¹
    have ht : 1 ≤ t := one_le_rpow (one_le_pow₀ (by norm_num)) (inv_nonneg.mpr hb.le)
    have ht0 := zero_le_one.trans ht
    have htb : t ^ b = (2 : ℝ) ^ j := by
      dsimp [t]
      rw [← rpow_mul (by positivity), inv_mul_cancel₀ hb.ne', rpow_one]
    have htd : t ^ δ = ((2 : ℝ) ^ j) ^ 2 := by
      rw [← htb, ← rpow_mul_natCast ht0]
      congr 1
      dsimp [b]
      ring
    have hf : s.filter (fun i => (2 : ℝ) ^ j ≤ y i) =
        s.filter (fun i => t ≤ x i) := by
      ext i
      simp only [mem_filter]
      apply and_congr_right
      intro hi
      rw [← htb]
      exact rpow_le_rpow_iff ht0 (zero_le_one.trans (hx i hi)) hb
    calc
      _ = (∑ i ∈ s with (2 : ℝ) ^ j ≤ y i, w i) * (2 : ℝ) ^ j := by
        rw [sum_filter, sum_mul]
        apply sum_congr rfl
        intro i hi
        split_ifs <;> simp
      _ = (∑ i ∈ s with t ≤ x i, w i) * (2 : ℝ) ^ j := by rw [hf]
      _ ≤ _ := by
        rw [div_pow, one_pow, one_div, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_assoc, ← pow_two,
          ← htd]
        exact htail t ht
  calc
    (∑ i ∈ s, w i * x i ^ (δ / 2)) ≤
        ∑ i ∈ s, w i * (1 + ∑ j ∈ range K, if (2 : ℝ) ^ j ≤ y i then (2 : ℝ) ^ j else 0) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      simpa only [min_eq_left (hbound i hi)] using dyadic_layer (y i) K
    _ = (∑ i ∈ s, w i) +
        ∑ j ∈ range K, ∑ i ∈ s, w i * (if (2 : ℝ) ^ j ≤ y i then (2 : ℝ) ^ j else 0) := by
      simp only [mul_add, mul_one, mul_sum, sum_add_distrib]
      rw [sum_comm]
    _ ≤ M + ∑ j ∈ range K, C * M * (1 / (2 : ℝ)) ^ j :=
      add_le_add hmass (sum_le_sum fun j _ => hdy j)
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (mul_nonneg hC hM)]

theorem small_moment {c : ℝ} (hc : c ≤ 1 / 2500)
    (s : Finset ℕ) (w x : ℕ → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 1 ≤ x i)
    (hmass : (∑ i ∈ s, w i) ≤ M)
    (htail : ∀ t : ℝ, 1 ≤ t → (∑ i ∈ s with t ≤ x i, w i) * t ^ delta ≤ 94 * M) :
    (∑ i ∈ s, w i * x i ^ c) ≤ (6 / 5 : ℝ) * M := by
  have hbnd := half_moment delta_pos (by norm_num : (0 : ℝ) ≤ 94) s w x M hM hw hx hmass htail
  have hpoint (i : ℕ) (hi : i ∈ s) :
      x i ^ c ≤ 29/25 + x i ^ (delta/2) / 5000 := by
    have hi0 := zero_le_one.trans (hx i hi)
    have hz : (0:ℝ) ≤ x i ^ c := rpow_nonneg hi0 _
    have hbern := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ x i ^ c / (6/5)) 30
    rw [div_pow, ← rpow_mul_natCast hi0] at hbern
    have hp := rpow_le_rpow_of_exponent_le (hx i hi)
      (show c * ((30:ℕ):ℝ) ≤ delta/2 by norm_num [delta]; linarith)
    norm_num at hbern hp
    linarith [rpow_nonneg hi0 (delta/2)]
  calc
    _ ≤ ∑ i ∈ s, w i * (29/25 + x i ^ (delta/2) / 5000) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpoint i hi) (hw i hi)
    _ = (∑ i ∈ s, w i) * (29/25) + (∑ i ∈ s, w i * x i ^ (delta/2)) / 5000 := by
      simp only [mul_add, mul_div_assoc, sum_add_distrib, sum_div, sum_mul]
    _ ≤ _ := by linarith

end OrderAudit.Elementary
end
