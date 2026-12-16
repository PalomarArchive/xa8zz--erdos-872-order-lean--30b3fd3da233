module

public import Erdos872.PrimeMoment
public import Erdos872.Roots

@[expose] public section

/-! A pointwise obstruction to missing every minimal self-rough root. -/

noncomputable section
namespace OrderAudit.Elementary
open Finset Real Roots Erdos872.PartsIDisproof

def missing (N X : ℕ) :=
  (Icc 1 X).filter (fun n => ∀ r ∈ roots N, ¬ r ∣ n)

def loss (N : ℕ) (P : Finset ℕ) (n : ℕ) : ℝ :=
  scale N - ∑ p ∈ factors P n, log p

lemma subprod_dvd {P : Finset ℕ} {n : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) :
    ∏ p ∈ P, p ∣ n :=
  prod_primes_dvd _ (fun p hp => (hP p hp).1.prime) (fun p hp => (hP p hp).2)

lemma log_subprod {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    log ((∏ p ∈ P, p : ℕ) : ℝ) = ∑ p ∈ P, log p := by
  rw [Nat.cast_prod, log_prod (fun p hp => by exact_mod_cast (hP p hp).ne_zero)]

lemma loss_nonneg {N n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ N) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) : 0 ≤ loss N P n := by
  have hS (p) (hp : p ∈ factors P n) : p.Prime ∧ p ∣ n :=
    ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have hd := (Nat.le_of_dvd h1 (subprod_dvd hS)).trans hn
  have hpos : 0 < ∏ p ∈ factors P n, p := prod_pos (fun p hp => (hS p hp).1.pos)
  have he := log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hd : (↑_ : ℝ) ≤ ↑N)
  rw [log_subprod (fun p hp => (hS p hp).1)] at he
  unfold loss scale
  linarith

private lemma least_prime_bound {N X n : ℕ} (hX : X ≤ N) (hn : n ∈ missing N X)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) (hne : P.Nonempty) :
    log (P.min' hne) + ∑ p ∈ P, log p ≤ log N := by
  let p := P.min' hne
  let d := ∏ q ∈ P, q
  have hp := hP p (min'_mem _ _)
  obtain ⟨hnI, hmiss⟩ := mem_filter.mp hn
  obtain ⟨hn1, hnX⟩ := mem_Icc.mp hnI
  have hd : d ∣ n := subprod_dvd hP
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn1
  have hdN := (Nat.le_of_dvd hn1 hd).trans (hnX.trans hX)
  have hd2 : 2 ≤ d := hp.1.two_le.trans (Nat.le_of_dvd hdpos
    (dvd_prod_of_mem id (min'_mem P hne)))
  have hle : p * d ≤ N := by
    by_contra! h
    have ht : d ∈ tags N := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd2, hdN⟩, ?_⟩
      intro q hq
      obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
      obtain ⟨a, ha, hqa⟩ := (hqp.prime.dvd_finsetProd_iff id).mp hqd
      have he : q = a := (Nat.prime_dvd_prime_iff_eq hqp (hP a ha).1).mp hqa
      subst q
      exact ((Nat.div_lt_iff_lt_mul hdpos).mpr h).trans_le (min'_le _ _ ha)
    obtain ⟨r, hr, hrd⟩ := exists_minimalRoot_dvd
      (fun t ht => le_trans (by decide : 1 ≤ 2) (tag_facts ht).1) ht
    exact hmiss r hr (hrd.trans hd)
  have he := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hp.1.pos hdpos))
    (Nat.cast_le.mpr hle : (↑_ : ℝ) ≤ ↑N)
  rw [Nat.cast_mul, log_mul (by exact_mod_cast hp.1.ne_zero) (by positivity),
    log_subprod (fun q hq => (hP q hq).1)] at he
  exact he

theorem doubling {N X n : ℕ} (hX : X ≤ N) (hn : n ∈ missing N X)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) :
    scale N ≤ (scale N - ∑ p ∈ P, log p) * 2 ^ P.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases hne : P.Nonempty
    · let p := P.min' hne
      have hp : p ∈ P := min'_mem _ _
      have h := ih (P.erase p) (erase_ssubset hp)
        (fun q hq => hP q (mem_of_mem_erase hq))
      have hl : log p + ∑ q ∈ P, log q ≤ log N := least_prime_bound hX hn hP hne
      have hs := add_sum_erase P (fun q : ℕ => log q) hp
      refine h.trans ?_
      conv_rhs =>
        rw [← card_erase_add_one hp, pow_succ, ← mul_assoc, mul_right_comm]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold scale
      linarith
    · simp [not_nonempty_iff_eq_empty.mp hne]

end OrderAudit.Elementary
end

/-! An elementary, uniform power saving for the uncovered set on the dilated board. -/

noncomputable section
namespace OrderAudit.Elementary
open Finset Real Roots

def ReciprocalEstimate (C : ℝ) : Prop :=
  ∀ X A : ℕ, 1 ≤ A → A ≤ X →
    (∑ p ∈ band X A, (1:ℝ)/p) ≤ log (scale X / scale A) + C

def LossEstimate (C : ℝ) : Prop :=
  ∀ X A : ℕ, 1 ≤ A → A ≤ X →
    (∑ n ∈ Icc 1 X, (log X - ∑ p ∈ factors (band X A) n, log p)) ≤ C * X * scale A

def CoverEstimate (C : ℝ) : Prop :=
  ∀ N A : ℕ, 1 ≤ A → A ≤ N/A →
    ((missing N (N/A)).card : ℝ) * (scale N / scale A) ^ delta ≤ C * (N/A : ℕ)

lemma scale_compare {N A : ℕ} (hA : 1 ≤ A) (h : A ≤ N/A) :
    scale N ≤ log (N/A : ℕ) + 2 * scale A := by
  let X := N / A
  have hX : 1 ≤ X := hA.trans h
  have hXN : X ≤ N := Nat.div_le_self _ _
  have hN : 1 ≤ N := hX.trans hXN
  have hineq : N ≤ 2 * X * A :=
    (Nat.lt_mul_div_succ N hA).le.trans (by
      rw [mul_comm A]
      exact Nat.mul_le_mul_right A (by dsimp [X]; omega))
  have hl := log_le_log (Nat.cast_pos.mpr hN)
    (Nat.cast_le.mpr hineq : (N : ℝ) ≤ ↑(2 * X * A))
  push_cast at hl
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hl
  have ha' := log_nonneg (show (1:ℝ) ≤ A by exact_mod_cast hA)
  have ht := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  change scale N ≤ log (X : ℝ) + 2 * scale A
  unfold scale
  linarith

theorem cover {C D : ℝ} (hC : ReciprocalEstimate C) (hD : LossEstimate D) :
    CoverEstimate (D + 2 + exp (3/10 * C)) := by
  intro N A hA h
  let X := N/A
  let R := scale N / scale A
  let P := band X A
  have hX : 1 ≤ X := hA.trans h
  have hXN : X ≤ N := Nat.div_le_self _ _
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have ha := scale_pos A
  have hR : 1 ≤ R := (one_le_div ha).mpr (scale_mono hA (h.trans hXN))
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hl (n : ℕ) (hn : n ∈ Icc 1 X) : 0 ≤ loss N P n :=
    loss_nonneg (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hXN) hP
  have hsum :
      (∑ n ∈ Icc 1 X, loss N P n / scale A) ≤ (D + 2) * X := by
    rw [← sum_div, div_le_iff₀ ha]
    have step (n : ℕ) (_ : n ∈ Icc 1 X) :
        loss N P n ≤ (log X - ∑ p ∈ factors P n, log p) + 2 * scale A := by
      unfold loss
      linarith [show scale N ≤ log X + 2 * scale A from scale_compare hA h]
    refine (sum_le_sum step).trans ?_
    rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    simp only [Nat.add_sub_cancel]
    have he : (∑ n ∈ Icc 1 X, (log X - ∑ p ∈ factors P n, log p)) ≤ D * X * scale A :=
      hD X A hA h
    linarith
  have hm :
      (∑ n ∈ Icc 1 X, rank P n / R ^ (3/10 : ℝ)) ≤ exp (3/10 * C) * X := by
    rw [← sum_div, div_le_iff₀ (by positivity : 0 < R ^ (3/10 : ℝ))]
    have he : (∑ p ∈ P, (1:ℝ)/p) ≤ log R + C := by
      refine (hC X A hA h).trans (add_le_add_left ?_ _)
      exact log_le_log (div_pos (scale_pos X) ha)
        (div_le_div_of_nonneg_right (scale_mono hX hXN) ha.le)
    refine (rank_moment P hP X).trans ?_
    rw [rpow_def_of_pos hR0, mul_right_comm, ← exp_add, mul_comm _ (X : ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact exp_le_exp.mpr (by linarith)
  have hstep (n : ℕ) (hn : n ∈ missing N X) :
      R ^ delta ≤ loss N P n / scale A + rank P n / R ^ (3/10 : ℝ) := by
    have hx := (mem_filter.mp hn).1
    apply rank_or_loss hR (div_nonneg (hl n hx) ha.le)
    have he := doubling hXN hn (factors P n) (fun _ hp =>
      ⟨hP _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right he ha.le
  calc
    _ = ∑ _n ∈ missing N X, R ^ delta := by simp [R, X]
    _ ≤ ∑ n ∈ Icc 1 X, (loss N P n / scale A + rank P n / R ^ (3/10 : ℝ)) :=
      (sum_le_sum hstep).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun n hn _ => add_nonneg (div_nonneg (hl n hn) ha.le)
          (div_nonneg (rank_nonneg P n) (by positivity))))
    _ ≤ _ := by
      rw [sum_add_distrib, add_mul]
      exact add_le_add hsum hm

end OrderAudit.Elementary
end

/-! Dilation gives a power-law tail for the root-cone measure, hence a small moment. -/

noncomputable section
namespace OrderAudit.Elementary
open Finset Real Roots

def low (N A : ℕ) := (Icc 1 N).filter (fun n => ∀ r ∈ roots N, r ∣ n → N / r < A)

lemma scale_le {n : ℕ} (hn : 1 ≤ n) : scale n ≤ n := by
  unfold scale
  linarith [log_le_sub_one_of_pos (Nat.cast_pos.mpr hn : 0 < (n:ℝ))]

lemma weak_power {t : ℝ} (ht : 1 ≤ t) : t ^ delta ≤ t := by
  simpa using rpow_le_rpow_of_exponent_le ht (show delta ≤ 1 by norm_num [delta])

lemma low_bound {C : ℝ} (hC : 1 ≤ C) (hh : CoverEstimate C) {N A : ℕ}
    (hA : 1 ≤ A) (hn : A ≤ N) :
    ((low N A).card : ℝ) * (scale N / scale A) ^ delta ≤ (C + 3) * N := by
  have ha := scale_pos A
  have hR : 1 ≤ scale N / scale A := (one_le_div ha).mpr (scale_mono hA hn)
  have hR0 := zero_lt_one.trans_le hR
  let X := N / A
  by_cases h : A ≤ X
  · have hX : 1 ≤ X := hA.trans h
    have hrem : (low N A).card ≤ A + A * (missing N X).card := by
      refine (cutoff N A).trans (Nat.add_le_add_right ?_ _)
      have hr := Nat.mod_lt N hA
      have hx := Nat.mod_add_div N A
      omega
    have hAX : (A : ℝ) * X ≤ N := by
      exact_mod_cast (show A * X ≤ N by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
    have hs : (scale N / scale A) ^ delta ≤ 3 * X := by
      refine (weak_power hR).trans ((div_le_self (scale_pos N).le (scale_one A)).trans ?_)
      have hl : scale N ≤ log X + 2 * scale A := scale_compare hA h
      have hg := (scale_le hA).trans (Nat.cast_le.mpr h : (A:ℝ) ≤ X)
      have hx := scale_le hX
      unfold scale at *
      linarith
    have hl := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hrem : ((low N A).card : ℝ) ≤ ↑(A + A * (missing N X).card))
      (rpow_nonneg hR0.le delta)
    push_cast at hl
    have hu : ((missing N X).card : ℝ) * (scale N / scale A) ^ delta ≤ C * X := hh N A hA h
    linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) A),
      mul_le_mul_of_nonneg_left hAX (show 0 ≤ C by linarith)]
  · have hAA : N < A * A := (Nat.div_lt_iff_lt_mul hA).mp (lt_of_not_ge h)
    have hscale : scale N / scale A ≤ 2 := by
      have hs := scale_mono (hA.trans hn) hAA.le
      unfold scale at hs
      rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hs
      apply (div_le_iff₀ ha).mpr
      unfold scale
      linarith
    have hsize : ((low N A).card : ℝ) ≤ N := by
      exact_mod_cast (show (low N A).card ≤ N from
        (card_le_card (filter_subset _ _)).trans (by simp))
    calc
      _ ≤ (N : ℝ) * 2 := mul_le_mul hsize ((weak_power hR).trans hscale)
        (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [Nat.cast_nonneg (α := ℝ) N]

lemma number_partition (N : ℕ) :
    (Weighted.outside N (roots N) : ℝ) + ∑ r ∈ roots N, ((N/r : ℕ) : ℝ) = N := by
  exact_mod_cast (partition (roots N)
    (fun r hr => (mem_Icc.mp ((geometry N).1 hr)).1) (separated N))

lemma low_partition (N A : ℕ) :
    (Weighted.outside N (roots N) : ℝ) +
      ∑ r ∈ roots N with N / r < A, ((N/r : ℕ) : ℝ) = (low N A).card := by
  let R := (roots N).filter (fun r => ¬ N/r < A)
  have hsub : R ⊆ roots N := filter_subset _ _
  have hlow : (low N A).card = Weighted.outside N R := by
    unfold low Weighted.outside
    congr 1
    ext n
    simp only [R, mem_filter]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · exact fun h r hr hd => hr.2 (h r hr.1 hd)
    · intro h r hr hd
      exact of_not_not fun hq => h r ⟨hr, hq⟩ hd
  have hp := partition (N := N) R (fun r hr => (mem_Icc.mp ((geometry N).1 (hsub hr))).1)
    (fun r hr s hs => separated N _ (hsub hr) _ (hsub hs))
  have hp' := partition (N := N) (roots N)
    (fun r hr => (mem_Icc.mp ((geometry N).1 hr)).1) (separated N)
  have hs := sum_filter_add_sum_filter_not (roots N) (fun r => N/r < A) (fun r => N/r)
  have he : Weighted.outside N (roots N) + ∑ r ∈ roots N with N/r < A, N/r =
      (low N A).card := by
    dsimp [R] at hp hlow
    omega
  exact_mod_cast he

lemma outside_bound {C : ℝ} (hC : 1 ≤ C) (hh : CoverEstimate C) {N : ℕ}
    (hN : 1 ≤ N) :
    (Weighted.outside N (roots N) : ℝ) * (scale N) ^ delta ≤ (C + 3) * N := by
  have hb := low_bound hC hh (show 1 ≤ (1:ℕ) by decide) hN
  rw [show scale 1 = 1 by simp [scale], div_one, ← low_partition] at hb
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (sum_nonneg (fun _ _ => Nat.cast_nonneg _))) (rpow_nonneg (scale_pos N).le _)) hb

lemma quotient_one {N r : ℕ} (hr : r ∈ roots N) : 1 ≤ N/r := by
  obtain ⟨h1, h2⟩ := mem_Icc.mp ((geometry N).1 hr)
  exact Nat.div_pos h2 h1

lemma root_tail {C : ℝ} (hC : 1 ≤ C) (hh : CoverEstimate C) (N : ℕ)
    (t : ℝ) (ht : 1 ≤ t) :
    (∑ r ∈ roots N with t ≤ scale N / scale (N/r), ((N/r : ℕ) : ℝ)) * t ^ delta ≤
      (2 * (C + 3)) * N := by
  let S := (roots N).filter (fun r => t ≤ scale N / scale (N/r))
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp, hm⟩ := exists_max_image S (fun r => N/r) hS
    obtain ⟨hp', htp⟩ := mem_filter.mp hp
    let q := N / p
    have hq : 1 ≤ q := quotient_one hp'
    have hqn : q+1 ≤ N := (geometry N).2.2 p hp'
    have hsub : S ⊆ (roots N).filter (fun r => N/r < q + 1) :=
      fun r hr => mem_filter.mpr ⟨(mem_filter.mp hr).1, Nat.lt_succ_of_le (hm r hr)⟩
    have hcard : (∑ r ∈ S, ((N/r : ℕ) : ℝ)) ≤ (low N (q+1)).card := by
      rw [← low_partition]
      exact le_add_of_nonneg_of_le (Nat.cast_nonneg _) (sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => Nat.cast_nonneg _))
    have hscale : scale (q+1) ≤ 2 * scale q := by
      have hs := scale_mono (Nat.succ_pos q) (show q+1 ≤ 2*q by omega)
      unfold scale at *
      rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at hs
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
        log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq)]
    have ht' : t ≤ 2 * (scale N / scale (q+1)) := by
      have hq0 := scale_pos q
      have hq1 := scale_pos (q+1)
      have hn := scale_pos N
      have htq : t ≤ scale N / scale q := htp
      refine htq.trans ?_
      rw [← mul_div_assoc, div_le_div_iff₀ hq0 hq1]
      nlinarith
    have hpw : t ^ delta ≤ 2 * (scale N / scale (q+1)) ^ delta := by
      refine (rpow_le_rpow (zero_le_one.trans ht) ht' delta_pos.le).trans ?_
      have hpos := div_pos (scale_pos N) (scale_pos (q+1))
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hpos.le]
      exact mul_le_mul_of_nonneg_right (weak_power (by norm_num)) (by positivity)
    have hlo := low_bound hC hh (Nat.succ_pos q) hqn
    exact (mul_le_mul hcard hpw (by positivity) (by positivity)).trans (by linarith)
  · rw [show (roots N).filter (fun r => t ≤ scale N / scale (N/r)) = ∅
      from not_nonempty_iff_eq_empty.mp hS, sum_empty, zero_mul]
    positivity

def weight (c : ℝ) (N : ℕ) := (N : ℝ) / (scale N) ^ c

theorem moments (hh : CoverEstimate 44) {c : ℝ} (hc : c ≤ 1/2500)
    (N : ℕ) : (∑ r ∈ roots N, weight c (N/r)) ≤ (6/5 : ℝ) * weight c N := by
  have ht := root_tail (by norm_num : (1:ℝ) ≤ 44) hh N
  rw [show (2:ℝ) * (44 + 3) = 94 by norm_num] at ht
  have hi := small_moment hc (roots N) (fun r => ((N/r : ℕ) : ℝ)) (fun r => scale N / scale (N/r))
    N (by positivity) (fun r _ => by positivity)
    (fun r hr => (one_le_div (scale_pos _)).mpr (scale_mono (quotient_one hr)
      (Nat.div_le_self _ _)))
    (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (number_partition N).le)
    ht
  unfold weight
  rw [← mul_div_assoc, le_div_iff₀ (rpow_pos_of_pos (scale_pos _) _), sum_mul]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hi
  intro r _
  rw [div_rpow (scale_pos _).le (scale_pos _).le]
  ring

end OrderAudit.Elementary
end
