module

public import Erdos872.Cover
public import Erdos872.Mertens

@[expose] public section

/-! Simultaneous bounds for all opening allowances, then both minimax games. -/

noncomputable section
namespace OrderAudit.Elementary
open Finset Real Roots Filter Weighted Erdos872

lemma weight_nonneg (c : ℝ) (n : ℕ) : 0 ≤ weight c n :=
  div_nonneg (Nat.cast_nonneg _) (rpow_nonneg (scale_pos _).le _)

lemma weight_antitone {a c : ℝ} (h : a ≤ c) (n : ℕ) : weight c n ≤ weight a n :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (rpow_pos_of_pos (scale_pos _) _)
    (rpow_le_rpow_of_exponent_le (scale_one _) h)

lemma weight_max {c : ℝ} (hc : 0 ≤ c) {N r : ℕ} (hr : r ∈ roots N) :
    weight c (N/r) ≤ √(N : ℝ) := by
  exact (div_le_self (Nat.cast_nonneg _) (one_le_rpow (scale_one _) hc)).trans
    ((Nat.cast_le.mpr (quotient_le_sqrt hr)).trans nat_sqrt_le_real_sqrt)

lemma scale_large : Tendsto scale atTop atTop :=
  tendsto_atTop_add_const_left _ _ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma scale_small : ∀ᶠ n : ℕ in atTop, 10 * scale n ≤ √(n : ℝ) := by
  have hl := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).def
    (show (0:ℝ) < 1/20 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl, scale_large.eventually_ge_atTop 2]
    with n hn hs
  unfold scale at *
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (n:ℝ)), ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (sqrt_nonneg _)] at hn
  linarith

lemma absorb_constant (K : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, K * weight (a+a) n ≤ weight a n := by
  filter_upwards [((tendsto_rpow_atTop ha).comp scale_large).eventually_ge_atTop K]
    with n hn
  have h : K ≤ scale n ^ a := hn
  calc
    _ ≤ scale n ^ a * weight (a+a) n :=
      mul_le_mul_of_nonneg_right h (weight_nonneg _ _)
    _ = _ := by
      unfold weight
      rw [rpow_add (scale_pos _)]
      have hpos := rpow_pos_of_pos (scale_pos n) a
      field_simp

lemma overhead {C c : ℝ} (hC : 1 ≤ C) (hh : CoverEstimate C)
    (hc : 0 < c) (hd : c ≤ delta) (hc1 : c ≤ 1)
    (hm : ∀ n : ℕ, ∑ r ∈ roots n, weight c (n/r) ≤ 6/5 * weight c n) :
    ∀ᶠ n : ℕ in atTop, (outside n (roots n) : ℝ) + (roots n).card ≤
      (1/10 : ℝ) * weight (c/2) n := by
  have hh' := absorb_constant (10 * (C+3+6/5)) (half_pos hc)
  filter_upwards [hh', eventually_ge_atTop 1] with n hn hn1
  rw [add_halves] at hn
  have ho : (outside n (roots n) : ℝ) ≤ (C+3) * weight c n := by
    have ho' : (outside n (roots n) : ℝ) ≤ (C+3) * weight delta n := by
      rw [weight, ← mul_div_assoc, le_div_iff₀ (rpow_pos_of_pos (scale_pos _) _)]
      exact outside_bound hC hh hn1
    exact ho'.trans (mul_le_mul_of_nonneg_left (weight_antitone hd _) (by positivity))
  have hr : ((roots n).card : ℝ) ≤ 6/5 * weight c n := by
    calc
      _ = ∑ _r ∈ roots n, (1:ℝ) := by simp
      _ ≤ _ := by
        refine (sum_le_sum ?_).trans (hm n)
        intro r hr
        rw [weight, one_le_div (rpow_pos_of_pos (scale_pos _) _)]
        have ht := rpow_le_rpow_of_exponent_le (scale_one (n/r)) hc1
        rw [rpow_one] at ht
        exact ht.trans (scale_le (quotient_one hr))
  linarith

lemma opening {N b : ℕ} {a K : ℝ} (ha1 : a+a ≤ 1)
    (hb : (b:ℝ) ≤ K) (h : K * weight a N < N)
    (hs : 10 * scale N ≤ √(N:ℝ)) :
    (b:ℝ) * √(N:ℝ) ≤ 1/10 * weight a N := by
  have hp := rpow_pos_of_pos (scale_pos N) a
  have hN : 0 < (N:ℝ) := (mul_nonneg ((Nat.cast_nonneg _).trans hb)
    (weight_nonneg _ _)).trans_lt h
  rw [weight, ← mul_div_assoc, div_lt_iff₀ hp] at h
  have hkb : (b:ℝ) ≤ scale N ^ a :=
    hb.trans (le_of_lt (lt_of_mul_lt_mul_right (by rwa [mul_comm (scale N ^ a)]
      : K * (N:ℝ) < scale N ^ a * N) hN.le))
  have hsc : (b:ℝ) * scale N ^ a ≤ scale N := by
    refine (mul_le_mul_of_nonneg_right hkb hp.le).trans ?_
    rw [← rpow_add (scale_pos _)]
    simpa using rpow_le_rpow_of_exponent_le (scale_one N) ha1
  have hm := mul_le_mul_of_nonneg_right (show 10 * ((b:ℝ) * scale N ^ a) ≤ √(N:ℝ)
    by linarith) (sqrt_nonneg (N:ℝ))
  rw [mul_self_sqrt hN.le] at hm
  rw [weight, ← mul_div_assoc, le_div_iff₀ hp]
  linarith

theorem game_rate (hh : CoverEstimate 44) :
    ∃ K : ℝ, ∀ n : ℕ,
      max (L n : ℝ) (shortFirst n : ℝ) ≤ K * weight (1/5000) n := by
  let c : ℝ := 1/2500
  let a := c/2
  have hc : 0 < c := by norm_num [c]
  have ha : 0 < a := half_pos hc
  have ha1 : a+a ≤ 1 := by norm_num [a, c]
  have hcost := overhead (by norm_num) hh hc (by norm_num [c, delta]) (by norm_num [c])
    (moments hh le_rfl)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hcost.and scale_small)
  let B := scale N₀ ^ a
  have hB : 1 ≤ B := one_le_rpow (scale_one N₀) ha.le
  have hB0 := zero_lt_one.trans_le hB
  let rate := fun b n : ℕ => B * (b + 5 : ℝ) * weight a n
  have hbgt : Budget rate := by
    intro n b _
    let K := B * (b + 5 : ℝ)
    let T := B * (b + 6 : ℝ)
    have hK : 1 ≤ K := one_le_mul_of_one_le_of_one_le hB (by linarith [Nat.cast_nonneg (α:=ℝ) b])
    have hBK : B ≤ K := by dsimp [K]; nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    have hkb : (b:ℝ) ≤ K := by dsimp [K]; nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    have ht : 0 ≤ T := by unfold T; positivity
    have hTK : T ≤ 6/5 * K := by
      unfold T K
      nlinarith [Nat.cast_nonneg (α:=ℝ) b]
    by_cases htriv : (n:ℝ) ≤ rate b n
    · exact Or.inl htriv
    right
    have h : K * weight a n < n := lt_of_not_ge htriv
    have hN : 0 < (n:ℝ) := (mul_nonneg (zero_le_one.trans hK) (weight_nonneg _ _)).trans_lt h
    have hn0 : 1 ≤ n := by exact_mod_cast hN
    have hn : N₀ ≤ n := by
      by_contra! hl
      have hp : scale n ^ a ≤ K :=
        (rpow_le_rpow (scale_pos _).le (scale_mono hn0 hl.le) ha.le).trans hBK
      rw [weight, ← mul_div_assoc, div_lt_iff₀ (rpow_pos_of_pos (scale_pos _) _)] at h
      nlinarith
    obtain ⟨ho, hs⟩ := hN₀ n hn
    have hoop := opening ha1 hkb h hs
    have hw := weight_nonneg a n
    have hrate (q : ℕ) : rate (b+1) q = T * weight a q := by
      unfold rate T
      push_cast
      ring
    obtain ⟨hset, hsep, hlt⟩ := geometry n
    refine ⟨roots n, T * √(n:ℝ), hset, hsep, ?_, by positivity, ?_⟩
    · intro r hr
      refine ⟨hlt r hr, ?_⟩
      rw [hrate]
      exact mul_le_mul_of_nonneg_left (weight_max ha.le hr) ht
    · have hma := moments hh (show a ≤ 1/2500 by norm_num [a, c]) n
      simp_rw [hrate]
      rw [← mul_sum]
      have hp := mul_le_mul_of_nonneg_left (add_le_add hma hoop) ht
      have hfix := mul_le_mul_of_nonneg_right hK hw
      have hinc := mul_le_mul_of_nonneg_right hTK hw
      have hpaid := mul_nonneg (zero_le_one.trans hK) hw
      change (outside n (roots n) : ℝ) + (roots n).card ≤ 1/10 * weight a n at ho
      change _ ≤ K * weight a n
      linear_combination ho + 1/10 * hfix + 1/2 * hp + 13/20 * hinc + 3/25 * hpaid
  rw [show (1/5000:ℝ) = a by norm_num [a, c]]
  refine ⟨B * 7, fun n => max_le ?_ ?_⟩
  · refine (L_le_of_budget hbgt n).trans ?_
    unfold rate
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hB0.le)
      (weight_nonneg _ _)
  · refine (Nat.cast_le.mpr (shortFirst_le_V_two n)).trans
      ((V_le_of_budget hbgt n 2 (by decide)).trans ?_)
    norm_num [rate]

theorem power_of_cover (hh : CoverEstimate 44) :
    ∀ᶠ n : ℕ in atTop, max (L n : ℝ) (shortFirst n : ℝ) ≤ (n : ℝ) /
      log n ^ (1/10000 : ℝ) := by
  obtain ⟨K, hk⟩ := game_rate hh
  have hc : (0:ℝ) < 1/10000 := by norm_num
  filter_upwards [absorb_constant K hc, eventually_ge_atTop 2] with n h hn
  rw [show (1/10000:ℝ) + 1/10000 = 1/5000 by norm_num] at h
  refine ((hk n).trans h).trans ?_
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (rpow_pos_of_pos hl _)
  exact rpow_le_rpow hl.le (le_add_of_nonneg_left zero_le_one) hc.le

end OrderAudit.Elementary
end

/-! A power-log bound for both starts of the primitive-set game on `[2,n]`. -/

noncomputable section
open Real Filter OrderAudit

namespace OrderAudit.Elementary

lemma loss_fifteen : LossEstimate 15 := by
  intro X A hA h
  have hsum := mertensPSeries (by norm_num : (-(3 / 2) : ℝ) < -1)
  apply (log_loss X A hA h).trans
  apply mul_le_mul_of_nonneg_right _ (scale_pos A).le
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith

lemma elementary_cover : CoverEstimate 44 := by
  have hm : ReciprocalEstimate 9 := band_reciprocal
  have he : exp (3/10 * 9) ≤ 27 := by
    calc
      _ ≤ exp ((3:ℕ) * 1) := exp_le_exp.mpr (by norm_num)
      _ = (exp 1) ^ 3 := exp_natCast_mul _ _
      _ ≤ (3:ℝ) ^ 3 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ = _ := by norm_num
  intro N A hA h
  exact (cover hm loss_fifteen N A hA h).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end OrderAudit.Elementary

namespace Erdos872

theorem both_log_bound :
    ∃ C : ℝ, ∀ n : ℕ, max (L n : ℝ) (OrderAudit.shortFirst n : ℝ) ≤
      C * n / (1 + Real.log n) ^ (1/5000 : ℝ) := by
  obtain ⟨C, h⟩ := Elementary.game_rate Elementary.elementary_cover
  exact ⟨C, fun n => by rw [mul_div_assoc]; exact h n⟩

theorem both_log_power :
    ∀ᶠ n : ℕ in atTop, max (L n : ℝ) (OrderAudit.shortFirst n : ℝ) ≤
      (n : ℝ) / (Real.log n) ^ (1/10000 : ℝ) :=
  Elementary.power_of_cover Elementary.elementary_cover

theorem L_log_power :
    ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤ (n : ℝ) / (Real.log n) ^ (1/10000 : ℝ) :=
  both_log_power.mono fun _ h => (le_max_left _ _).trans h

end Erdos872
end
