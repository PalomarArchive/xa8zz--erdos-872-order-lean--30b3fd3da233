module

public import Erdos872.Lower
public import Erdos872.Upper

public section

/-! The quantitative results are in `Erdos872.Upper`, `Erdos872.Divisors` and
`Erdos872.Lower`. Here we deduce the negative answers for the Prolonger-first game. -/

open Filter Real

namespace Erdos872

/-- No positive multiple of the board parameter is an eventual lower bound. -/
theorem not_eventually_linear :
    ¬ ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≥ ε * n := by
  rintro ⟨ε, hε, h⟩
  have hpow : Tendsto (fun n : ℕ => log n ^ (1 / 10000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn, hu, hl, hp⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (L_log_power.and (h.and (hpow.eventually (eventually_gt_atTop (1 / ε)))))).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd := (by positivity : 0 < 1 / ε).trans hp
  have hx := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hp) hn'
  have hy := (le_div_iff₀ hd).mp (hl.trans hu)
  linarith

/-- In particular the proposed eventual lower bounds approaching half of `n` fail. -/
theorem not_eventually_half :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2 := by
  intro h
  apply not_eventually_linear
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [h (1 / 2) (by norm_num)] with n hn
  linarith

end Erdos872
