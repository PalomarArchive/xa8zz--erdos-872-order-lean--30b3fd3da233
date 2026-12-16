/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

/-! Finite Euler product and a reciprocal-prime estimate, adapted from Mira Leung. -/

noncomputable section
namespace Erdos872.PartsIArith

/-- Primes in `[1, z]`. -/
def primesUpTo (z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 z).filter Nat.Prime

lemma primesUpTo_eq_range (z : ℕ) :
    primesUpTo z = (Finset.range (z + 1)).filter Nat.Prime := by
  ext p
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩
    exact ⟨Nat.lt_succ_of_le hle, hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨⟨hp.one_le, Nat.le_of_lt_succ hlt⟩, hp⟩

lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), r ^ j ≤ (1 - r)⁻¹ := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [← one_div, le_div_iff₀ h1r]
  have hmul : (∑ j ∈ Finset.range (n + 1), r ^ j) * (1 - r) = 1 - r ^ (n + 1) := by
    have h := geom_sum_mul r (n + 1)
    linarith
  rw [hmul]
  have : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
  linarith

lemma harmonic_le_euler_prod (z : ℕ) :
    ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))⁻¹ := by
  let P := primesUpTo z
  -- Step 1: Bound the Euler product below by the finite geometric product
  have hstep1 : ∏ p ∈ P, (∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j) ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
    refine Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun j _ => by positivity) ?_
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hr1 : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp_prime.pos)]
      exact_mod_cast hp_prime.one_lt
    exact geom_sum_le_inv_one_sub hr0 hr1 z
  -- Step 2: Expand finite product of sums via Finset.prod_univ_sum
  let F : Finset (P → ℕ) := Fintype.piFinset (fun _ : P => Finset.range (z + 1))
  have hexpand : ∏ p ∈ P, (∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j) =
      ∑ f ∈ F, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    rw [← Finset.prod_coe_sort P (fun p => ∑ j ∈ Finset.range (z + 1), ((1 : ℝ) / (p : ℝ)) ^ j)]
    exact Finset.prod_univ_sum (t := fun _ : P => Finset.range (z + 1))
      (f := fun (p : P) (j : ℕ) => ((1 : ℝ) / (p.1 : ℝ)) ^ j)
  -- Step 3: Inject `Icc 1 z` into `F` via prime factorization
  let φ : ℕ → (P → ℕ) := fun m p => m.factorization p.1
  have hφ_mem : ∀ m ∈ Finset.Icc 1 z, φ m ∈ F := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    simp only [F, Fintype.mem_piFinset, Finset.mem_range, φ]
    intro p
    have hp_prime : p.1.Prime := (Finset.mem_filter.mp p.2).2
    have hm0 : m ≠ 0 := by omega
    have hpow : p.1 ^ (m.factorization p.1) ∣ m := Nat.ordProj_dvd m p.1
    have hle1 : p.1 ^ (m.factorization p.1) ≤ m := Nat.le_of_dvd (by omega) hpow
    have hle2 : 2 ^ (m.factorization p.1) ≤ p.1 ^ (m.factorization p.1) :=
      Nat.pow_le_pow_left hp_prime.two_le _
    have hlt3 : m.factorization p.1 < 2 ^ (m.factorization p.1) := Nat.lt_two_pow_self
    omega
  have hφ_val : ∀ m ∈ Finset.Icc 1 z,
      ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ m p) = (1 : ℝ) / (m : ℝ) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    have hprod_nat : ∏ p : P, p.1 ^ (m.factorization p.1) = m := by
      rw [Finset.prod_coe_sort P (fun p => p ^ (m.factorization p))]
      have hsub : m.factorization.support ⊆ P := by
        intro p hp
        rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
        simp only [P, primesUpTo, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp.1.one_le, le_trans (Nat.le_of_dvd (by omega) hp.2.1) hm.2⟩, hp.1⟩
      rw [← Finset.prod_subset hsub]
      · exact Nat.prod_factorization_pow_eq_self hm0
      · intro p _ hpnot
        have : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hpnot
        simp [this]
    have h1 : ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ m p) =
        1 / (∏ p : P, ((p.1 : ℝ) ^ (m.factorization p.1))) := by
      simp only [φ, one_div, inv_pow, Finset.prod_inv_distrib]
    rw [h1]
    congr 1
    exact_mod_cast hprod_nat
  have hφ_inj : Set.InjOn φ (Finset.Icc 1 z) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁' := Finset.mem_Icc.mp hm₁
    have hm₂' := Finset.mem_Icc.mp hm₂
    have h1 := hφ_val m₁ hm₁
    have h2 := hφ_val m₂ hm₂
    have heq' : (1 : ℝ) / (m₁ : ℝ) = (1 : ℝ) / (m₂ : ℝ) := by
      rw [← h1, ← h2]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [congr_fun heq p]
    have hm₁_pos : (m₁ : ℝ) ≠ 0 := by exact_mod_cast (by omega : m₁ ≠ 0)
    have hm₂_pos : (m₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : m₂ ≠ 0)
    have hcast : (m₁ : ℝ) = (m₂ : ℝ) := by
      have := congr_arg Inv.inv heq'
      simpa using this
    exact_mod_cast hcast
  have hstep2 : ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) ≤
      ∑ f ∈ F, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
    calc ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ)
        = ∑ m ∈ Finset.Icc 1 z, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (φ m p) := by
            refine Finset.sum_congr rfl fun m hm => (hφ_val m hm).symm
      _ = ∑ f ∈ (Finset.Icc 1 z).image φ, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
            rw [Finset.sum_image hφ_inj]
      _ ≤ ∑ f ∈ F, ∏ p : P, ((1 : ℝ) / (p.1 : ℝ)) ^ (f p) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
            intro f hf
            rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
            exact hφ_mem m hm
  linarith [hstep1, hexpand, hstep2]

lemma log_add_one_le_harmonic (z : ℕ) :
    Real.log ((z : ℝ) + 1) ≤ ∑ m ∈ Finset.Icc 1 z, (1 : ℝ) / (m : ℝ) := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog : Real.log ((k : ℝ) + 1 + 1) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hk1)]
      have hpos : (0 : ℝ) < ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) := by positivity
      have hle := Real.log_le_sub_one_of_pos hpos
      have hsimp : ((k : ℝ) + 1 + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp
        ring
      linarith
    linarith

lemma prod_one_sub_inv_le_inv_log (z : ℕ) (hz : 2 ≤ z) :
    ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)) ≤ 1 / Real.log (z : ℝ) := by
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hlog_le : Real.log (z : ℝ) ≤ Real.log ((z : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hH_le : Real.log (z : ℝ) ≤ ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))⁻¹ :=
    le_trans hlog_le (le_trans (log_add_one_le_harmonic z) (harmonic_le_euler_prod z))
  have hprod_pos : 0 < ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have : (1 : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp_prime.pos)]
      exact_mod_cast hp_prime.one_lt
    linarith
  have hinv_eq : ∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ))⁻¹ =
      (∏ p ∈ primesUpTo z, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [Finset.prod_inv_distrib]
  rw [hinv_eq] at hH_le
  rw [one_div]
  have := inv_anti₀ hlog_pos hH_le
  rwa [inv_inv] at this

lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h2 h2 (by norm_num) (by positivity)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have := Real.log_le_log (by norm_num) h4
  rwa [Real.log_exp] at this

end Erdos872.PartsIArith
end
