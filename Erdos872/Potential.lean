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

public import Erdos872.Robust

@[expose] public section

/-! A weighted version of the root sweep of Formal Conjectures PR 8872. -/

noncomputable section
namespace Erdos872.PartsIDisproof
open Filter Finset

/-- Sum over `Act` after updating the budget of a single active cone `r₀ ∈ Act`. -/
lemma sum_update_of_mem {Act : Finset ℕ} {lbud : ℕ → ℕ} {r₀ k' : ℕ} (hr₀ : r₀ ∈ Act) :
    ∑ r ∈ Act, Function.update lbud r₀ k' r + lbud r₀ = ∑ r ∈ Act, lbud r + k' := by
  have h1 := Finset.add_sum_erase Act (Function.update lbud r₀ k') hr₀
  have h2 := Finset.add_sum_erase Act lbud hr₀
  have heq : ∑ r ∈ Act.erase r₀, Function.update lbud r₀ k' r = ∑ r ∈ Act.erase r₀, lbud r :=
    Finset.sum_congr rfl (fun r hr => Function.update_of_ne (Finset.ne_of_mem_erase hr) k' lbud)
  rw [Function.update_self] at h1
  omega

/-- Sum over `insert r₀ Act` after adding a newly activated cone `r₀ ∉ Act`. -/
lemma sum_insert_update_of_notMem {Act : Finset ℕ} {lbud : ℕ → ℕ} {r₀ k' : ℕ} (hr₀ : r₀ ∉ Act) :
    ∑ r ∈ insert r₀ Act, Function.update lbud r₀ k' r = k' + ∑ r ∈ Act, lbud r := by
  rw [Finset.sum_insert hr₀, Function.update_self]
  congr 1
  exact Finset.sum_congr rfl (fun r hr => Function.update_of_ne (by rintro rfl; exact hr₀ hr) k' lbud)

/-- Helper: `Nat.floor` monotonicity with exact `+ 1` step. -/
lemma floor_add_one_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x + 1 ≤ y) :
    Nat.floor x + 1 ≤ Nat.floor y := by
  rw [← Nat.floor_add_one hx]
  exact Nat.floor_mono hxy

/-- Post-opening invariant linking `L`, active cones `Act`, and unprocessed cones `U`. -/
structure PostInv (N b : ℕ) (R : Finset ℕ) (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : Prop where
  hL_sub : L ⊆ Finset.Icc 1 N
  hAct_sub : Act ⊆ R
  hU_sub : U ⊆ R
  hdisj : Disjoint Act U
  hact : ∀ r ∈ Act, SWin (proj r L) .prolonger (lbud r)
  hU_down : ∀ r ∈ U, IsSubDownset (proj r L) (Finset.Icc 1 (N / r))
  hU_dead : ∀ r ∈ U, r ∉ L → proj r L = ∅
  hcleared : ∀ r ∈ R, r ∉ Act → r ∉ U → proj r L = ∅

/-- Opening-phase invariant with `rem` opening selections remaining (`rem ≤ b`). -/
structure OpenInv (N b rem : ℕ) (R : Finset ℕ) (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : Prop where
  hL_sub : L ⊆ Finset.Icc 1 N
  hAct_sub : Act ⊆ R
  hU_sub : U ⊆ R
  hdisj : Disjoint Act U
  hact : ∀ r ∈ Act, SWin (proj r L) (.openP (rem + 1)) (lbud r)
  hU_down : ∀ r ∈ U, IsSubDownset (proj r L) (Finset.Icc 1 (N / r))
  hU_dead : ∀ r ∈ U, r ∉ L → proj r L = ∅
  hcleared : ∀ r ∈ R, r ∉ Act → r ∉ U → proj r L = ∅

lemma OpenInv.toPostInv {N b rem : ℕ} {R L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : OpenInv N b rem R L Act U lbud) :
    PostInv N b R L Act U lbud where
  hL_sub := inv.hL_sub
  hAct_sub := inv.hAct_sub
  hU_sub := inv.hU_sub
  hdisj := inv.hdisj
  hact := fun r hr => ((inv.hact r hr).openP_of_le (by omega)).to_prolonger_of_openP_one
  hU_down := inv.hU_down
  hU_dead := inv.hU_dead
  hcleared := inv.hcleared

lemma OpenInv.of_isSubDownset {N b rem : ℕ} {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r) {L' L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : OpenInv N b rem R L Act U lbud) (hsub : IsSubDownset L' L) :
    OpenInv N b rem R L' Act U lbud where
  hL_sub := Subset.trans hsub.1 inv.hL_sub
  hAct_sub := inv.hAct_sub
  hU_sub := inv.hU_sub
  hdisj := inv.hdisj
  hact := fun r hr => (inv.hact r hr).of_isSubDownset
    (proj_isSubDownset (hRpos r (inv.hAct_sub hr)) hsub)
  hU_down := fun r hr => isSubDownset_trans
    (proj_isSubDownset (hRpos r (inv.hU_sub hr)) hsub) (inv.hU_down r hr)
  hU_dead := fun r hr => root_dead_of_isSubDownset (hRpos r (inv.hU_sub hr)) hsub (inv.hU_dead r hr)
  hcleared := fun r hr hna hnu =>
    Finset.subset_empty.mp ((inv.hcleared r hr hna hnu) ▸ proj_mono hsub.1)

end Erdos872.PartsIDisproof
end

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof Filter Finset
variable {N : ℕ} {M : ℝ} {W : ℕ → ℕ} {G : ℕ → Finset ℕ} {J : ℕ → ℕ}

/-- Maximum cone weight `W r` over `U`. -/
def maxW (W : ℕ → ℕ) (U : Finset ℕ) : ℕ :=
  U.sup (fun r => W r)

lemma div_le_maxW {U : Finset ℕ} {r : ℕ} (hr : r ∈ U) : W r ≤ maxW W U :=
  Finset.le_sup (f := fun r => W r) hr

lemma maxW_mono {U₁ U₂ : Finset ℕ} (h : U₁ ⊆ U₂) : maxW W U₁ ≤ maxW W U₂ :=
  Finset.sup_mono h

/-- Potential at a free Shortener turn (no pending active-cone immediate response). -/
noncomputable def potShort (W : ℕ → ℕ) (E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * ((∑ r ∈ U, W r : ℕ) : ℝ)

/-- Potential at a regular Prolonger turn. -/
noncomputable def potProl (W : ℕ → ℕ) (E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * (((∑ r ∈ U, W r : ℕ) : ℝ) + (maxW W U : ℝ))

/-- Potential during Prolonger's opening phase with `rem` opening selections left. -/
noncomputable def potOpen (W : ℕ → ℕ) (R E : Finset ℕ) (M : ℝ)
    (L Act U : Finset ℕ) (lbud : ℕ → ℕ) (rem : ℕ) : ℝ :=
  ((L ∩ E).card : ℝ) + (U.card : ℝ) + ((∑ r ∈ Act, lbud r : ℕ) : ℝ) +
    (M / 2) * (((∑ r ∈ U, W r : ℕ) : ℝ) + (rem : ℝ) * (maxW W R : ℝ))

lemma potShort_nonneg (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    0 ≤ potShort W E M L Act U lbud := by
  unfold potShort
  positivity

lemma potProl_nonneg (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    0 ≤ potProl W E M L Act U lbud := by
  unfold potProl
  positivity

lemma potOpen_nonneg (hM : 0 ≤ M) (R E L Act U : Finset ℕ) (lbud : ℕ → ℕ) (rem : ℕ) :
    0 ≤ potOpen W R E M L Act U lbud rem := by
  unfold potOpen
  positivity

lemma potShort_le_potProl (hM : 0 ≤ M) (E L Act U : Finset ℕ) (lbud : ℕ → ℕ) :
    potShort W E M L Act U lbud ≤ potProl W E M L Act U lbud := by
  unfold potShort potProl
  have h : 0 ≤ (M / 2) * (maxW W U : ℝ) := by positivity
  linarith

lemma potShort_mono_L (_ : 0 ≤ M) {E L' L Act U : Finset ℕ} {lbud : ℕ → ℕ} (hsub : L' ⊆ L) :
    potShort W E M L' Act U lbud ≤ potShort W E M L Act U lbud := by
  unfold potShort
  have hc : (L' ∩ E).card ≤ (L ∩ E).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have hcR : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) := Nat.cast_le.mpr hc
  linarith

lemma potProl_mono_L (_ : 0 ≤ M) {E L' L Act U : Finset ℕ} {lbud : ℕ → ℕ} (hsub : L' ⊆ L) :
    potProl W E M L' Act U lbud ≤ potProl W E M L Act U lbud := by
  unfold potProl
  have hc : (L' ∩ E).card ≤ (L ∩ E).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have hcR : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) := Nat.cast_le.mpr hc
  linarith

end OrderAudit.Weighted
end
