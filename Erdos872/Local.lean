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

public import Erdos872.Potential

@[expose] public section

/-! The local response after the opening: simultaneous induction over the live set. -/

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof Filter Finset
variable {N : ℕ} {M : ℝ} {W : ℕ → ℕ} {G : ℕ → Finset ℕ} {J : ℕ → ℕ}

/-- Post-opening invariant linking `L`, active cones `Act`, and unprocessed cones `U`. -/
structure LocalInv (G : ℕ → Finset ℕ) (N b : ℕ) (R : Finset ℕ) (L Act U : Finset ℕ) (lbud : ℕ → ℕ) : Prop where
  hL_sub : L ⊆ Finset.Icc 1 N
  hAct_sub : Act ⊆ R
  hU_sub : U ⊆ R
  hdisj : Disjoint Act U
  hact : ∀ r ∈ Act, SWin (proj r L) .prolonger (lbud r)
  hU_down : ∀ r ∈ U, IsSubDownset (proj r L) (G r)
  hU_dead : ∀ r ∈ U, r ∉ L → proj r L = ∅
  hcleared : ∀ r ∈ R, r ∉ Act → r ∉ U → proj r L = ∅

lemma LocalInv.of_isSubDownset {N b : ℕ} {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r) {L' L Act U : Finset ℕ} {lbud : ℕ → ℕ}
    (inv : LocalInv G N b R L Act U lbud) (hsub : IsSubDownset L' L) :
    LocalInv G N b R L' Act U lbud where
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

/-- Core simultaneous strong induction on `L.card` proving both `FreeShortener` and
`Prolonger` bounds with zero trace machinery. -/
lemma sweep_from_sources {N b : ℕ} {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r)
    (hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {M : ℝ} (hM : 0 ≤ M)
    (cert : ∀ r ∈ R, SWin (G r) (.openP 2) (J r))
    (hM_bound : ∀ r ∈ R, (J r : ℝ) ≤ M * ((W r : ℕ) : ℝ)) :
    let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
    ∀ n : ℕ, ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
      L.card ≤ n → LocalInv G N b R L Act U lbud →
      SWin L .shortener (Nat.floor (potShort W E M L Act U lbud)) ∧
      SWin L .prolonger (Nat.floor (potProl W E M L Act U lbud)) := by
  intro E n
  induction n with
  | zero =>
    intro L Act U lbud hcard _
    have hemp : L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hemp
    exact ⟨SWin.empty _ _, SWin.empty _ _⟩
  | succ n ih =>
    -- Helper: for any `x ∈ L'` with `r₀ ∈ R` and `r₀ ∣ x`, no other `r ∈ R` divides `x`.
    have unique_root : ∀ {L' : Finset ℕ}, L' ⊆ Finset.Icc 1 N →
        ∀ {x r₁ r₂ : ℕ}, x ∈ L' → r₁ ∈ R → r₂ ∈ R → r₁ ∣ x → r₂ ∣ x → r₁ = r₂ := by
      intro L' hL' x r₁ r₂ hx hr₁ hr₂ h1 h2
      by_contra hne
      have hxIcc := Finset.mem_Icc.mp (hL' hx)
      exact minimalRoots_cone_incomparable hRlcm hr₁ hr₂ hne h1 h2 hxIcc.2 hxIcc.1 (dvd_refl x)
    -- Step 1: prove `FreeShortener` for any `L` with `L.card ≤ n + 1`.
    have hShort : ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
        L.card ≤ n + 1 → LocalInv G N b R L Act U lbud →
        SWin L .shortener (Nat.floor (potShort W E M L Act U lbud)) := by
      intro L Act U lbud hcard inv
      refine SWin.shortener (fun L' hL' => ?_)
      by_cases hne : L'.Nonempty
      · have inv' := inv.of_isSubDownset hRpos hL'
        have hcard' : L'.card ≤ n + 1 := le_trans (Finset.card_le_card hL'.1) hcard
        let Ulive := U.filter (· ∈ L')
        by_cases hUlive : Ulive.Nonempty
        · -- Clause 2: Root sweep! Pick `r* ∈ Ulive` maximizing `W r`.
          obtain ⟨rstar, hrstar_mem, hrstar_max⟩ :=
            Finset.exists_max_image Ulive (fun r => W r) hUlive
          have hrstarU : rstar ∈ U := (Finset.mem_filter.mp hrstar_mem).1
          have hrstarL' : rstar ∈ L' := (Finset.mem_filter.mp hrstar_mem).2
          have hrstarR : rstar ∈ R := inv'.hU_sub hrstarU
          have hrstar_pos : 1 ≤ rstar := hRpos rstar hrstarR
          let Lnext := afterMove L' rstar
          let Unext := Ulive.erase rstar
          have hUnext_sub : Unext ⊆ U :=
            Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ _)
          have inv_next : LocalInv G N b R Lnext Act Unext lbud := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              inv'.hAct_sub, Subset.trans hUnext_sub inv'.hU_sub,
              Disjoint.mono_right hUnext_sub inv'.hdisj, ?_, ?_, ?_, ?_⟩
            · intro r hr
              have hne_r : r ≠ rstar := fun h =>
                Finset.disjoint_left.mp inv'.hdisj hr (h ▸ hrstarU)
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hAct_sub hr) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact (inv'.hact r hr).of_isSubDownset
                (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)
            · intro r hr
              have hne_r : r ≠ rstar := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := hUnext_sub hr
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hU_sub hrU) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hrU)) hndvd)
                (inv'.hU_down r hrU)
            · intro r hr
              have hne_r : r ≠ rstar := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := hUnext_sub hr
              have hndvd : ¬ r ∣ rstar := fun h =>
                minimalRoots_cone_incomparable hRlcm (inv'.hU_sub hrU) hrstarR hne_r
                  h (dvd_refl _) (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).2
                  (Finset.mem_Icc.mp (inv'.hL_sub hrstarL')).1 (dvd_refl _)
              exact root_dead_of_external (hRpos r (inv'.hU_sub hrU)) hndvd (inv'.hU_dead r hrU)
            · intro r hr hna hnu
              by_cases hrU : r ∈ U
              · by_cases hreq : r = rstar
                · subst hreq
                  exact proj_afterMove_root hrstar_pos L'
                · have hnotlive : r ∉ Ulive := fun hl =>
                    hnu (Finset.mem_erase.mpr ⟨hreq, hl⟩)
                  have hrnotL' : r ∉ L' := fun h =>
                    hnotlive (Finset.mem_filter.mpr ⟨hrU, h⟩)
                  have hemp := inv'.hU_dead r hrU hrnotL'
                  exact Finset.subset_empty.mp (hemp ▸ proj_mono (afterMove_subset L' rstar))
              · exact Finset.subset_empty.mp
                  ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' rstar))
          have hlt : Lnext.card ≤ n := by
            have := card_afterMove_lt hrstarL'
            dsimp only [Lnext]
            omega
          have hprol_next := (ih Lnext Act Unext lbud hlt inv_next).2
          -- Potential inequality: `potProl(Lnext, Act, Unext) + 1 ≤ potShort(L, Act, U)`
          have hpot : potProl W E M Lnext Act Unext lbud + 1 ≤ potShort W E M L Act U lbud := by
            unfold potProl potShort
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : Unext.card + 1 ≤ U.card := by
              have h1 : Unext.card + 1 = Ulive.card := by
                have := Finset.card_erase_add_one hrstar_mem
                omega
              have h2 : Ulive.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
              omega
            have hUcardR : (Unext.card : ℝ) + 1 ≤ (U.card : ℝ) := by exact_mod_cast hUcard
            have hmax_le : maxW W Unext ≤ W rstar := by
              unfold maxW
              apply Finset.sup_le
              intro r hr
              exact hrstar_max r (Finset.erase_subset _ _ hr)
            have hsum_le : ∑ r ∈ Unext, W r + maxW W Unext ≤ ∑ r ∈ U, W r := by
              have h1 : ∑ r ∈ Unext, W r + W rstar = ∑ r ∈ Ulive, W r :=
                Finset.sum_erase_add Ulive (fun r => W r) hrstar_mem
              have h2 : ∑ r ∈ Ulive, W r ≤ ∑ r ∈ U, W r :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              omega
            have hsum_leR : ((∑ r ∈ Unext, W r : ℕ) : ℝ) + (maxW W Unext : ℝ) ≤
                ((∑ r ∈ U, W r : ℕ) : ℝ) := by exact_mod_cast hsum_le
            have hM2 : 0 ≤ M / 2 := by positivity
            nlinarith
          exact Or.inr ⟨rstar, hrstarL', Nat.floor (potProl W E M Lnext Act Unext lbud),
            floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
        · -- `Ulive = ∅`: every unprocessed cone is dead! Drop `U := ∅`.
          have hUdead_all : ∀ r ∈ U, proj r L' = ∅ := by
            intro r hrU
            have hrnotL' : r ∉ L' := fun h =>
              hUlive ⟨r, Finset.mem_filter.mpr ⟨hrU, h⟩⟩
            exact inv'.hU_dead r hrU hrnotL'
          by_cases hAct_live : ∃ r ∈ Act, (proj r L').Nonempty
          · -- Clause 3: Advance an active cone!
            obtain ⟨r₀, hr₀Act, hr₀ne⟩ := hAct_live
            have hr₀R : r₀ ∈ R := inv'.hAct_sub hr₀Act
            have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
            have hsw_short : SWin (proj r₀ L') .shortener (lbud r₀) :=
              (inv'.hact r₀ hr₀Act).to_shortener_of_prolonger
            obtain ⟨m₀, hm₀, k', hk', hnext_r₀⟩ := hsw_short.elim_shortener hr₀ne
            have hxL' : r₀ * m₀ ∈ L' := (mem_proj_iff hr₀pos).mp hm₀
            let Lnext := afterMove L' (r₀ * m₀)
            let lbud' := Function.update lbud r₀ k'
            have inv_next : LocalInv G N b R Lnext Act ∅ lbud' := by
              refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
                inv'.hAct_sub, Finset.empty_subset R, Finset.disjoint_empty_right Act,
                ?_, fun _ h => absurd h (Finset.notMem_empty _),
                fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
              · intro r hr
                by_cases hreq : r = r₀
                · subst hreq
                  simp only [lbud', Function.update_self]
                  rwa [proj_afterMove_internal hr₀pos L' m₀]
                · simp only [lbud', Function.update_of_ne hreq]
                  have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  exact (inv'.hact r hr).of_isSubDownset
                    (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)
              · intro r hr hna _
                by_cases hrU : r ∈ U
                · exact Finset.subset_empty.mp
                    ((hUdead_all r hrU) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
                · exact Finset.subset_empty.mp
                    ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
            have hlt : Lnext.card ≤ n := by
              have := card_afterMove_lt hxL'
              dsimp only [Lnext]
              omega
            have hprol_next := (ih Lnext Act ∅ lbud' hlt inv_next).2
            have hpot : potProl W E M Lnext Act ∅ lbud' + 1 ≤ potShort W E M L Act U lbud := by
              unfold potProl potShort
              simp only [maxW, Finset.sup_empty, Nat.bot_eq_zero, Finset.card_empty,
                Finset.sum_empty, Nat.cast_zero, add_zero, mul_zero]
              have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_card
                  (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
              have hsum_step : ∑ r ∈ Act, lbud' r + 1 ≤ ∑ r ∈ Act, lbud r := by
                have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
                dsimp only [lbud']
                omega
              have hsum_stepR : ((∑ r ∈ Act, lbud' r : ℕ) : ℝ) + 1 ≤
                  ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
              have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
              have hMU0 : (0 : ℝ) ≤ (M / 2) * ((∑ r ∈ U, W r : ℕ) : ℝ) := by positivity
              linarith
            exact Or.inr ⟨r₀ * m₀, hxL', Nat.floor (potProl W E M Lnext Act ∅ lbud'),
              floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
          · -- Clause 4: Every cone in `R` is empty; pick any `y ∈ L'` (must lie in `E`).
            push Not at hAct_live
            obtain ⟨y, hyL'⟩ := hne
            have hy_ndvd : ∀ r ∈ R, ¬ r ∣ y := by
              intro r hrR hry
              obtain ⟨m, rfl⟩ := hry
              have hm : m ∈ proj r L' := (mem_proj_iff (hRpos r hrR)).mpr hyL'
              by_cases hrAct : r ∈ Act
              · exact Finset.notMem_empty m (hAct_live r hrAct ▸ hm)
              · by_cases hrU : r ∈ U
                · exact Finset.notMem_empty m (hUdead_all r hrU ▸ hm)
                · exact Finset.notMem_empty m (inv'.hcleared r hrR hrAct hrU ▸ hm)
            have hyE : y ∈ L' ∩ E :=
              Finset.mem_inter.mpr ⟨hyL', Finset.mem_filter.mpr ⟨inv'.hL_sub hyL', hy_ndvd⟩⟩
            let Lnext := afterMove L' y
            have inv_next : LocalInv G N b R Lnext Act ∅ lbud := by
              refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
                inv'.hAct_sub, Finset.empty_subset R, Finset.disjoint_empty_right Act,
                ?_, fun _ h => absurd h (Finset.notMem_empty _),
                fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
              · intro r hr
                exact (inv'.hact r hr).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) (hy_ndvd r (inv'.hAct_sub hr)))
              · intro r hr hna _
                by_cases hrU : r ∈ U
                · exact Finset.subset_empty.mp
                    ((hUdead_all r hrU) ▸ proj_mono (afterMove_subset L' y))
                · exact Finset.subset_empty.mp
                    ((inv'.hcleared r hr hna hrU) ▸ proj_mono (afterMove_subset L' y))
            have hlt : Lnext.card ≤ n := by
              have := card_afterMove_lt hyL'
              dsimp only [Lnext]
              omega
            have hprol_next := (ih Lnext Act ∅ lbud hlt inv_next).2
            have hpot : potProl W E M Lnext Act ∅ lbud + 1 ≤ potShort W E M L Act U lbud := by
              unfold potProl potShort
              simp only [maxW, Finset.sup_empty, Nat.bot_eq_zero, Finset.card_empty,
                Finset.sum_empty, Nat.cast_zero, add_zero, mul_zero]
              have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
                have := heq.symm ▸ hyE
                exact notMem_afterMove_self L' y (Finset.mem_inter.mp this).1
              have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
                Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
              have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
                exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
              have hU0 : (0 : ℝ) ≤ (U.card : ℝ) := by positivity
              have hMU0 : (0 : ℝ) ≤ (M / 2) * ((∑ r ∈ U, W r : ℕ) : ℝ) := by positivity
              linarith
            exact Or.inr ⟨y, hyL', Nat.floor (potProl W E M Lnext Act ∅ lbud),
              floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot, hprol_next⟩
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    -- Step 2: prove `Prolonger` for any `L` with `L.card ≤ n + 1`.
    intro L Act U lbud hcard inv
    refine ⟨hShort L Act U lbud hcard inv, ?_⟩
    refine SWin.prolonger (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    have hcard' : L'.card ≤ n + 1 := le_trans (Finset.card_le_card hL'.1) hcard
    refine ⟨?_, ?_⟩
    · -- Prolonger passes: enters `FreeShortener` on `L'`.
      exact (hShort L' Act U lbud hcard' inv').mono_k
        (Nat.floor_mono (le_trans (potShort_le_potProl hM _ _ _ _ _)
          (potProl_mono_L hM hL'.1)))
    · -- Prolonger selects `x ∈ L'`.
      intro x hxL'
      by_cases hexR : ∃ r ∈ R, r ∣ x
      · obtain ⟨r₀, hr₀R, hr₀x⟩ := hexR
        have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
        obtain ⟨m₀, rfl⟩ := hr₀x
        have hm₀ : m₀ ∈ proj r₀ L' := (mem_proj_iff hr₀pos).mpr hxL'
        by_cases hr₀Act : r₀ ∈ Act
        · -- Case 1: `r₀` is ALREADY active -> Clause 1 immediate local response!
          obtain ⟨k', hk', hloc_short⟩ := (inv'.hact r₀ hr₀Act).elim_prolonger hm₀
          let L₁ := afterMove L' (r₀ * m₀)
          let lbud₁ := Function.update lbud r₀ k'
          have hL₁_card : L₁.card ≤ n := by
            have := card_afterMove_lt hxL'
            dsimp only [L₁]
            omega
          have hsw_L₁ : SWin L₁ .shortener (Nat.floor (potProl W E M L₁ Act U lbud₁)) := by
            refine SWin.shortener (fun L₂ hL₂ => ?_)
            have hL₂_sub : L₂ ⊆ Finset.Icc 1 N :=
              Subset.trans hL₂.1 (Subset.trans (afterMove_subset _ _) inv'.hL_sub)
            have hL₂_card : L₂.card ≤ n := le_trans (Finset.card_le_card hL₂.1) hL₁_card
            have hloc₂ : SWin (proj r₀ L₂) .shortener k' := by
              have hsub2 : IsSubDownset (proj r₀ L₂) (afterMove (proj r₀ L') m₀) := by
                have h1 := proj_isSubDownset hr₀pos hL₂
                rwa [proj_afterMove_internal hr₀pos L' m₀] at h1
              exact hloc_short.of_isSubDownset hsub2
            by_cases hcone_ne : (proj r₀ L₂).Nonempty
            · -- Subcase 1b: local cone `r₀` is still nonempty -> Shortener responds inside `r₀`!
              obtain ⟨m₂, hm₂, k'', hk'', hloc_prol⟩ := hloc₂.elim_shortener hcone_ne
              have hyL₂ : r₀ * m₂ ∈ L₂ := (mem_proj_iff hr₀pos).mp hm₂
              let L₃ := afterMove L₂ (r₀ * m₂)
              let lbud₂ := Function.update lbud r₀ k''
              have hL₃_card : L₃.card ≤ n := by
                have := card_afterMove_lt hyL₂
                dsimp only [L₃]
                omega
              have inv₃ : LocalInv G N b R L₃ Act U lbud₂ := by
                refine ⟨Subset.trans (afterMove_subset _ _) hL₂_sub,
                  inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
                · intro r hr
                  by_cases hreq : r = r₀
                  · subst hreq
                    simp only [lbud₂, Function.update_self]
                    rwa [proj_afterMove_internal hr₀pos L₂ m₂]
                  · simp only [lbud₂, Function.update_of_ne hreq]
                    have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                      hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₀))
                    have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                      hreq (unique_root hL₂_sub hyL₂ (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₂))
                    have h1 := (inv'.hact r hr).of_isSubDownset
                      (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd₁)
                    have h2 := h1.of_isSubDownset (proj_isSubDownset (hRpos r (inv'.hAct_sub hr)) hL₂)
                    exact h2.of_isSubDownset
                      (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd₂)
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                    hreq (unique_root hL₂_sub hyL₂ (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₂))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact isSubDownset_trans (proj_afterMove_external hrp hndvd₂)
                    (isSubDownset_trans (proj_isSubDownset hrp hL₂)
                      (isSubDownset_trans (proj_afterMove_external hrp hndvd₁) (inv'.hU_down r hr)))
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hndvd₂ : ¬ r ∣ r₀ * m₂ := fun h =>
                    hreq (unique_root hL₂_sub hyL₂ (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₂))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  have hd₁ := root_dead_of_external hrp hndvd₁ (inv'.hU_dead r hr)
                  have hd₂ := root_dead_of_isSubDownset hrp hL₂ hd₁
                  exact root_dead_of_external hrp hndvd₂ hd₂
                · intro r hr hna hnu
                  have hemp := inv'.hcleared r hr hna hnu
                  have hsub3 : L₃ ⊆ L' :=
                    Subset.trans (afterMove_subset _ _)
                      (Subset.trans hL₂.1 (afterMove_subset _ _))
                  exact Finset.subset_empty.mp (hemp ▸ proj_mono hsub3)
              have hprol₃ := (ih L₃ Act U lbud₂ hL₃_card inv₃).2
              have hpot₃ : potProl W E M L₃ Act U lbud₂ + 1 ≤
                  potProl W E M L₁ Act U lbud₁ := by
                unfold potProl
                have hE_le : ((L₃ ∩ E).card : ℝ) ≤ ((L₁ ∩ E).card : ℝ) :=
                  Nat.cast_le.mpr (Finset.card_le_card
                    (Finset.inter_subset_inter_right
                      (Subset.trans (afterMove_subset _ _) hL₂.1)))
                have hsum_step : ∑ r ∈ Act, lbud₂ r + 1 ≤ ∑ r ∈ Act, lbud₁ r := by
                  have h1 := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
                  have h2 := sum_update_of_mem (lbud := lbud) (k' := k'') hr₀Act
                  dsimp only [lbud₁, lbud₂]
                  omega
                have hsum_stepR : ((∑ r ∈ Act, lbud₂ r : ℕ) : ℝ) + 1 ≤
                    ((∑ r ∈ Act, lbud₁ r : ℕ) : ℝ) := by exact_mod_cast hsum_step
                linarith
              exact Or.inr ⟨r₀ * m₂, hyL₂, Nat.floor (potProl W E M L₃ Act U lbud₂),
                floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot₃, hprol₃⟩
            · -- Subcase 1a: local cone `r₀` became empty! Fall through to `FreeShortener` on `L₂`!
              have hcone_emp : proj r₀ L₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcone_ne
              have inv₂ : LocalInv G N b R L₂ Act U lbud₁ := by
                refine ⟨hL₂_sub, inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
                · intro r hr
                  by_cases hreq : r = r₀
                  · subst hreq
                    rw [hcone_emp]
                    exact SWin.empty _ _
                  · simp only [lbud₁, Function.update_of_ne hreq]
                    have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                      hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                        (dvd_mul_right r₀ m₀))
                    have hrp := hRpos r (inv'.hAct_sub hr)
                    exact ((inv'.hact r hr).of_isSubDownset
                      (proj_afterMove_external hrp hndvd₁)).of_isSubDownset
                        (proj_isSubDownset hrp hL₂)
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact isSubDownset_trans (proj_isSubDownset hrp hL₂)
                    (isSubDownset_trans (proj_afterMove_external hrp hndvd₁) (inv'.hU_down r hr))
                · intro r hr
                  have hreq : r ≠ r₀ := fun h =>
                    Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
                  have hndvd₁ : ¬ r ∣ r₀ * m₀ := fun h =>
                    hreq (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                      (dvd_mul_right r₀ m₀))
                  have hrp := hRpos r (inv'.hU_sub hr)
                  exact root_dead_of_isSubDownset hrp hL₂
                    (root_dead_of_external hrp hndvd₁ (inv'.hU_dead r hr))
                · intro r hr hna hnu
                  have hemp := inv'.hcleared r hr hna hnu
                  exact Finset.subset_empty.mp
                    (hemp ▸ proj_mono (Subset.trans hL₂.1 (afterMove_subset _ _)))
              have hshort₂ := (ih L₂ Act U lbud₁ hL₂_card inv₂).1
              have hle_floor : Nat.floor (potShort W E M L₂ Act U lbud₁) ≤
                  Nat.floor (potProl W E M L₁ Act U lbud₁) :=
                Nat.floor_mono (le_trans (potShort_le_potProl hM _ _ _ _ _)
                  (potProl_mono_L hM hL₂.1))
              have hshort₂' := hshort₂.mono_k hle_floor
              by_cases hL₂ne : L₂.Nonempty
              · exact Or.inr (hshort₂'.elim_shortener hL₂ne)
              · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hL₂ne)
          -- Step potential from `L` to `L₁`
          have hpot₁ : potProl W E M L₁ Act U lbud₁ + 1 ≤ potProl W E M L Act U lbud := by
            unfold potProl
            have hE_le : ((L₁ ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hsum_step : ∑ r ∈ Act, lbud₁ r + 1 ≤ ∑ r ∈ Act, lbud r := by
              have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
              dsimp only [lbud₁]
              omega
            have hsum_stepR : ((∑ r ∈ Act, lbud₁ r : ℕ) : ℝ) + 1 ≤
                ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
            linarith
          exact ⟨Nat.floor (potProl W E M L₁ Act U lbud₁),
            floor_add_one_le (potProl_nonneg hM _ _ _ _ _) hpot₁, hsw_L₁⟩
        · -- `r₀ ∉ Act`: must be in `U` (since `m₀ ∈ proj r₀ L'` is nonempty!).
          have hr₀U : r₀ ∈ U := by
            by_contra hnotU
            exact Finset.notMem_empty m₀ (inv'.hcleared r₀ hr₀R hr₀Act hnotU ▸ hm₀)
          -- Activate `r₀`! `J r₀` gives `SWin (proj r₀ L') (.openP 2) (V (b+1) (N/r₀))`.
          have hsw_open2 : SWin (proj r₀ L') (.openP 2) (J r₀) :=
            (cert r₀ hr₀R).of_isSubDownset (inv'.hU_down r₀ hr₀U)
          obtain ⟨k', hk', hnext_open1⟩ := hsw_open2.elim_openP_succ hm₀
          have hnext_prol : SWin (afterMove (proj r₀ L') m₀) .prolonger k' :=
            hnext_open1.to_prolonger_of_openP_one
          let Lnext := afterMove L' (r₀ * m₀)
          let Act' := insert r₀ Act
          let U' := U.erase r₀
          let lbud' := Function.update lbud r₀ k'
          have hLnext_card : Lnext.card ≤ n := by
            have := card_afterMove_lt hxL'
            dsimp only [Lnext]
            omega
          have inv_next : LocalInv G N b R Lnext Act' U' lbud' := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              Finset.insert_subset hr₀R inv'.hAct_sub,
              Subset.trans (Finset.erase_subset _ _) inv'.hU_sub,
              ?_, ?_, ?_, ?_, ?_⟩
            · rw [Finset.disjoint_insert_left]
              exact ⟨Finset.notMem_erase r₀ U,
                Disjoint.mono_right (Finset.erase_subset _ _) inv'.hdisj⟩
            · intro r hr
              rcases Finset.mem_insert.mp hr with rfl | hrAct
              · simp only [lbud', Function.update_self]
                rwa [proj_afterMove_internal hr₀pos L' m₀]
              · have hne_r : r ≠ r₀ := fun h => hr₀Act (h ▸ hrAct)
                simp only [lbud', Function.update_of_ne hne_r]
                have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                  hne_r (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hrAct) hr₀R h
                    (dvd_mul_right r₀ m₀))
                exact (inv'.hact r hrAct).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hrAct)) hndvd)
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hrU)) hndvd)
                (inv'.hU_down r hrU)
            · intro r hr
              have hne_r : r ≠ r₀ := Finset.ne_of_mem_erase hr
              have hrU : r ∈ U := Finset.erase_subset _ _ hr
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hrU) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact root_dead_of_external (hRpos r (inv'.hU_sub hrU)) hndvd (inv'.hU_dead r hrU)
            · intro r hr hna hnu
              have hne_r : r ≠ r₀ := fun h => hna (h ▸ Finset.mem_insert_self r₀ Act)
              have hna' : r ∉ Act := fun h => hna (Finset.mem_insert_of_mem h)
              have hnu' : r ∉ U := fun h => hnu (Finset.mem_erase.mpr ⟨hne_r, h⟩)
              exact Finset.subset_empty.mp
                ((inv'.hcleared r hr hna' hnu') ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
          have hshort_next := (ih Lnext Act' U' lbud' hLnext_card inv_next).1
          -- Potential inequality: `potShort(Lnext, Act', U', lbud') + 1 ≤ potProl(L, Act, U, lbud)`
          have hpot : potShort W E M Lnext Act' U' lbud' + 1 ≤ potProl W E M L Act U lbud := by
            unfold potShort potProl
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : (U'.card : ℝ) ≤ (U.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
            have hsum_act : ∑ r ∈ Act', lbud' r = k' + ∑ r ∈ Act, lbud r :=
              sum_insert_update_of_notMem hr₀Act
            have hk'_bound : (k' : ℝ) + 1 ≤ M * ((W r₀ : ℕ) : ℝ) := by
              have h1 : (k' : ℝ) + 1 ≤ (J r₀ : ℝ) := by exact_mod_cast hk'
              exact le_trans h1 (hM_bound r₀ hr₀R)
            have hsum_U : ∑ r ∈ U', W r + W r₀ = ∑ r ∈ U, W r :=
              Finset.sum_erase_add U (fun r => W r) hr₀U
            have hsum_UR : ((∑ r ∈ U', W r : ℕ) : ℝ) + ((W r₀ : ℕ) : ℝ) =
                ((∑ r ∈ U, W r : ℕ) : ℝ) := by exact_mod_cast hsum_U
            have hq_le : ((W r₀ : ℕ) : ℝ) ≤ (maxW W U : ℝ) := Nat.cast_le.mpr (div_le_maxW hr₀U)
            have hM2 : 0 ≤ M / 2 := by positivity
            rw [hsum_act, Nat.cast_add]
            nlinarith
          exact ⟨Nat.floor (potShort W E M Lnext Act' U' lbud'),
            floor_add_one_le (potShort_nonneg hM _ _ _ _ _) hpot, hshort_next⟩
      · -- Case 3: `x ∈ E` (outside all root cones).
        push Not at hexR
        have hxE : x ∈ L' ∩ E :=
          Finset.mem_inter.mpr ⟨hxL', Finset.mem_filter.mpr ⟨inv'.hL_sub hxL', hexR⟩⟩
        let Lnext := afterMove L' x
        have hLnext_card : Lnext.card ≤ n := by
          have := card_afterMove_lt hxL'
          dsimp only [Lnext]
          omega
        have inv_next : LocalInv G N b R Lnext Act U lbud := by
          refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
            inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
          · intro r hr
            exact (inv'.hact r hr).of_isSubDownset
              (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) (hexR r (inv'.hAct_sub hr)))
          · intro r hr
            exact isSubDownset_trans
              (proj_afterMove_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr)))
              (inv'.hU_down r hr)
          · intro r hr
            exact root_dead_of_external (hRpos r (inv'.hU_sub hr)) (hexR r (inv'.hU_sub hr))
              (inv'.hU_dead r hr)
          · intro r hr hna hnu
            exact Finset.subset_empty.mp
              ((inv'.hcleared r hr hna hnu) ▸ proj_mono (afterMove_subset L' x))
        have hshort_next := (ih Lnext Act U lbud hLnext_card inv_next).1
        have hpot : potShort W E M Lnext Act U lbud + 1 ≤ potProl W E M L Act U lbud := by
          unfold potShort potProl
          have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
            exact notMem_afterMove_self L' x (Finset.mem_inter.mp (heq.symm ▸ hxE)).1
          have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
          have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
            exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
          have hmax0 : 0 ≤ (M / 2) * (maxW W U : ℝ) := by positivity
          linarith
        exact ⟨Nat.floor (potShort W E M Lnext Act U lbud),
          floor_add_one_le (potShort_nonneg hM _ _ _ _ _) hpot, hshort_next⟩

end OrderAudit.Weighted
end
