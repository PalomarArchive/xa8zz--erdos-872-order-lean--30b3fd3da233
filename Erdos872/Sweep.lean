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

public import Erdos872.Local

@[expose] public section

/-! Specialization to full quotient boards, then the induction over opening selections. -/

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof

theorem sweep_post_opening {N b : ℕ} (hb : 1 ≤ b) {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r)
    (hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {W : ℕ → ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ r ∈ R, (V (b+1) (N/r) : ℝ) ≤ M * (W r : ℝ)) :
    let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
    ∀ n : ℕ, ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
      L.card ≤ n → PostInv N b R L Act U lbud →
      SWin L .shortener (Nat.floor (potShort W E M L Act U lbud)) ∧
      SWin L .prolonger (Nat.floor (potProl W E M L Act U lbud)) := by
  intro E n L Act U lbud hn inv
  let G := fun r => Finset.Icc 1 (N/r)
  have lift : LocalInv G N b R L Act U lbud :=
    ⟨inv.hL_sub, inv.hAct_sub, inv.hU_sub, inv.hdisj, inv.hact, inv.hU_down, inv.hU_dead, inv.hcleared⟩
  apply sweep_from_sources hRpos hRlcm hM (J := fun r => V (b+1) (N/r)) _ hM_bound _ _ _ _ _ hn lift
  intro r _
  exact (SWin_V (isSubDownset_refl (G r))).openP_of_le (by omega)

end OrderAudit.Weighted
end

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof Filter Finset
variable {N : ℕ} {M : ℝ} {W : ℕ → ℕ} {G : ℕ → Finset ℕ} {J : ℕ → ℕ}

/-- Induction on `rem ≤ b` handling Prolonger's opening phase. -/
lemma sweep_opening {N b : ℕ} (hb : 1 ≤ b) {R : Finset ℕ}
    (hRpos : ∀ r ∈ R, 1 ≤ r)
    (hRlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ r ∈ R, (V (b + 1) (N / r) : ℝ) ≤ M * ((W r : ℕ) : ℝ)) :
    let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
    ∀ rem : ℕ, rem ≤ b → ∀ L Act U : Finset ℕ, ∀ lbud : ℕ → ℕ,
      OpenInv N b rem R L Act U lbud →
      SWin L (.openP rem) (Nat.floor (potOpen W R E M L Act U lbud rem)) := by
  intro E rem
  have unique_root : ∀ {L' : Finset ℕ}, L' ⊆ Finset.Icc 1 N →
      ∀ {x r₁ r₂ : ℕ}, x ∈ L' → r₁ ∈ R → r₂ ∈ R → r₁ ∣ x → r₂ ∣ x → r₁ = r₂ := by
    intro L' hL' x r₁ r₂ hx hr₁ hr₂ h1 h2
    by_contra hne
    have hxIcc := Finset.mem_Icc.mp (hL' hx)
    exact minimalRoots_cone_incomparable hRlcm hr₁ hr₂ hne h1 h2 hxIcc.2 hxIcc.1 (dvd_refl x)
  induction rem with
  | zero =>
    intro _ L Act U lbud inv
    refine SWin.openP_zero (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    have hshort := (sweep_post_opening hb hRpos hRlcm hM hM_bound
      L'.card L' Act U lbud (le_refl _) inv'.toPostInv).1
    refine hshort.mono_k (Nat.floor_mono ?_)
    unfold potShort potOpen
    have hE_le : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hL'.1))
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ rem ih =>
    intro hremb L Act U lbud inv
    refine SWin.openP_succ (fun L' hL' => ?_)
    have inv' := inv.of_isSubDownset hRpos hL'
    refine ⟨?_, ?_⟩
    · -- Prolonger ends opening early -> enters `FreeShortener`.
      have hshort := (sweep_post_opening hb hRpos hRlcm hM hM_bound
        L'.card L' Act U lbud (le_refl _) inv'.toPostInv).1
      refine hshort.mono_k (Nat.floor_mono ?_)
      unfold potShort potOpen
      have hE_le : ((L' ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.inter_subset_inter_right hL'.1))
      have hrem0 : 0 ≤ (M / 2) * (((rem + 1 : ℕ) : ℝ) * (maxW W R : ℝ)) := by positivity
      linarith
    · -- Prolonger makes an opening selection `x ∈ L'`.
      intro x hxL'
      by_cases hexR : ∃ r ∈ R, r ∣ x
      · obtain ⟨r₀, hr₀R, hr₀x⟩ := hexR
        have hr₀pos : 1 ≤ r₀ := hRpos r₀ hr₀R
        obtain ⟨m₀, rfl⟩ := hr₀x
        have hm₀ : m₀ ∈ proj r₀ L' := (mem_proj_iff hr₀pos).mpr hxL'
        by_cases hr₀Act : r₀ ∈ Act
        · -- Selection inside already-active cone `r₀`.
          obtain ⟨k', hk', hnext_r₀⟩ := (inv'.hact r₀ hr₀Act).elim_openP_succ hm₀
          let Lnext := afterMove L' (r₀ * m₀)
          let lbud' := Function.update lbud r₀ k'
          have inv_next : OpenInv N b rem R Lnext Act U lbud' := by
            refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
              inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
            · intro r hr
              by_cases hreq : r = r₀
              · subst hreq
                simp only [lbud', Function.update_self]
                rwa [proj_afterMove_internal hr₀pos L' m₀]
              · simp only [lbud', Function.update_of_ne hreq]
                have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                  hreq (unique_root inv'.hL_sub hxL' (inv'.hAct_sub hr) hr₀R h
                    (dvd_mul_right r₀ m₀))
                exact ((inv'.hact r hr).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hr)) hndvd)).openP_pred
            · intro r hr
              have hne_r : r ≠ r₀ := fun h =>
                Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact isSubDownset_trans
                (proj_afterMove_external (hRpos r (inv'.hU_sub hr)) hndvd)
                (inv'.hU_down r hr)
            · intro r hr
              have hne_r : r ≠ r₀ := fun h =>
                Finset.disjoint_right.mp inv'.hdisj hr (h ▸ hr₀Act)
              have hndvd : ¬ r ∣ r₀ * m₀ := fun h =>
                hne_r (unique_root inv'.hL_sub hxL' (inv'.hU_sub hr) hr₀R h
                  (dvd_mul_right r₀ m₀))
              exact root_dead_of_external (hRpos r (inv'.hU_sub hr)) hndvd (inv'.hU_dead r hr)
            · intro r hr hna hnu
              exact Finset.subset_empty.mp
                ((inv'.hcleared r hr hna hnu) ▸ proj_mono (afterMove_subset L' (r₀ * m₀)))
          have hnext := ih (by omega) Lnext Act U lbud' inv_next
          have hpot : potOpen W R E M Lnext Act U lbud' rem + 1 ≤
              potOpen W R E M L Act U lbud (rem + 1) := by
            unfold potOpen
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hsum_step : ∑ r ∈ Act, lbud' r + 1 ≤ ∑ r ∈ Act, lbud r := by
              have := sum_update_of_mem (lbud := lbud) (k' := k') hr₀Act
              dsimp only [lbud']
              omega
            have hsum_stepR : ((∑ r ∈ Act, lbud' r : ℕ) : ℝ) + 1 ≤
                ((∑ r ∈ Act, lbud r : ℕ) : ℝ) := by exact_mod_cast hsum_step
            have hmax0 : 0 ≤ (M / 2) * (maxW W R : ℝ) := by positivity
            push_cast at hsum_stepR ⊢
            linarith
          exact ⟨Nat.floor (potOpen W R E M Lnext Act U lbud' rem),
            floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩
        · -- Selection activates an unprocessed cone `r₀ ∈ U`.
          have hr₀U : r₀ ∈ U := by
            by_contra hnotU
            exact Finset.notMem_empty m₀ (inv'.hcleared r₀ hr₀R hr₀Act hnotU ▸ hm₀)
          have hsw_open : SWin (proj r₀ L') (.openP (rem + 2)) (V (b + 1) (N / r₀)) :=
            (SWin_V (inv'.hU_down r₀ hr₀U)).openP_of_le (by omega)
          obtain ⟨k', hk', hnext_r₀⟩ := hsw_open.elim_openP_succ hm₀
          let Lnext := afterMove L' (r₀ * m₀)
          let Act' := insert r₀ Act
          let U' := U.erase r₀
          let lbud' := Function.update lbud r₀ k'
          have inv_next : OpenInv N b rem R Lnext Act' U' lbud' := by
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
                exact ((inv'.hact r hrAct).of_isSubDownset
                  (proj_afterMove_external (hRpos r (inv'.hAct_sub hrAct)) hndvd)).openP_pred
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
          have hnext := ih (by omega) Lnext Act' U' lbud' inv_next
          have hpot : potOpen W R E M Lnext Act' U' lbud' rem + 1 ≤
              potOpen W R E M L Act U lbud (rem + 1) := by
            unfold potOpen
            have hE_le : ((Lnext ∩ E).card : ℝ) ≤ ((L ∩ E).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card
                (Finset.inter_subset_inter_right (Subset.trans (afterMove_subset _ _) hL'.1)))
            have hUcard : (U'.card : ℝ) ≤ (U.card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))
            have hsum_act : ∑ r ∈ Act', lbud' r = k' + ∑ r ∈ Act, lbud r :=
              sum_insert_update_of_notMem hr₀Act
            have hk'_bound : (k' : ℝ) + 1 ≤ M * ((W r₀ : ℕ) : ℝ) := by
              have h1 : (k' : ℝ) + 1 ≤ (V (b + 1) (N / r₀) : ℝ) := by exact_mod_cast hk'
              exact le_trans h1 (hM_bound r₀ hr₀R)
            have hsum_U : ∑ r ∈ U', W r + W r₀ = ∑ r ∈ U, W r :=
              Finset.sum_erase_add U (fun r => W r) hr₀U
            have hsum_UR : ((∑ r ∈ U', W r : ℕ) : ℝ) + ((W r₀ : ℕ) : ℝ) =
                ((∑ r ∈ U, W r : ℕ) : ℝ) := by exact_mod_cast hsum_U
            have hq_le : ((W r₀ : ℕ) : ℝ) ≤ (maxW W R : ℝ) := Nat.cast_le.mpr (div_le_maxW hr₀R)
            have hM2 : 0 ≤ M / 2 := by positivity
            rw [hsum_act, Nat.cast_add]
            push_cast at hsum_UR ⊢
            nlinarith
          exact ⟨Nat.floor (potOpen W R E M Lnext Act' U' lbud' rem),
            floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩
      · -- Selection outside all root cones (`x ∈ E`).
        push Not at hexR
        have hxE : x ∈ L' ∩ E :=
          Finset.mem_inter.mpr ⟨hxL', Finset.mem_filter.mpr ⟨inv'.hL_sub hxL', hexR⟩⟩
        let Lnext := afterMove L' x
        have inv_next : OpenInv N b rem R Lnext Act U lbud := by
          refine ⟨Subset.trans (afterMove_subset _ _) inv'.hL_sub,
            inv'.hAct_sub, inv'.hU_sub, inv'.hdisj, ?_, ?_, ?_, ?_⟩
          · intro r hr
            exact ((inv'.hact r hr).of_isSubDownset
              (proj_afterMove_external (hRpos r (inv'.hAct_sub hr))
                (hexR r (inv'.hAct_sub hr)))).openP_pred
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
        have hnext := ih (by omega) Lnext Act U lbud inv_next
        have hpot : potOpen W R E M Lnext Act U lbud rem + 1 ≤
            potOpen W R E M L Act U lbud (rem + 1) := by
          unfold potOpen
          have hE_lt : (Lnext ∩ E).card < (L' ∩ E).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.inter_subset_inter_right (afterMove_subset _ _), fun heq => ?_⟩
            exact notMem_afterMove_self L' x (Finset.mem_inter.mp (heq.symm ▸ hxE)).1
          have hE_le' : (L' ∩ E).card ≤ (L ∩ E).card :=
            Finset.card_le_card (Finset.inter_subset_inter_right hL'.1)
          have hE_step : ((Lnext ∩ E).card : ℝ) + 1 ≤ ((L ∩ E).card : ℝ) := by
            exact_mod_cast (show (Lnext ∩ E).card + 1 ≤ (L ∩ E).card by omega)
          have hmax0 : 0 ≤ (M / 2) * (maxW W R : ℝ) := by positivity
          push_cast
          linarith
        exact ⟨Nat.floor (potOpen W R E M Lnext Act U lbud rem),
          floor_add_one_le (potOpen_nonneg hM _ _ _ _ _ _ _) hpot, hnext⟩

end OrderAudit.Weighted
end

/-! Finite robust-envelope bound for arbitrary noninteracting root cones. -/

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof

/-- Choose `W r = V (b+1) (N/r)` for an integer-valued exact sweep, then
dominate its sum and maximum by any real-valued analytic majorant. -/
theorem envelope {N b : ℕ} (hb : 1 ≤ b) (R : Finset ℕ) (W : ℕ → ℕ)
    (hRN : R ⊆ Finset.Icc 1 N)
    (hlcm : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → N < Nat.lcm r s)
    (hW : ∀ r ∈ R, V (b+1) (N/r) ≤ W r) :
    (V b N : ℝ) ≤ ((Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬r ∣ x)).card + (R.card : ℝ) +
      (1/2 : ℝ) * ((∑ r ∈ R, W r : ℕ) + (b : ℝ) * maxW W R) := by
  classical
  let E := (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)
  have hpos : ∀ r ∈ R, 1 ≤ r := fun _ hr => (Finset.mem_Icc.mp (hRN hr)).1
  unfold V
  obtain ⟨D, hD, hmax⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 N).powerset.filter (fun D => IsSubDownset D (Finset.Icc 1 N)))
    (show _ by exact ⟨Finset.Icc 1 N, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset_self _, isSubDownset_refl _⟩⟩) (fun D => robustVal D (.openP b))
  rw [hmax]
  have hdown := (Finset.mem_filter.mp hD).2
  have inv : OpenInv N b b R D ∅ R (fun _ => 0) := by
    refine ⟨hdown.1, Finset.empty_subset R, fun _ hx => hx, Finset.disjoint_empty_left R,
      fun _ h => absurd h (Finset.notMem_empty _),
      fun r hr => proj_isSubDownset_Icc (hpos r hr) hdown, ?_, fun r hr _ hnu => absurd hr hnu⟩
    intro r hr hrD
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [mem_proj_iff (hpos r hr)] at hm
    exact hrD (hdown.2 (r*m) hm r (hRN hr) (dvd_mul_right r m))
  have hsw := sweep_opening (W := W) hb hpos hlcm (M := 1) (by norm_num)
    (fun r hr => by simpa using (Nat.cast_le (α := ℝ)).mpr (hW r hr))
    b le_rfl D ∅ R (fun _ => 0) inv
  have hreal : (robustVal D (.openP b) : ℝ) ≤ potOpen W R E 1 D ∅ R (fun _ => 0) b :=
    (Nat.cast_le.mpr (robustVal_le_of_SWin hsw)).trans (Nat.floor_le (potOpen_nonneg (by norm_num) ..))
  have he : ((D ∩ E).card : ℝ) ≤ (E.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)
  change (robustVal D (.openP b) : ℝ) ≤ (E.card : ℝ) + (R.card : ℝ) + _
  simp only [potOpen, Finset.sum_empty, Nat.cast_zero, add_zero] at hreal
  linarith

end OrderAudit.Weighted
end
