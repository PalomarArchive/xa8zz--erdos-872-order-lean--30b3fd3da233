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

public import Erdos872.Game
public import Erdos872.Robust

@[expose] public section

/-! The robust game bounds both ordinary move orders. -/

noncomputable section
namespace Erdos872.PartsIDisproof
open Filter Finset

lemma legalMoves_applyMove_eq_afterMove {n : ℕ} {p : Erdos872.GamePos n} {x : ℕ}
    (hx : x ∈ Erdos872.legalMoves p) :
    Erdos872.legalMoves (Erdos872.applyMove p x) = afterMove (Erdos872.legalMoves p) x := by
  ext y
  rw [Erdos872.mem_legalMoves, afterMove, Finset.mem_filter, Erdos872.mem_legalMoves]
  simp only [Erdos872.applyMove, Finset.mem_erase, Erdos872.IsPrimitive]
  have hx' := Erdos872.mem_legalMoves.mp hx
  have hxprim := hx'.2
  constructor
  · rintro ⟨⟨hyx, hypool⟩, hsub, hantichain⟩
    refine ⟨⟨hypool, ?_, ?_⟩, ?_, ?_⟩
    · intro a ha
      exact hsub (by
        rcases Finset.mem_insert.mp ha with rfl | hac
        · exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hac))
    · intro a ha b hb hab
      have ha' : a ∈ insert y (insert x p.claimed) := by
        rcases Finset.mem_insert.mp ha with rfl | hac
        · exact Finset.mem_insert_self a _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hac)
      have hb' : b ∈ insert y (insert x p.claimed) := by
        rcases Finset.mem_insert.mp hb with rfl | hbc
        · exact Finset.mem_insert_self b _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hbc)
      exact hantichain a ha' b hb' hab
    · exact hantichain y (Finset.mem_insert_self y _) x
        (Finset.mem_insert_of_mem (Finset.mem_insert_self x _)) hyx
    · exact hantichain x (Finset.mem_insert_of_mem (Finset.mem_insert_self x _)) y
        (Finset.mem_insert_self y _) (Ne.symm hyx)
  · rintro ⟨⟨hypool, hysub, hyanti⟩, hnyx, hnxy⟩
    have hyx : y ≠ x := fun h => hnyx (h ▸ dvd_refl x)
    refine ⟨⟨hyx, hypool⟩, ?_, ?_⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hysub (Finset.mem_insert_self a _)
      · exact hxprim.1 ha'
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · rcases Finset.mem_insert.mp hb' with rfl | hbc
          · exact hnyx
          · exact hyanti a (Finset.mem_insert_self a _) b (Finset.mem_insert_of_mem hbc) hab
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rcases Finset.mem_insert.mp ha' with rfl | hac
          · exact hnxy
          · exact hyanti a (Finset.mem_insert_of_mem hac) b (Finset.mem_insert_self b _) hab
        · exact hxprim.2 a ha' b hb' hab

lemma gameValueAux_le_of_SWin {n : ℕ} (fuel : ℕ) (turn : Bool) (p : Erdos872.GamePos n) (k : ℕ)
    (hdisj : Disjoint p.claimed p.pool)
    (hwin : SWin (Erdos872.legalMoves p) (if turn then .prolonger else .shortener) k) :
    Erdos872.gameValueAux fuel turn p ≤ p.claimed.card + k := by
  induction fuel generalizing turn p k with
  | zero =>
    simp only [Erdos872.gameValueAux]
    omega
  | succ fuel ih =>
    simp only [Erdos872.gameValueAux]
    split_ifs with hne hturn
    · subst hturn
      simp only [↓reduceIte] at hwin
      apply Finset.max'_le
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      obtain ⟨k', hk', hnext⟩ := hwin.elim_prolonger hx
      have hxpool : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
      have hxnotc : x ∉ p.claimed := Finset.disjoint_right.mp hdisj hxpool
      have hdisj' : Disjoint (Erdos872.applyMove p x).claimed (Erdos872.applyMove p x).pool := by
        simp only [Erdos872.applyMove, Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
        rintro a (rfl | ha) ⟨hne', hap⟩
        · exact hne' rfl
        · exact Finset.disjoint_left.mp hdisj ha hap
      have hrec := ih false (Erdos872.applyMove p x) k' hdisj'
        (by simpa [legalMoves_applyMove_eq_afterMove hx] using hnext)
      have hcard : (Erdos872.applyMove p x).claimed.card = p.claimed.card + 1 := by
        simp [Erdos872.applyMove, Finset.card_insert_of_notMem hxnotc]
      simp only [Bool.not_true]
      omega
    · have hfalse : turn = false := Bool.eq_false_iff.mpr hturn
      subst hfalse
      simp only [Bool.false_eq_true, ↓reduceIte] at hwin
      obtain ⟨x, hx, k', hk', hnext⟩ := hwin.elim_shortener hne
      have hmem : Erdos872.gameValueAux fuel true (Erdos872.applyMove p x) ∈
          (Erdos872.legalMoves p).image
            (fun y => Erdos872.gameValueAux fuel (!false) (Erdos872.applyMove p y)) :=
        Finset.mem_image.mpr ⟨x, hx, rfl⟩
      have hmin := Finset.min'_le _ _ hmem
      have hxpool : x ∈ p.pool := (Erdos872.mem_legalMoves.mp hx).1
      have hxnotc : x ∉ p.claimed := Finset.disjoint_right.mp hdisj hxpool
      have hdisj' : Disjoint (Erdos872.applyMove p x).claimed (Erdos872.applyMove p x).pool := by
        simp only [Erdos872.applyMove, Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
        rintro a (rfl | ha) ⟨hne', hap⟩
        · exact hne' rfl
        · exact Finset.disjoint_left.mp hdisj ha hap
      have hrec := ih true (Erdos872.applyMove p x) k' hdisj'
        (by simpa [legalMoves_applyMove_eq_afterMove hx] using hnext)
      have hcard : (Erdos872.applyMove p x).claimed.card = p.claimed.card + 1 := by
        simp [Erdos872.applyMove, Finset.card_insert_of_notMem hxnotc]
      omega
    · omega

/-- The original Erdős 872 game value `Erdos872.L n` is dominated by `V 1 n`. -/
lemma erdos872_L_le_V_one (n : ℕ) : Erdos872.L n ≤ V 1 n := by
  have hwin : SWin (Finset.Icc 1 n) (.openP 1) (V 1 n) := SWin_V (isSubDownset_refl _)
  by_cases hn : n < 2
  · have hemp : (Erdos872.startPos n).pool = ∅ := by
      simp [Erdos872.startPos]
      omega
    have hL0 : Erdos872.L n = 0 := by
      unfold Erdos872.L Erdos872.gameLength
      rw [hemp, Finset.card_empty]
      simp [Erdos872.gameValueAux, Erdos872.startPos]
    omega
  · push Not at hn
    have hcard_pos : 0 < (Erdos872.startPos n).pool.card := by
      simp only [Erdos872.startPos, Nat.card_Icc]
      omega
    obtain ⟨fuel, hfuel⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hcard_pos)
    unfold Erdos872.L Erdos872.gameLength
    rw [hfuel]
    simp only [Erdos872.gameValueAux]
    split_ifs with hne
    · apply Finset.max'_le
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
      have hxpool : x ∈ Finset.Icc 2 n := (Erdos872.mem_legalMoves.mp hx).1
      have hxIcc : x ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc] at hxpool ⊢
        omega
      obtain ⟨k', hk', hnext0⟩ := hwin.elim_openP_succ hxIcc
      have hnext : SWin (afterMove (Finset.Icc 1 n) x) .shortener k' :=
        hnext0.to_shortener_of_openP_zero
      have hlm_eq : Erdos872.legalMoves (Erdos872.applyMove (Erdos872.startPos n) x) =
          afterMove (Finset.Icc 1 n) x := by
        ext y
        rw [Erdos872.mem_legalMoves, afterMove, Finset.mem_filter]
        simp only [Erdos872.applyMove, Erdos872.startPos, Finset.mem_erase, Finset.mem_Icc,
          Erdos872.IsPrimitive]
        have hx2 : 2 ≤ x ∧ x ≤ n := Finset.mem_Icc.mp hxpool
        constructor
        · rintro ⟨⟨hyx, hy2, hyn⟩, _, hanti⟩
          refine ⟨⟨by omega, hyn⟩, ?_, ?_⟩
          · exact hanti y (Finset.mem_insert_self y _) x
              (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)) hyx
          · exact hanti x (Finset.mem_insert_of_mem (Finset.mem_singleton_self x)) y
              (Finset.mem_insert_self y _) (Ne.symm hyx)
        · rintro ⟨⟨hy1, hyn⟩, hnyx, hnxy⟩
          have hy2 : 2 ≤ y := by
            by_contra hy1'
            have : y = 1 := by omega
            subst this
            exact hnyx (one_dvd x)
          have hyx : y ≠ x := fun h => hnyx (h ▸ dvd_refl x)
          refine ⟨⟨hyx, hy2, hyn⟩, ?_, ?_⟩
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | hax
            · exact Finset.mem_Icc.mpr ⟨hy2, hyn⟩
            · rw [Finset.mem_singleton.mp hax]
              exact Finset.mem_Icc.mpr hx2
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | hax
            · rcases Finset.mem_insert.mp hb with rfl | hbx
              · exact absurd rfl hab
              · rw [Finset.mem_singleton.mp hbx]
                exact hnyx
            · have hax' := Finset.mem_singleton.mp hax
              subst hax'
              rcases Finset.mem_insert.mp hb with rfl | hbx
              · exact hnxy
              · have hbx' := Finset.mem_singleton.mp hbx
                subst hbx'
                exact absurd rfl hab
      have hdisj : Disjoint (Erdos872.applyMove (Erdos872.startPos n) x).claimed
          (Erdos872.applyMove (Erdos872.startPos n) x).pool := by
        simp [Erdos872.applyMove, Erdos872.startPos]
      have hrec := gameValueAux_le_of_SWin fuel false
        (Erdos872.applyMove (Erdos872.startPos n) x) k' hdisj
        (by simpa [hlm_eq] using hnext)
      have hcard1 : (Erdos872.applyMove (Erdos872.startPos n) x).claimed.card = 1 := by
        simp [Erdos872.applyMove, Erdos872.startPos]
      simp only [Bool.not_true]
      omega
    · simp [Erdos872.startPos]

end Erdos872.PartsIDisproof
end

namespace OrderAudit
open Erdos872 Erdos872.PartsIDisproof

/-- A first Shortener choice plus the following ordinary Prolonger choice
fit in two hypothetical opening selections of the robust Prolonger. -/
theorem shortFirst_le_V_two (n : ℕ) : shortFirst n ≤ V 2 n := by
  classical
  let p := startPos n
  suffices fuel_bound : ∀ fuel : ℕ, gameValueAux fuel false p ≤ V 2 n by
    exact fuel_bound _
  intro fuel
  cases fuel with
  | zero => simp [gameValueAux, p, startPos]
  | succ f =>
    by_cases hl : (legalMoves p).Nonempty
    · obtain ⟨x, hx⟩ := hl
      have hx2 := Finset.mem_Icc.mp (legal_start n ▸ hx)
      have hwin := SWin_V (b := 2) (isSubDownset_refl (Finset.Icc 1 n))
      obtain ⟨k, hk, hnext⟩ := hwin.elim_openP_succ
        (x := x) (Finset.mem_Icc.mpr ⟨by omega, hx2.2⟩)
      have he : legalMoves (applyMove p x) = afterMove (Finset.Icc 1 n) x := by
        rw [legalMoves_applyMove_eq_afterMove hx, show legalMoves p = Finset.Icc 2 n from legal_start n]
        ext y
        simp only [afterMove, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hy, hy'⟩, ha, hb⟩
          exact ⟨⟨by omega, hy'⟩, ha, hb⟩
        · rintro ⟨⟨hy, hy'⟩, ha, hb⟩
          have hn : y ≠ 1 := by rintro rfl; exact ha (one_dvd _)
          exact ⟨⟨by omega, hy'⟩, ha, hb⟩
      have hd : Disjoint (applyMove p x).claimed (applyMove p x).pool := by simp [p, applyMove, startPos]
      have hrec := gameValueAux_le_of_SWin f true (applyMove p x) k hd
        (by simpa [he] using hnext.to_prolonger_of_openP_one)
      have hc : (applyMove p x).claimed.card = 1 := by simp [p, applyMove, startPos]
      have hv : gameValueAux f true (applyMove p x) ≤ V 2 n := by omega
      let fallback := fun y => gameValueAux f true (applyMove p y)
      have hmin := Finset.min'_le ((legalMoves p).image fallback) (fallback x) (Finset.mem_image_of_mem _ hx)
      simpa [gameValueAux, show (legalMoves p).Nonempty from ⟨x,hx⟩, fallback] using (hmin.trans hv)
    · simp only [gameValueAux, dite_eq_right hl]
      exact Nat.zero_le _

end OrderAudit
