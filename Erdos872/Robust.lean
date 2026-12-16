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

public import Erdos872.Cones

@[expose] public section

/-! Mira Leung’s robust minimax bound for Prolonger openings and adaptive erasures. -/

noncomputable section
namespace Erdos872.PartsIDisproof
open Filter Finset

/-- Phases of the robust game: Prolonger opening with `b` moves left, Shortener turn, or
regular Prolonger turn (with pass option). -/
inductive Phase where
  | openP (b : ℕ)
  | shortener
  | prolonger

/-- Phase tie-breaker for well-founded recursion: `0` for Shortener, `1` for Prolonger/opening. -/
def Phase.nonShort : Phase → ℕ
  | .shortener => 0
  | .prolonger => 1
  | .openP _ => 1

/-- `SWin L p k` holds when Shortener can guarantee at most `k` total selections from live
set `L` in phase `p`, against all adaptive upset erasures and Prolonger choices. -/
def SWin (L : Finset ℕ) (p : Phase) (k : ℕ) : Prop :=
  if L = ∅ then True
  else match p with
  | .openP 0 =>
      ∀ L', IsSubDownset L' L → SWin L' .shortener k
  | .openP (b + 1) =>
      ∀ L', IsSubDownset L' L →
        SWin L' .shortener k ∧
        ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) (.openP b) k'
  | .prolonger =>
      ∀ L', IsSubDownset L' L →
        SWin L' .shortener k ∧
        ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .shortener k'
  | .shortener =>
      ∀ L', IsSubDownset L' L →
        L' = ∅ ∨ ∃ x : {y // y ∈ L'}, ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x.1) .prolonger k'
termination_by 2 * L.card + p.nonShort
decreasing_by
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt ‹_ ∈ _›
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt ‹_ ∈ _›
    simp only [Phase.nonShort]
    omega
  · have h1 := Finset.card_le_card ‹IsSubDownset _ L›.1
    have h2 := card_afterMove_lt x.2
    simp only [Phase.nonShort]
    omega

lemma SWin.empty (p : Phase) (k : ℕ) : SWin ∅ p k := by
  rw [SWin.eq_def]
  simp

lemma SWin.openP_zero {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L → SWin L' .shortener k) :
    SWin L (.openP 0) k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

lemma SWin.openP_succ {L : Finset ℕ} {b k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      SWin L' .shortener k ∧
      ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) (.openP b) k') :
    SWin L (.openP (b + 1)) k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

lemma SWin.prolonger {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      SWin L' .shortener k ∧
      ∀ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .shortener k') :
    SWin L .prolonger k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    exact h

lemma SWin.shortener {L : Finset ℕ} {k : ℕ}
    (h : ∀ L', IsSubDownset L' L →
      L' = ∅ ∨ ∃ x ∈ L', ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L' x) .prolonger k') :
    SWin L .shortener k := by
  rw [SWin.eq_def]
  by_cases hL : L = ∅
  · simp [hL]
  · simp only [hL, ↓reduceIte]
    intro L' hL'
    rcases h L' hL' with rfl | ⟨x, hx, k', hk', hsw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, hx⟩, k', hk', hsw⟩

private lemma SWin.mono_k_shortener {L : Finset ℕ} {k₁ k₂ : ℕ}
    (h : SWin L .shortener k₁) (hle : k₁ ≤ k₂) :
    SWin L .shortener k₂ := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k₂
  · rw [SWin.eq_def] at h ⊢
    simp only [hL, ↓reduceIte] at h ⊢
    intro L' hL'
    rcases h L' hL' with rfl | ⟨x, k', hk', hsw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨x, k', le_trans hk' hle, hsw⟩

lemma SWin.mono_k {L : Finset ℕ} {p : Phase} {k₁ k₂ : ℕ} (h : SWin L p k₁) (hle : k₁ ≤ k₂) :
    SWin L p k₂ := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty p k₂
  · cases p with
    | shortener => exact h.mono_k_shortener hle
    | prolonger =>
      rw [SWin.eq_def] at h ⊢
      simp only [hL, ↓reduceIte] at h ⊢
      intro L' hL'
      refine ⟨(h L' hL').1.mono_k_shortener hle, fun x hx => ?_⟩
      obtain ⟨k', hk', hsw⟩ := (h L' hL').2 x hx
      exact ⟨k', le_trans hk' hle, hsw⟩
    | openP b =>
      cases b with
      | zero =>
        rw [SWin.eq_def] at h ⊢
        simp only [hL, ↓reduceIte] at h ⊢
        exact fun L' hL' => (h L' hL').mono_k_shortener hle
      | succ b =>
        rw [SWin.eq_def] at h ⊢
        simp only [hL, ↓reduceIte] at h ⊢
        intro L' hL'
        refine ⟨(h L' hL').1.mono_k_shortener hle, fun x hx => ?_⟩
        obtain ⟨k', hk', hsw⟩ := (h L' hL').2 x hx
        exact ⟨k', le_trans hk' hle, hsw⟩

lemma SWin.of_isSubDownset {L' L : Finset ℕ} {p : Phase} {k : ℕ}
    (h : SWin L p k) (hsub : IsSubDownset L' L) :
    SWin L' p k := by
  by_cases hL' : L' = ∅
  · subst hL'; exact SWin.empty p k
  · have hL : L ≠ ∅ := fun hemp => hL' (Finset.subset_empty.mp (hemp ▸ hsub.1))
    rw [SWin.eq_def] at h ⊢
    simp only [hL, hL', ↓reduceIte] at h ⊢
    cases p with
    | shortener => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
    | prolonger => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
    | openP b =>
      cases b with
      | zero => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)
      | succ b => exact fun L'' h'' => h L'' (isSubDownset_trans h'' hsub)

lemma SWin.to_shortener_of_openP_zero {L : Finset ℕ} {k : ℕ} (h : SWin L (.openP 0) k) :
    SWin L .shortener k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    exact h L (isSubDownset_refl L)

lemma SWin.to_shortener_of_prolonger {L : Finset ℕ} {k : ℕ} (h : SWin L .prolonger k) :
    SWin L .shortener k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .shortener k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    exact (h L (isSubDownset_refl L)).1

lemma SWin.to_prolonger_of_openP_one {L : Finset ℕ} {k : ℕ} (h : SWin L (.openP 1) k) :
    SWin L .prolonger k := by
  by_cases hL : L = ∅
  · subst hL; exact SWin.empty .prolonger k
  · rw [SWin.eq_def] at h
    simp only [hL, ↓reduceIte] at h
    refine SWin.prolonger (fun L' hL' => ⟨(h L' hL').1, fun x hx => ?_⟩)
    obtain ⟨k', hk', h0⟩ := (h L' hL').2 x hx
    exact ⟨k', hk', h0.to_shortener_of_openP_zero⟩

lemma SWin.openP_pred {L : Finset ℕ} {b k : ℕ} (h : SWin L (.openP (b + 1)) k) :
    SWin L (.openP b) k := by
  induction b generalizing L k with
  | zero =>
    by_cases hL : L = ∅
    · subst hL; exact SWin.empty (.openP 0) k
    · rw [SWin.eq_def] at h
      simp only [hL, ↓reduceIte] at h
      exact SWin.openP_zero (fun L' hL' => (h L' hL').1)
  | succ b ih =>
    by_cases hL : L = ∅
    · subst hL; exact SWin.empty (.openP (b + 1)) k
    · rw [SWin.eq_def] at h
      simp only [hL, ↓reduceIte] at h
      refine SWin.openP_succ (fun L' hL' => ⟨(h L' hL').1, fun x hx => ?_⟩)
      obtain ⟨k', hk', hnext⟩ := (h L' hL').2 x hx
      exact ⟨k', hk', ih hnext⟩

lemma SWin.openP_of_le {L : Finset ℕ} {b₁ b₂ k : ℕ} (hle : b₁ ≤ b₂)
    (h : SWin L (.openP b₂) k) : SWin L (.openP b₁) k := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih h.openP_pred

lemma SWin.elim_prolonger {L : Finset ℕ} {k : ℕ} (h : SWin L .prolonger k)
    {x : ℕ} (hx : x ∈ L) :
    ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) .shortener k' := by
  have hL : L ≠ ∅ := Finset.ne_empty_of_mem hx
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  exact (h L (isSubDownset_refl L)).2 x hx

lemma SWin.elim_openP_succ {L : Finset ℕ} {b k : ℕ} (h : SWin L (.openP (b + 1)) k)
    {x : ℕ} (hx : x ∈ L) :
    ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) (.openP b) k' := by
  have hL : L ≠ ∅ := Finset.ne_empty_of_mem hx
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  exact (h L (isSubDownset_refl L)).2 x hx

lemma SWin.elim_shortener {L : Finset ℕ} {k : ℕ} (h : SWin L .shortener k)
    (hne : L.Nonempty) :
    ∃ x ∈ L, ∃ k', k' + 1 ≤ k ∧ SWin (afterMove L x) .prolonger k' := by
  have hL : L ≠ ∅ := hne.ne_empty
  rw [SWin.eq_def] at h
  simp only [hL, ↓reduceIte] at h
  rcases h L (isSubDownset_refl L) with hemp | ⟨⟨x, hx⟩, k', hk', hsw⟩
  · exact absurd hemp hL
  · exact ⟨x, hx, k', hk', hsw⟩

/-- Trivial upper bound: Shortener always guarantees at most `L.card` selections. -/
lemma SWin_card (L : Finset ℕ) (p : Phase) : SWin L p L.card := by
  suffices h : ∀ n : ℕ, ∀ L : Finset ℕ, L.card ≤ n →
      SWin L .shortener L.card ∧ SWin L .prolonger L.card ∧ ∀ b, SWin L (.openP b) L.card by
    have := h L.card L (le_refl _)
    cases p with
    | shortener => exact this.1
    | prolonger => exact this.2.1
    | openP b => exact this.2.2 b
  intro n
  induction n with
  | zero =>
    intro L hL
    have hemp : L = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hL)
    subst hemp
    exact ⟨SWin.empty _ _, SWin.empty _ _, fun b => SWin.empty _ _⟩
  | succ n ih =>
    intro L hL
    have hshort : SWin L .shortener L.card := by
      refine SWin.shortener (fun L' hL' => ?_)
      by_cases hne : L'.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
        have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
        have hsmall : (afterMove L' x).card ≤ n := by omega
        exact Or.inr ⟨x, hx, (afterMove L' x).card, by omega, (ih _ hsmall).2.1⟩
      · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hne)
    have hshort_sub : ∀ L', IsSubDownset L' L → SWin L' .shortener L.card :=
      fun L' hL' => hshort.of_isSubDownset hL'
    have hprol : SWin L .prolonger L.card := by
      refine SWin.prolonger (fun L' hL' => ⟨hshort_sub L' hL', fun x hx => ?_⟩)
      have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
      have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
      have hsmall : (afterMove L' x).card ≤ n := by omega
      exact ⟨(afterMove L' x).card, by omega, (ih _ hsmall).1⟩
    have hopen : ∀ b, SWin L (.openP b) L.card := by
      intro b
      induction b with
      | zero => exact SWin.openP_zero hshort_sub
      | succ b _ =>
        refine SWin.openP_succ (fun L' hL' => ⟨hshort_sub L' hL', fun x hx => ?_⟩)
        have hlt : (afterMove L' x).card < L'.card := card_afterMove_lt hx
        have hle' : L'.card ≤ L.card := Finset.card_le_card hL'.1
        have hsmall : (afterMove L' x).card ≤ n := by omega
        exact ⟨(afterMove L' x).card, by omega, (ih _ hsmall).2.2 b⟩
    exact ⟨hshort, hprol, hopen⟩

/-- Exact minimax value of the robust game from `(L, p)`. -/
noncomputable def robustVal (L : Finset ℕ) (p : Phase) : ℕ :=
  sInf {k : ℕ | SWin L p k}

lemma SWin_robustVal (L : Finset ℕ) (p : Phase) : SWin L p (robustVal L p) :=
  Nat.sInf_mem (s := {k : ℕ | SWin L p k}) ⟨L.card, SWin_card L p⟩

lemma robustVal_le_of_SWin {L : Finset ℕ} {p : Phase} {k : ℕ} (h : SWin L p k) :
    robustVal L p ≤ k :=
  Nat.sInf_le h

lemma robustVal_le_card (L : Finset ℕ) (p : Phase) : robustVal L p ≤ L.card :=
  robustVal_le_of_SWin (SWin_card L p)

/-- `V b N` is the maximum robust game value over all divisibility downsets `D ⊆ {1, ..., N}`
with at most `b` opening Prolonger moves. -/
noncomputable def V (b N : ℕ) : ℕ :=
  open scoped Classical in
  ((Finset.Icc 1 N).powerset.filter (fun D => IsSubDownset D (Finset.Icc 1 N))).sup
    (fun D => robustVal D (.openP b))

lemma robustVal_le_V {b N : ℕ} {D : Finset ℕ} (hD : IsSubDownset D (Finset.Icc 1 N)) :
    robustVal D (.openP b) ≤ V b N := by
  classical
  unfold V
  exact Finset.le_sup (f := fun D => robustVal D (.openP b))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hD.1, hD⟩)

lemma SWin_V {b N : ℕ} {D : Finset ℕ} (hD : IsSubDownset D (Finset.Icc 1 N)) :
    SWin D (.openP b) (V b N) :=
  (SWin_robustVal D (.openP b)).mono_k (robustVal_le_V hD)

lemma V_le_N (b N : ℕ) : V b N ≤ N := by
  classical
  unfold V
  apply Finset.sup_le
  intro D hD
  have hsub : D ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  calc
    robustVal D (.openP b) ≤ D.card := robustVal_le_card D (.openP b)
    _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

end Erdos872.PartsIDisproof
end
