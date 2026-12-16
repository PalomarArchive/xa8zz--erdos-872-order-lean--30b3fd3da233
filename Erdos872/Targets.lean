module

public import Erdos872.Comparison

@[expose] public section

namespace OrderAudit.Nested

variable {T V : Type*} [DecidableEq V]

def surviving (D : T → Finset V) (w : T → ℕ) (f : T) (x : V) (t : T) : ℕ :=
  if x ∈ D t then 0 else w t * 2 ^ (D t ∩ D f).card

private theorem empty_family_slots (E : Finset T) (D : T → Finset V) (w : T → ℕ)
    (hne : E.Nonempty) (h : ∀ t ∈ E, D t = ∅) :
    ∃ f ∈ E, ∀ x ∉ D f, ∑ t ∈ E, w t ≤ ∑ t ∈ E, surviving D w f x t := by
  obtain ⟨f, hf⟩ := hne
  refine ⟨f, hf, fun x _ => Finset.sum_le_sum fun t ht => ?_⟩
  simp [surviving, h t ht]

/-- Nested maximum-star selection, in denominator-free form. Capture doubles
the coefficient once per newly protected slot. Any star outside the selected
target may be erased, yet the whole surviving bank pays for the original. -/
theorem select (r : ℕ) (E : Finset T) (D : T → Finset V) (w : T → ℕ)
    (hne : E.Nonempty) (rank : ∀ t ∈ E, (D t).card ≤ r) :
    ∃ f ∈ E, ∀ x ∉ D f, ∑ t ∈ E, w t ≤ ∑ t ∈ E, surviving D w f x t := by
  classical
  induction r generalizing E D with
  | zero =>
    exact empty_family_slots E D w hne
      (fun t ht => Finset.card_eq_zero.mp (Nat.le_zero.mp (rank t ht)))
  | succ r ih =>
    let U := E.biUnion D
    by_cases hu : U.Nonempty
    · let star := fun x => ∑ t ∈ E, if x ∈ D t then w t else 0
      obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image U star hu
      obtain ⟨t, ht, hvt⟩ := Finset.mem_biUnion.mp hv
      let A := E.filter (v ∈ D ·)
      let B := E.filter (v ∉ D ·)
      let D' := fun t => (D t).erase v
      have hnA : A.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨ht, hvt⟩⟩
      have rk : ∀ t ∈ A, (D' t).card ≤ r := by
        intro t ht
        obtain ⟨hte, htv⟩ := Finset.mem_filter.mp ht
        have hr := rank t hte
        simp only [D', Finset.card_erase_of_mem htv]
        omega
      obtain ⟨f, hfA, hind⟩ := ih A D' hnA rk
      obtain ⟨hf, hvf⟩ := Finset.mem_filter.mp hfA
      refine ⟨f, hf, fun x hxf => ?_⟩
      have hxv : x ≠ v := fun h => hxf (h ▸ hvf)
      have hrecur := hind x (fun h => hxf (Finset.mem_erase.mp h).2)
      have hA : (∑ t ∈ A, surviving D w f x t) =
          2 * (∑ t ∈ A, surviving D' w f x t) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        have hvt := (Finset.mem_filter.mp ht).2
        have he : D' t ∩ D' f = (D t ∩ D f).erase v := by ext i; simp [D']; tauto
        have hc := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hvt, hvf⟩)
        rw [← he] at hc
        have hx' : x ∈ D' t ↔ x ∈ D t := by simp [D', hxv]
        simp only [surviving, hx']
        split_ifs
        · simp
        · rw [← hc, pow_succ]; ring
      have maxx : star x ≤ ∑ t ∈ A, w t := by
        have hsv : star v = ∑ t ∈ A, w t := by simp [star, A, Finset.sum_filter]
        rw [← hsv]
        by_cases hxU : x ∈ U
        · exact hmax x hxU
        · have hh : ∀ t ∈ E, x ∉ D t := fun t ht h => hxU (Finset.mem_biUnion.mpr ⟨t, ht, h⟩)
          have h0 : star x = 0 := Finset.sum_eq_zero fun t ht => by simp [hh t ht]
          simp [h0]
      have lostB : (∑ t ∈ B, if x ∈ D t then w t else 0) ≤ star x := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
      have hB : (∑ t ∈ B, w t) ≤ (∑ t ∈ B, if x ∈ D t then w t else 0) +
          ∑ t ∈ B, surviving D w f x t := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro t _
        by_cases h : x ∈ D t <;> simp [surviving, h, Nat.le_mul_of_pos_right]
      have partition (z : T → ℕ) : (∑ t ∈ A, z t) + (∑ t ∈ B, z t) = ∑ t ∈ E, z t := by
        exact Finset.sum_filter_add_sum_filter_not E (v ∈ D ·) z
      rw [← partition w, ← partition (surviving D w f x), hA]
      omega
    · apply empty_family_slots E D w hne
      intro t ht
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hu ⟨x, Finset.mem_biUnion.mpr ⟨t, ht, hx⟩⟩

end OrderAudit.Nested

/-! Strategy certificates for the imported official minimax definitions. -/

namespace OrderAudit

open Erdos872

/-- A Prolonger certificate. At a Prolonger node it suffices to select one
legal move; at a Shortener node *every* legal reply must preserve the
certificate. `goal` and `scale` allow denominator-free potential bounds. -/
theorem lower_of_certificate_from {n goal scale : ℕ} (s : GamePos n) (I : Bool → GamePos n → Prop)
    (init : I true s)
    (stop : ∀ turn p, I turn p → legalMoves p = ∅ → goal ≤ scale * p.claimed.card)
    (pick : ∀ p, I true p → (legalMoves p).Nonempty →
      ∃ f ∈ legalMoves p, I false (applyMove p f))
    (reply : ∀ p, I false p → ∀ x ∈ legalMoves p, I true (applyMove p x)) :
    goal ≤ scale * gameLength s := by
  classical
  suffices h : ∀ fuel turn (p : GamePos n), p.pool.card ≤ fuel → I turn p →
      goal ≤ scale * gameValueAux fuel turn p by
    exact h _ _ _ le_rfl init
  intro fuel
  induction fuel with
  | zero =>
    intro turn p hp hi
    apply stop turn p hi
    have hemp : p.pool = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [legalMoves, hemp]
  | succ fuel ih =>
    intro turn p hp hi
    have fuel' : ∀ x ∈ legalMoves p, (applyMove p x).pool.card ≤ fuel := by
      intro x hx
      have hx' := (mem_legalMoves.mp hx).1
      have hpos := Finset.card_pos.mpr ⟨x, hx'⟩
      simp only [applyMove, Finset.card_erase_of_mem hx']
      omega
    by_cases hne : (legalMoves p).Nonempty
    · cases turn with
      | false =>
        let f := fun x => gameValueAux fuel true (applyMove p x)
        have hm := Finset.min'_mem ((legalMoves p).image f) (hne.image f)
        obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hm
        have hrec := ih true _ (fuel' x hx) (reply p hi x hx)
        simpa [gameValueAux, hne, f, ← he] using hrec
      | true =>
        obtain ⟨x, hx, hnext⟩ := pick p hi hne
        let f := fun y => gameValueAux fuel false (applyMove p y)
        have hmem := Finset.mem_image_of_mem f hx
        have hmax := Finset.le_max' ((legalMoves p).image f) (f x) hmem
        have hrec := ih false _ (fuel' x hx) hnext
        simpa [gameValueAux, hne, f] using hrec.trans (Nat.mul_le_mul_left scale hmax)
    · simpa [gameValueAux, hne] using stop turn p hi (Finset.not_nonempty_iff_eq_empty.mp hne)

end OrderAudit

/-! The nested selector on the actual `Erdos872.gameValueAux` game tree. -/

namespace OrderAudit.TargetGame

open Erdos872

noncomputable section

def slots {n : ℕ} (p : GamePos n) (t : ℕ) : Finset ℕ :=
  (legalMoves p).filter fun x => x ≠ t ∧ (x ∣ t ∨ t ∣ x)

def bank {n : ℕ} (R : ℕ) (p : GamePos n) (t : ℕ) : ℕ := 2 ^ (R - (slots p t).card)

def Incomparable (E : Finset ℕ) : Prop := ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ¬ a ∣ b

private theorem legal_after {n x t : ℕ} {p : GamePos n} (h : x ∈ legalMoves p) :
    t ∈ legalMoves (applyMove p x) ↔ t ∈ legalMoves p ∧ ¬t ∣ x ∧ ¬x ∣ t := by
  rw [PartsIDisproof.legalMoves_applyMove_eq_afterMove h, PartsIDisproof.afterMove,
    Finset.mem_filter]

private theorem slots_after {n x t : ℕ} {p : GamePos n} (h : x ∈ legalMoves p) :
    slots (applyMove p x) t ⊆ slots p t \ slots p x := by
  intro y hy
  obtain ⟨hy', ht'⟩ := Finset.mem_filter.mp hy
  obtain ⟨hy0, hyx, hxy⟩ := (legal_after h).mp hy'
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hy0, ht'⟩, fun h =>
    (Finset.mem_filter.mp h).2.2.elim hyx hxy⟩

private theorem played {n : ℕ} {p : GamePos n} {x : ℕ}
    (disj : Disjoint p.claimed p.pool) (hx : x ∈ legalMoves p) :
    Disjoint (applyMove p x).claimed (applyMove p x).pool ∧
      (applyMove p x).claimed.card = p.claimed.card + 1 := by
  have hxc := Finset.disjoint_right.mp disj (mem_legalMoves.mp hx).1
  refine ⟨?_, by simp [applyMove, Finset.card_insert_of_notMem hxc]⟩
  simp only [applyMove, Finset.disjoint_left, Finset.mem_insert, Finset.mem_erase]
  rintro a (rfl | ha) ⟨hne, hp⟩
  · exact hne rfl
  · exact Finset.disjoint_left.mp disj ha hp

private theorem grow {n R t : ℕ} {p q : GamePos n} {S : Finset ℕ}
    (rank : (slots p t).card ≤ R) (sub : slots q t ⊆ slots p t \ S) :
    bank R p t * 2 ^ (slots p t ∩ S).card ≤ bank R q t := by
  unfold bank
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_sdiff_add_card_inter (slots p t) S
  omega

private theorem bounded {n R t : ℕ} {p : GamePos n} (S : Finset ℕ)
    (rank : (slots p t).card ≤ R) :
    bank R p t * 2 ^ (slots p t ∩ S).card ≤ 2^R := by
  unfold bank
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have h := Finset.card_le_card (Finset.inter_subset_left (s₁ := slots p t) (s₂ := S))
  omega

private theorem erase_cost (E : Finset ℕ) (w : ℕ → ℕ) (x b : ℕ)
    (cap : ∀ t ∈ E, w t ≤ b) :
    ∑ t ∈ E, w t ≤ b + ∑ t ∈ E.erase x, w t := by
  by_cases hx : x ∈ E
  · have h := Finset.sum_erase_add E w hx
    have h' := cap x hx
    omega
  · simp [Finset.erase_eq_of_notMem hx]

private def Ready {n : ℕ} (R K : ℕ) (p : GamePos n) : Prop :=
  Disjoint p.claimed p.pool ∧ ∃ E : Finset ℕ, E ⊆ legalMoves p ∧ Incomparable E ∧
    (∀ t ∈ E, (slots p t).card ≤ R) ∧ K ≤ 2^R*p.claimed.card + ∑ t ∈ E, bank R p t

private theorem ready_of_paid {n R K : ℕ} {p : GamePos n}
    (h : Disjoint p.claimed p.pool) (hk : K ≤ 2^R*p.claimed.card) : Ready R K p :=
  ⟨h, ∅, by simp, by simp [Incomparable], by simp, by simpa using hk⟩

private theorem stop_ready {n R K : ℕ} {p : GamePos n} (h : Ready R K p)
    (hempty : legalMoves p = ∅) : K ≤ 2^R*p.claimed.card := by
  obtain ⟨_, E, sub, _, _, h⟩ := h
  have he : E = ∅ := Finset.subset_empty.mp (hempty ▸ sub)
  simpa [he] using h

private theorem step_ready {n R K : ℕ} {p : GamePos n} (h : Ready R K p)
    (moves : (legalMoves p).Nonempty) :
    ∃ f ∈ legalMoves p,
      (legalMoves (applyMove p f) = ∅ → K ≤ 2^R*(applyMove p f).claimed.card) ∧
      ∀ x ∈ legalMoves (applyMove p f), Ready R K (applyMove (applyMove p f) x) := by
  classical
  obtain ⟨disj, E, legal, anti, rank, hk⟩ := h
  by_cases hne : E.Nonempty
  · obtain ⟨f, hf, select⟩ := Nested.select R E (slots p) (bank R p) hne rank
    have hfL := legal hf
    obtain ⟨dp, cp⟩ := played disj hfL
    have e1 : E.erase f ⊆ legalMoves (applyMove p f) := by
      intro t ht
      obtain ⟨hneq, he⟩ := Finset.mem_erase.mp ht
      exact (legal_after hfL).mpr ⟨legal he, anti t he f hf hneq, anti f hf t he hneq.symm⟩
    refine ⟨f, hfL, ?_, ?_⟩
    · intro he
      have hz : E.erase f = ∅ := Finset.subset_empty.mp (he ▸ e1)
      have h0 := erase_cost E (bank R p) f (2^R)
        (fun t _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      simp only [hz, Finset.sum_empty, Nat.add_zero] at h0
      rw [cp, Nat.mul_add, Nat.mul_one]
      omega
    · intro x hx
      let q := applyMove (applyMove p f) x
      obtain ⟨dq, cq⟩ := played dp hx
      obtain ⟨hx0, hxf, hfx⟩ := (legal_after hfL).mp hx
      have hxslot : x ∉ slots p f := fun hm => (Finset.mem_filter.mp hm).2.2.elim hxf hfx
      let z := Nested.surviving (slots p) (bank R p) f x
      let G := (E.erase f).erase x
      let F := G.filter (x ∉ slots p ·)
      have gsub : G ⊆ E := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have sub : F ⊆ E := (Finset.filter_subset _ _).trans gsub
      have legalF : F ⊆ legalMoves q := by
        intro t ht
        obtain ⟨hg, hxs⟩ := Finset.mem_filter.mp ht
        obtain ⟨htx, ht1⟩ := Finset.mem_erase.mp hg
        refine (legal_after hx).mpr ⟨e1 ht1, ?_, ?_⟩
        · exact fun h => hxs (Finset.mem_filter.mpr ⟨hx0, htx.symm, Or.inr h⟩)
        · exact fun h => hxs (Finset.mem_filter.mpr ⟨hx0, htx.symm, Or.inl h⟩)
      have subslots (t : ℕ) : slots q t ⊆ slots p t \ slots p f :=
        (slots_after hx).trans (Finset.sdiff_subset.trans (slots_after hfL))
      have qrank : ∀ t ∈ F, (slots q t).card ≤ R := fun t ht =>
        (Finset.card_le_card ((subslots t).trans Finset.sdiff_subset)).trans (rank t (sub ht))
      have zcap : ∀ t ∈ E, z t ≤ 2^R := by
        intro t ht
        unfold z Nested.surviving
        split_ifs
        · exact Nat.zero_le _
        · exact bounded _ (rank t ht)
      have sum0 := select x hxslot
      change (∑ t ∈ E, bank R p t) ≤ ∑ t ∈ E, z t at sum0
      have sum1 := erase_cost E z f (2^R) zcap
      have sum2 := erase_cost (E.erase f) z x (2^R)
        (fun t ht => zcap t (Finset.mem_erase.mp ht).2)
      change (∑ t ∈ E.erase f, z t) ≤ 2^R + ∑ t ∈ G, z t at sum2
      have sum3 : (∑ t ∈ G, z t) ≤ ∑ t ∈ F, bank R q t := by
        simp only [F, Finset.sum_filter]
        apply Finset.sum_le_sum
        intro t ht
        by_cases hs : x ∈ slots p t
        · simp [z, Nested.surviving, hs]
        · simpa [z, Nested.surviving, hs] using grow (rank t (gsub ht)) (subslots t)
      refine ⟨dq, F, legalF, fun a ha b hb => anti a (sub ha) b (sub hb), qrank, ?_⟩
      change K ≤ 2^R*(applyMove (applyMove p f) x).claimed.card + ∑ t ∈ F, bank R q t
      rw [cq, cp, Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
  · have hk' : K ≤ 2^R*p.claimed.card := by simpa [Finset.not_nonempty_iff_eq_empty.mp hne] using hk
    obtain ⟨f, hf⟩ := moves
    obtain ⟨dp, cp⟩ := played disj hf
    refine ⟨f, hf, fun _ => ?_, fun x hx => ?_⟩
    · exact hk'.trans (Nat.mul_le_mul_left _ (by omega))
    · obtain ⟨dq, cq⟩ := played dp hx
      apply ready_of_paid dq
      exact hk'.trans (Nat.mul_le_mul_left _ (by omega))

/-- Denominator-free minimax theorem for any incomparable family of initially
legal targets, using all genuine blockers rather than a prescribed heuristic. -/
theorem lower_from {n R : ℕ} (s : GamePos n) (disj : Disjoint s.claimed s.pool)
    (F : Finset ℕ) (hf : F ⊆ legalMoves s)
    (anti : Incomparable F) (rank : ∀ t ∈ F, (slots s t).card ≤ R) :
    2^R * s.claimed.card + ∑ t ∈ F, bank R s t ≤ 2^R * gameLength s := by
  let K := 2^R * s.claimed.card + ∑ t ∈ F, bank R s t
  let I := fun (b : Bool) (p : GamePos n) => if b then Ready R K p else
    (legalMoves p = ∅ → K ≤ 2^R*p.claimed.card) ∧ ∀ x ∈ legalMoves p, Ready R K (applyMove p x)
  apply lower_of_certificate_from s I
  · exact ⟨disj, F, hf, anti, rank, le_rfl⟩
  · intro turn p h he
    cases turn
    · exact h.1 he
    · exact stop_ready h he
  · exact fun _ h hl => step_ready h hl
  · exact fun _ h => h.2

theorem lower {n R : ℕ} (F : Finset ℕ) (hf : F ⊆ legalMoves (startPos n))
    (anti : Incomparable F) (rank : ∀ t ∈ F, (slots (startPos n) t).card ≤ R) :
    ∑ t ∈ F, bank R (startPos n) t ≤ 2^R * L n :=
  (Nat.le_add_left _ _).trans (lower_from (startPos n) (by simp [startPos]) F hf anti rank)

end

end OrderAudit.TargetGame
