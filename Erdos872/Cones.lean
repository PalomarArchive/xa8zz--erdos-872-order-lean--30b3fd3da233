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

/-! Divisibility-minimal roots, legal subsets and quotient boards, adapted from Mira Leung. -/

noncomputable section
namespace Erdos872.PartsIDisproof
open Filter Finset

/-- Lemma 3.1: Two self-rough tags with a common multiple `≤ N` are comparable under
divisibility. -/
lemma selfRough_comparable_of_lcm_le {N s t : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hrough_s : ∀ p : ℕ, p.Prime → p ∣ s → N / s < p)
    (hrough_t : ∀ p : ℕ, p.Prime → p ∣ t → N / t < p)
    (hlcm : Nat.lcm s t ≤ N) :
    s ∣ t ∨ t ∣ s := by
  suffices h : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → b ≤ a →
      (∀ p : ℕ, p.Prime → p ∣ b → N / b < p) →
      Nat.lcm a b ≤ N → b ∣ a by
    rcases le_total t s with hts | hst
    · exact Or.inr (h s t hs ht hts hrough_t hlcm)
    · exact Or.inl (h t s ht hs hst hrough_s (by rwa [Nat.lcm_comm]))
  intro a b ha hb hba hrough_b hlab
  by_contra hndvd
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hnotle : ¬ b.factorization ≤ a.factorization := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hb0 ha0).mp hle)
  rw [Finsupp.le_def] at hnotle
  push Not at hnotle
  obtain ⟨p, hp_lt⟩ := hnotle
  have hp_pos : 0 < b.factorization p := lt_of_le_of_lt (Nat.zero_le _) hp_lt
  have hp_mem : p ∈ b.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr (Nat.ne_of_gt hp_pos)),
      Nat.dvd_of_factorization_pos (Nat.ne_of_gt hp_pos), hb0⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd_b : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
  have hlt_p : N / b < p := hrough_b p hp_prime hp_dvd_b
  have hdiv_le : N / a ≤ N / b := Nat.div_le_div_left hba hb
  have hNa_lt_p : N / a < p := lt_of_le_of_lt hdiv_le hlt_p
  have hN_lt_ap : N < a * p := by
    have h1 : N < a * (N / a + 1) := by
      have hmod : N % a < a := Nat.mod_lt N ha
      have hdm := Nat.div_add_mod N a
      nlinarith
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left a hNa_lt_p)
  have hap_dvd : a * p ∣ Nat.lcm a b := by
    have hap0 : a * p ≠ 0 := Nat.mul_ne_zero ha0 hp_prime.ne_zero
    have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha0 hb0
    rw [← Nat.factorization_le_iff_dvd hap0 hlcm0, Finsupp.le_def]
    intro q
    rw [Nat.factorization_mul ha0 hp_prime.ne_zero, Finsupp.add_apply,
      Nat.factorization_lcm ha0 hb0, Finsupp.sup_apply]
    by_cases hqp : q = p
    · subst hqp
      rw [hp_prime.factorization_self]
      exact le_trans (Nat.succ_le_of_lt hp_lt) (le_max_right _ _)
    · rw [hp_prime.factorization, Finsupp.single_eq_of_ne hqp, add_zero]
      exact le_max_left _ _
  have hap_le : a * p ≤ Nat.lcm a b :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha0 hb0)) hap_dvd
  omega

/-- The divisibility-minimal elements of a finite set of positive integers. -/
def minimalRoots (T : Finset ℕ) : Finset ℕ :=
  T.filter (fun t => ∀ s ∈ T, s ∣ t → s = t)

lemma minimalRoots_subset (T : Finset ℕ) : minimalRoots T ⊆ T :=
  Finset.filter_subset _ _

/-- Every element of a set of positive integers is divisible by some minimal element. -/
lemma exists_minimalRoot_dvd {T : Finset ℕ} (hpos : ∀ t ∈ T, 1 ≤ t) {t : ℕ} (ht : t ∈ T) :
    ∃ r ∈ minimalRoots T, r ∣ t := by
  induction t using Nat.strongRecOn with
  | ind n ih =>
    by_cases hmin : ∀ s ∈ T, s ∣ n → s = n
    · exact ⟨n, Finset.mem_filter.mpr ⟨ht, hmin⟩, dvd_refl n⟩
    · push Not at hmin
      obtain ⟨s, hsT, hsn, hsne⟩ := hmin
      have hnpos : 0 < n := hpos n ht
      have hslt : s < n := lt_of_le_of_ne (Nat.le_of_dvd hnpos hsn) hsne
      obtain ⟨r, hr, hrs⟩ := ih s hslt hsT
      exact ⟨r, hr, dvd_trans hrs hsn⟩

/-- Distinct minimal self-rough tags have `lcm > N`. -/
lemma minimalRoots_lcm_gt {N : ℕ} {T : Finset ℕ}
    (hT : ∀ t ∈ T, 1 ≤ t ∧ ∀ p : ℕ, p.Prime → p ∣ t → N / t < p)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ∈ minimalRoots T) (hr₂ : r₂ ∈ minimalRoots T) (hne : r₁ ≠ r₂) :
    N < Nat.lcm r₁ r₂ := by
  by_contra hle
  push Not at hle
  have hr₁T := minimalRoots_subset T hr₁
  have hr₂T := minimalRoots_subset T hr₂
  rcases selfRough_comparable_of_lcm_le (hT r₁ hr₁T).1 (hT r₂ hr₂T).1
      (hT r₁ hr₁T).2 (hT r₂ hr₂T).2 hle with h12 | h21
  · exact hne ((Finset.mem_filter.mp hr₂).2 r₁ hr₁T h12)
  · exact hne ((Finset.mem_filter.mp hr₁).2 r₂ hr₂T h21).symm

/-- Elements of distinct minimal root cones in `{1, ..., N}` are incomparable under
divisibility (and in particular disjoint). -/
lemma minimalRoots_cone_incomparable {N : ℕ} {R : Finset ℕ}
    (hlcm : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → N < Nat.lcm r₁ r₂)
    {r₁ r₂ x y : ℕ} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hne : r₁ ≠ r₂)
    (hx : r₁ ∣ x) (hy : r₂ ∣ y) (hyN : y ≤ N) (hy0 : 0 < y) :
    ¬ x ∣ y := by
  intro hxy
  have hdvd : Nat.lcm r₁ r₂ ∣ y := Nat.lcm_dvd (dvd_trans hx hxy) hy
  have hle : Nat.lcm r₁ r₂ ≤ y := Nat.le_of_dvd hy0 hdvd
  have hgt := hlcm r₁ hr₁ r₂ hr₂ hne
  omega

/-- The quotient cone `C_r = {x ∈ Icc 1 N | r ∣ x}` has cardinality `N / r`. -/
lemma card_cone_eq_div {N r : ℕ} (hr : 1 ≤ r) :
    ((Finset.Icc 1 N).filter (r ∣ ·)).card = N / r := by
  have heq : (Finset.Icc 1 N).filter (r ∣ ·) = (Finset.Icc 1 (N / r)).image (r * ·) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hxN⟩, ⟨m, rfl⟩⟩
      refine ⟨m, ⟨?_, ?_⟩, rfl⟩
      · by_contra hm
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      · exact (Nat.le_div_iff_mul_le hr).mpr (by linarith)
    · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right r m⟩
      · nlinarith
      · exact (Nat.le_div_iff_mul_le hr).mp hmN |> fun h => by linarith
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hr hab)]
  simp

/-! ## Sub-downsets, moves, and quotient cone projections -/

/-- `L'` is obtained from `L` by erasing a divisibility-upset of `L`. -/
def IsSubDownset (L' L : Finset ℕ) : Prop :=
  L' ⊆ L ∧ ∀ y ∈ L', ∀ x ∈ L, x ∣ y → x ∈ L'

lemma isSubDownset_refl (L : Finset ℕ) : IsSubDownset L L :=
  ⟨Subset.refl L, fun _ _ _ hx _ => hx⟩

lemma isSubDownset_trans {L₁ L₂ L₃ : Finset ℕ}
    (h12 : IsSubDownset L₁ L₂) (h23 : IsSubDownset L₂ L₃) :
    IsSubDownset L₁ L₃ :=
  ⟨Subset.trans h12.1 h23.1, fun y hy x hx hxy => h12.2 y hy x (h23.2 y (h12.1 hy) x hx hxy) hxy⟩

lemma isSubDownset_empty (L : Finset ℕ) : IsSubDownset ∅ L :=
  ⟨Finset.empty_subset L, fun _ hy => absurd hy (Finset.notMem_empty _)⟩

/-- Selecting `x` removes all elements comparable with `x` under divisibility. -/
def afterMove (L : Finset ℕ) (x : ℕ) : Finset ℕ :=
  L.filter (fun y => ¬ y ∣ x ∧ ¬ x ∣ y)

lemma afterMove_subset (L : Finset ℕ) (x : ℕ) : afterMove L x ⊆ L :=
  Finset.filter_subset _ _

lemma notMem_afterMove_self (L : Finset ℕ) (x : ℕ) : x ∉ afterMove L x := by
  simp [afterMove]

lemma card_afterMove_lt {L : Finset ℕ} {x : ℕ} (hx : x ∈ L) :
    (afterMove L x).card < L.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  exact ⟨afterMove_subset L x, fun heq => notMem_afterMove_self L x (heq.symm ▸ hx)⟩

/-- Quotient projection of `L` onto the cone of `r`: `m ∈ proj r L ↔ r * m ∈ L` (for `r ≥ 1`). -/
def proj (r : ℕ) (L : Finset ℕ) : Finset ℕ :=
  (L.filter (r ∣ ·)).image (· / r)

lemma mem_proj_iff {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {m : ℕ} :
    m ∈ proj r L ↔ r * m ∈ L := by
  simp only [proj, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hxL, ⟨k, rfl⟩⟩, rfl⟩
    rwa [Nat.mul_div_cancel_left k hr]
  · intro hrm
    exact ⟨r * m, ⟨hrm, dvd_mul_right r m⟩, Nat.mul_div_cancel_left m hr⟩

lemma proj_mono {r : ℕ} {L₁ L₂ : Finset ℕ} (h : L₁ ⊆ L₂) : proj r L₁ ⊆ proj r L₂ := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
  rw [Finset.mem_filter] at hx
  exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨h hx.1, hx.2⟩, rfl⟩

lemma proj_isSubDownset {r : ℕ} (hr : 1 ≤ r) {L' L : Finset ℕ} (h : IsSubDownset L' L) :
    IsSubDownset (proj r L') (proj r L) := by
  refine ⟨proj_mono h.1, ?_⟩
  intro m₂ hm₂ m₁ hm₁ hm12
  rw [mem_proj_iff hr] at hm₁ hm₂ ⊢
  exact h.2 (r * m₂) hm₂ (r * m₁) hm₁ (mul_dvd_mul_left r hm12)

/-- An external selection `x` (not divisible by `r`) acts on `proj r L` as an upset erasure! -/
lemma proj_afterMove_external {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {x : ℕ} (hndvd : ¬ r ∣ x) :
    IsSubDownset (proj r (afterMove L x)) (proj r L) := by
  refine ⟨proj_mono (afterMove_subset L x), ?_⟩
  intro m₂ hm₂ m₁ hm₁ hm12
  rw [mem_proj_iff hr] at hm₁ hm₂ ⊢
  rw [afterMove, Finset.mem_filter] at hm₂ ⊢
  refine ⟨hm₁, ?_, ?_⟩
  · intro h
    exact hndvd (dvd_trans (dvd_mul_right r m₁) h)
  · intro h
    exact hm₂.2.2 (dvd_trans h (mul_dvd_mul_left r hm12))

/-- An internal selection `r * m` acts on `proj r L` exactly as `afterMove (proj r L) m`. -/
lemma proj_afterMove_internal {r : ℕ} (hr : 1 ≤ r) (L : Finset ℕ) (m : ℕ) :
    proj r (afterMove L (r * m)) = afterMove (proj r L) m := by
  ext k
  simp only [mem_proj_iff hr, afterMove, Finset.mem_filter]
  have h1 : r * k ∣ r * m ↔ k ∣ m := mul_dvd_mul_iff_left (by omega)
  have h2 : r * m ∣ r * k ↔ m ∣ k := mul_dvd_mul_iff_left (by omega)
  rw [h1, h2]

/-- Selecting the root tag `r` clears its entire cone. -/
lemma proj_afterMove_root {r : ℕ} (hr : 1 ≤ r) (L : Finset ℕ) :
    proj r (afterMove L r) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [mem_proj_iff hr, afterMove, Finset.mem_filter] at hm
  exact hm.2.2 (dvd_mul_right r m)

/-- Unprocessed cone invariant: if `r ∉ L → proj r L = ∅`, this is preserved by upset
erasures and by external selections `x` with `¬ r ∣ x`. -/
lemma root_dead_of_isSubDownset {r : ℕ} (hr : 1 ≤ r) {L' L : Finset ℕ}
    (hsub : IsSubDownset L' L) (hinv : r ∉ L → proj r L = ∅) (hr' : r ∉ L') :
    proj r L' = ∅ := by
  by_cases hrL : r ∈ L
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [mem_proj_iff hr] at hm
    exact hr' (hsub.2 (r * m) hm r hrL (dvd_mul_right r m))
  · have h := hinv hrL
    exact Finset.subset_empty.mp (h ▸ proj_mono hsub.1)

lemma root_dead_of_external {r : ℕ} (hr : 1 ≤ r) {L : Finset ℕ} {x : ℕ}
    (hndvd : ¬ r ∣ x) (hinv : r ∉ L → proj r L = ∅) (hr' : r ∉ afterMove L x) :
    proj r (afterMove L x) = ∅ := by
  by_cases hrL : r ∈ L
  · rw [afterMove, Finset.mem_filter] at hr'
    have hxr : x ∣ r := by
      by_contra hnx
      exact hr' ⟨hrL, hndvd, hnx⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro m hm
    rw [mem_proj_iff hr, afterMove, Finset.mem_filter] at hm
    exact hm.2.2 (dvd_trans hxr (dvd_mul_right r m))
  · have h := hinv hrL
    exact Finset.subset_empty.mp (h ▸ proj_mono (afterMove_subset L x))

lemma proj_isSubDownset_Icc {N r : ℕ} (hr : 1 ≤ r) {D : Finset ℕ}
    (hD : IsSubDownset D (Finset.Icc 1 N)) :
    IsSubDownset (proj r D) (Finset.Icc 1 (N / r)) := by
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [mem_proj_iff hr] at hm
    have hrm := Finset.mem_Icc.mp (hD.1 hm)
    rw [Finset.mem_Icc]
    refine ⟨?_, (Nat.le_div_iff_mul_le hr).mpr (by linarith)⟩
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  · intro m₂ hm₂ m₁ hm₁ hm12
    rw [mem_proj_iff hr] at hm₂ ⊢
    rw [Finset.mem_Icc] at hm₁
    have hrm₁ : r * m₁ ∈ Finset.Icc 1 N := by
      rw [Finset.mem_Icc]
      refine ⟨by nlinarith, ?_⟩
      have := (Nat.le_div_iff_mul_le hr).mp hm₁.2
      linarith
    exact hD.2 (r * m₂) hm₂ (r * m₁) hrm₁ (mul_dvd_mul_left r hm12)

end Erdos872.PartsIDisproof
end
