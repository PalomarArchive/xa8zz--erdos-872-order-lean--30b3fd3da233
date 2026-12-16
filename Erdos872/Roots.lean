module

public import Erdos872.Sweep
public import Erdos872.Comparison

@[expose] public section

/-! Simultaneous induction in the board size for genuinely nonlinear rates. -/

noncomputable section
namespace OrderAudit.Weighted
open Erdos872 Erdos872.PartsIDisproof

def outside (N : ℕ) (R : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x)).card

/-- Purely arithmetic input: no game value or strategy occurs here. A board
is trivial, or it has a smaller-quotient cover paying this exact recurrence. -/
def Budget (rate : ℕ → ℕ → ℝ) : Prop :=
  ∀ N b : ℕ, 1 ≤ b → (N : ℝ) ≤ rate b N ∨ ∃ (R : Finset ℕ) (m : ℝ),
    R ⊆ Finset.Icc 1 N ∧ (∀ r ∈ R, ∀ s ∈ R, r ≠ s → N < Nat.lcm r s) ∧
    (∀ r ∈ R, N/r < N ∧ rate (b+1) (N/r) ≤ m) ∧ 0 ≤ m ∧
    (outside N R : ℝ) + R.card +
      (1/2 : ℝ) * ((∑ r ∈ R, rate (b+1) (N/r)) + b*m) ≤ rate b N

theorem V_le_of_budget {rate : ℕ → ℕ → ℝ} (budget : Budget rate)
    (N b : ℕ) (hb : 1 ≤ b) : (V b N : ℝ) ≤ rate b N := by
  classical
  induction N using Nat.strong_induction_on generalizing b with
  | ind N ih =>
    rcases budget N b hb with trivial | ⟨R, m, hRN, hsep, hsmall, hm, pay⟩
    · exact (Nat.cast_le.mpr (V_le_N b N)).trans trivial
    · let W := fun r => V (b+1) (N/r)
      have localBound (r : ℕ) (hr : r ∈ R) : (W r : ℝ) ≤ rate (b+1) (N/r) :=
        ih _ (hsmall r hr).1 _ (by omega)
      have hsum : ((∑ r ∈ R, W r : ℕ) : ℝ) ≤ ∑ r ∈ R, rate (b+1) (N/r) := by
        push_cast
        exact Finset.sum_le_sum localBound
      have hmax : (maxW W R : ℝ) ≤ m := by
        by_cases hn : R.Nonempty
        · obtain ⟨r, hr, he⟩ := Finset.exists_mem_eq_sup R hn W
          change ((R.sup W : ℕ) : ℝ) ≤ m
          rw [he]
          exact (localBound r hr).trans (hsmall r hr).2
        · simp [maxW, Finset.not_nonempty_iff_eq_empty.mp hn, hm]
      have hbmax := mul_le_mul_of_nonneg_left hmax (show (0 : ℝ) ≤ b by positivity)
      have henv := envelope hb R W hRN hsep (fun _ _ => le_rfl)
      change (V b N : ℝ) ≤ (outside N R : ℝ) + (R.card : ℝ) +
        (1/2 : ℝ) * (((∑ r ∈ R, W r : ℕ) : ℝ) + b*maxW W R) at henv
      linarith

theorem L_le_of_budget {rate : ℕ → ℕ → ℝ} (budget : Budget rate) (N : ℕ) :
    (L N : ℝ) ≤ rate 1 N :=
  (Nat.cast_le.mpr (erdos872_L_le_V_one N)).trans (V_le_of_budget budget N 1 le_rfl)

end OrderAudit.Weighted
end

namespace OrderAudit

/-- The exact floor inequality in the Schinzel--Szekeres cutoff dilation. -/
theorem dilation {N A X H : ℕ} (R : Finset ℕ) (hr : ∀ r ∈ R, 0 < r)
    (hx : A*X ≤ N) (partition : H + ∑ r ∈ R, X/r = X) :
    N - ∑ r ∈ R, N/r ≤ N-A*X + A*H := by
  have h : A * (∑ r ∈ R, X/r) ≤ ∑ r ∈ R, N/r := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hR
    apply (Nat.le_div_iff_mul_le (hr r hR)).mpr
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left A (Nat.div_mul_le_self X r)).trans hx
  have hp := congrArg (A * ·) partition
  simp only [Nat.mul_add] at hp
  omega

end OrderAudit

/-! The actual minimal self-rough roots, disjoint quotient cones, and exact
finite dilation, with no prime-distribution hypothesis. -/

noncomputable section
namespace OrderAudit.Roots
open Erdos872.PartsIDisproof

def tags (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter (fun r => ∀ p ∈ r.primeFactors, N/r < p)

def roots (N : ℕ) : Finset ℕ := minimalRoots (tags N)

theorem tag_facts {N r : ℕ} (hr : r ∈ tags N) :
    2 ≤ r ∧ r ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ r → N/r < p := by
  obtain ⟨h, ht⟩ := Finset.mem_filter.mp hr
  obtain ⟨h2, hn⟩ := Finset.mem_Icc.mp h
  exact ⟨h2, hn, fun p hp hd => ht p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)⟩

theorem separated (N : ℕ) : ∀ r ∈ roots N, ∀ s ∈ roots N, r ≠ s → N < Nat.lcm r s :=
  fun _ hr _ hs hne => minimalRoots_lcm_gt
    (fun t ht => ⟨by have := (tag_facts ht).1; omega, (tag_facts ht).2.2⟩) hr hs hne

theorem geometry (N : ℕ) : roots N ⊆ Finset.Icc 1 N ∧
    (∀ r ∈ roots N, ∀ s ∈ roots N, r ≠ s → N < Nat.lcm r s) ∧
    (∀ r ∈ roots N, N/r < N) := by
  refine ⟨fun r hr => ?_, separated N, fun r hr => ?_⟩
  · obtain ⟨h2, hn, _⟩ := tag_facts (minimalRoots_subset _ hr)
    exact Finset.mem_Icc.mpr ⟨by omega, hn⟩
  · obtain ⟨h2, hn, _⟩ := tag_facts (minimalRoots_subset _ hr)
    exact Nat.div_lt_self (by omega) (by omega)

theorem quotient_le_sqrt {N r : ℕ} (hr : r ∈ roots N) : N/r ≤ Nat.sqrt N := by
  obtain ⟨h2, hn, ht⟩ := tag_facts (minimalRoots_subset _ hr)
  obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  have hq := (ht p hp hpr).le.trans (Nat.le_of_dvd (by omega) hpr)
  exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left (N/r) hq).trans (Nat.div_mul_le_self N r))

theorem partition {N : ℕ} (R : Finset ℕ) (hpos : ∀ r ∈ R, 1 ≤ r)
    (sep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → N < Nat.lcm r s) :
    Weighted.outside N R + ∑ r ∈ R, N/r = N := by
  let I := Finset.Icc 1 N
  let cones := fun r => I.filter (r ∣ ·)
  have hd : Set.PairwiseDisjoint (R : Set ℕ) cones := by
    intro r hr s hs hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hxI, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp hxI
    exact minimalRoots_cone_incomparable sep hr hs hne hx' (Finset.mem_filter.mp hy).2
      hxN hx1 (dvd_refl x)
  have hcard : (R.biUnion cones).card = ∑ r ∈ R, N/r := by
    rw [Finset.card_biUnion hd]
    exact Finset.sum_congr rfl fun r hr => card_cone_eq_div (hpos r hr)
  have hs : R.biUnion cones ⊆ I := by
    intro x hx
    obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp h).1
  have hcomp : I.filter (fun x => ∀ r ∈ R, ¬r ∣ x) = I \ R.biUnion cones := by
    ext x
    simp [cones]
    tauto
  change (I.filter (fun x => ∀ r ∈ R, ¬r ∣ x)).card + _ = N
  rw [hcomp, ← hcard, Finset.card_sdiff_add_card_eq_card hs]
  simp [I]

/-- Exact finite version of the CDF dilation,
stated for the actual roots and counting all small-quotient points. -/
theorem cutoff (N A : ℕ) :
    ((Finset.Icc 1 N).filter (fun x => ∀ r ∈ roots N, r ∣ x → N/r < A)).card
      ≤ N-A*(N/A) + A*Weighted.outside (N/A) (roots N) := by
  let X := N/A
  let R := (roots N).filter (· ≤ X)
  have hXR : X ≤ N := Nat.div_le_self _ _
  have hAX : A*X ≤ N := by simpa [X, Nat.mul_comm] using Nat.div_mul_le_self N A
  have sub : R ⊆ roots N := Finset.filter_subset _ _
  have hpos : ∀ r ∈ R, 1 ≤ r := fun r hr =>
    (Finset.mem_Icc.mp ((geometry N).1 (sub hr))).1
  have sep : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → N < Nat.lcm r s :=
    fun _ hr _ hs => separated N _ (sub hr) _ (sub hs)
  have pN := partition R hpos sep
  have pX := partition R hpos (fun r hr s hs hne => hXR.trans_lt (sep r hr s hs hne))
  have hsame : Weighted.outside X R = Weighted.outside X (roots N) := by
    unfold Weighted.outside
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun r hr hd => h r (Finset.mem_filter.mpr
        ⟨hr, (Nat.le_of_dvd hx.1 hd).trans hx.2⟩) hd⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun r hr => h r (sub hr)⟩
  have hlow : (Finset.Icc 1 N).filter (fun x => ∀ r ∈ roots N, r ∣ x → N/r < A)
      ⊆ (Finset.Icc 1 N).filter (fun x => ∀ r ∈ R, ¬ r ∣ x) := by
    intro x hx
    obtain ⟨hxN, hh⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hxN, fun r hr hd => ?_⟩
    have hqr := hh r (sub hr) hd
    have hrX := (Finset.mem_filter.mp hr).2
    have hbig := (Nat.le_div_iff_mul_le (hpos r hr)).mpr ((Nat.mul_le_mul_left A hrX).trans hAX)
    omega
  have h1 := Finset.card_le_card hlow
  change _ ≤ Weighted.outside N R at h1
  have h2 := OrderAudit.dilation R hpos hAX pX
  rw [hsame] at h2
  change _ ≤ N-A*X + A*Weighted.outside X (roots N)
  omega

end OrderAudit.Roots
end
