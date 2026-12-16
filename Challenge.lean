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

/-!
# Quantitative bounds for the primitive-set game of Erdős Problem 872

The two players build a single set until no legal move remains. Its final size
is the score. Prolonger maximizes it and Shortener minimizes it. The definitions
through `L` are those of Formal Conjectures. Only the first turn changes in
`shortFirst`. All logarithms are natural. Each `∀ᶠ` means “for every sufficiently
large natural number”; its threshold may depend on the preceding parameters.

These are statement templates for Comparator. The proofs in `Solution` do not
import this file.
-/

namespace Erdos872

noncomputable section

/-- A primitive subset of $\{2, \dots, n\}$ is a set in which no element divides another.
The quantified divisibility condition is one-sided because the variables range over all ordered
pairs of distinct elements. -/
def IsPrimitive (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 2 n ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ a ∣ b

/- The two-player primitive-set saturation game on `{2, ..., n}`.

A position records the already claimed set and the unclaimed pool. A legal move chooses `x` from
the pool such that adding `x` keeps the claimed set primitive. The next position inserts `x` into
the claimed set and erases `x` from the pool. Elements that have become illegal are left in the
pool, but `legalMoves` filters them out at the next turn. Thus the game ends exactly when no
unclaimed element can be legally added, and the pool cardinality strictly decreases after every
played move.
-/

/-- A game position consists of the already claimed set and the still unclaimed pool. -/
structure GamePos (n : ℕ) where
  claimed : Finset ℕ
  pool : Finset ℕ

/-- The legal moves from a position: unclaimed elements whose insertion preserves primitiveness. -/
def legalMoves {n : ℕ} (p : GamePos n) : Finset ℕ :=
  open scoped Classical in
  p.pool.filter fun x => IsPrimitive n (insert x p.claimed)

/-- Apply a move by claiming `x` and removing it from the unclaimed pool.

This function is intentionally total: if `x` is not legal, it still returns the formal position
obtained by inserting and erasing `x`. The minimax recursion below only calls it for
`x ∈ legalMoves p`. -/
def applyMove {n : ℕ} (p : GamePos n) (x : ℕ) : GamePos n where
  claimed := insert x p.claimed
  pool := p.pool.erase x

/-- The empty starting position on $\{2, \dots, n\}$. -/
def startPos (n : ℕ) : GamePos n where
  claimed := ∅
  pool := Finset.Icc 2 n

/-- Auxiliary finite minimax recursion with an explicit fuel bound.

At a Prolonger turn (`turn = true`) the recursion takes the maximum over legal moves; at a
Shortener turn (`turn = false`) it takes the minimum. If there are no legal moves, or the fuel is
exhausted, it returns the current final size `p.claimed.card`. Starting with fuel `p.pool.card` is
sufficient because every played move erases the chosen pool element. -/
def gameValueAux {n : ℕ} : ℕ → Bool → GamePos n → ℕ
  | 0, _turn, p => p.claimed.card
  | fuel + 1, turn, p =>
      let moves := legalMoves p
      let f := fun x => gameValueAux fuel (!turn) (applyMove p x)
      let vals := moves.image f
      if h : moves.Nonempty then
        let hvals : vals.Nonempty := h.image f
        if turn then vals.max' hvals else vals.min' hvals
      else
        p.claimed.card

/-- The minimax value of the primitive-set saturation game from `p`, with Prolonger to move.

This is a genuine game-value definition rather than an uninterpreted placeholder. It unfolds the
finite game tree up to `p.pool.card` moves; at each node Prolonger maximizes and Shortener
minimizes the eventual terminal cardinality. -/
def gameLength {n : ℕ} : GamePos n → ℕ := fun p =>
  gameValueAux p.pool.card true p

/-- The Erdős primitive-set game length on $\{2, \dots, n\}$. -/
def L (n : ℕ) : ℕ := gameLength (startPos n)

end

end Erdos872

namespace OrderAudit
open Erdos872

/-- The same game with Shortener choosing the first move. -/
noncomputable def shortFirst (n : ℕ) :=
  gameValueAux (startPos n).pool.card false (startPos n)

end OrderAudit

open Filter Finset Real

namespace Erdos872

/-- One constant bounds both move orders with logarithmic exponent `1/5000`, even on empty boards. -/
theorem both_log_bound :
    ∃ C : ℝ, ∀ n : ℕ, max (L n : ℝ) (OrderAudit.shortFirst n : ℝ) ≤
      C * n / (1 + Real.log n) ^ (1/5000 : ℝ) := by
  sorry

/-- For all sufficiently large `n`, the smaller exponent `1/10000` allows constant one. -/
theorem both_log_power :
    ∀ᶠ n : ℕ in atTop, max (L n : ℝ) (OrderAudit.shortFirst n : ℝ) ≤
      (n : ℝ) / (Real.log n) ^ (1/10000 : ℝ) := by
  sorry

/-- The eventual upper bound for the Prolonger-first game alone. -/
theorem L_log_power :
    ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤ (n : ℝ) / (Real.log n) ^ (1/10000 : ℝ) := by
  sorry

/-- Part (i): there is no eventual lower bound of positive linear order. -/
theorem not_eventually_linear :
    ¬ ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≥ ε * n := by
  sorry

/-- Part (ii): the proposed family of eventual lower bounds approaching `n/2` fails. -/
theorem not_eventually_half :
    ¬ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≥ (1 - ε) * n / 2 := by
  sorry

end Erdos872

namespace OrderAudit
open Erdos872

/-- Each upper-half target contributes two to the power minus its number of proper divisors above one. -/
theorem upper_half_real (n : ℕ) (hn : 2 ≤ n) :
    (∑ t ∈ Ioc (n / 2) n, (2 : ℝ) ^ (-((t.divisors.card : ℤ) - 2))) ≤ (L n : ℝ) := by
  sorry

/-- Shortener first: count one move, then upper-half targets not divisible by some prime `p ≤ n`. -/
theorem shortFirst_sum {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      1 + ∑ t ∈ (Ioc (n / 2) n).filter (fun t => ¬p ∣ t),
        (1/2 : ℚ) ^ (t.divisors.card - 2) ≤ (shortFirst n : ℚ) := by
  sorry

/-- An eventual lower bound with a growing exponent of `H = log (log n)` for Prolonger first. -/
theorem growing_rank_lower :
    ∀ᶠ n : ℕ in atTop, let H := log (log n)
      (n : ℝ) * exp (log H * (log (log H) / log 2 - 10)) / log n ≤ (L n : ℝ) := by
  sorry

/-- The corresponding bound for Shortener first, with 12 in place of 10. -/
theorem short_growing_rank_lower :
    ∀ᶠ n : ℕ in atTop, let H := log (log n)
      (n : ℝ) * exp (log H * (log (log H) / log 2 - 12)) / log n ≤ (shortFirst n : ℝ) := by
  sorry

/-- For each fixed natural exponent and real multiple, the stated lower bound eventually holds. -/
theorem dominates_loglog (k : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * n * log (log n) ^ k / log n ≤ (L n : ℝ) := by
  sorry

/-- The same fixed-exponent comparison for Shortener first. -/
theorem short_dominates_loglog (k : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * n * log (log n) ^ k / log n ≤ (shortFirst n : ℝ) := by
  sorry

end OrderAudit
