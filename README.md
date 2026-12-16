# Quantitative bounds for the primitive-set game of Erdős Problem 872

**Om Buddhdev** ([@xa8zz](https://github.com/xa8zz))

Two players alternately choose distinct integers from $\{2,\ldots,n\}$.
Their choices form a single set in which no two distinct elements divide
one another. Play ends when no legal move remains. The score is the number
of moves by **both** players. Prolonger maximizes the score and Shortener
minimizes it. Write $L_P(n)$ and $L_S(n)$ for the minimax scores with
Prolonger and Shortener, respectively, to move first.

## Results

The [formal statements](Challenge.lean) use `Erdos872.L` for $L_P$ and
`OrderAudit.shortFirst` for $L_S$. All logarithms are natural.

**Upper bounds.** There is one real constant $C$ such that for every
natural number $n$,

$$
\max(L_P(n),L_S(n))\le \frac{Cn}{(1+\log n)^{1/5000}}.
$$

This is `Erdos872.both_log_bound`. For $n=0,1$ the board is empty, both
values are zero, and Lean takes $\log 0=0$. For all sufficiently large $n$,
`Erdos872.both_log_power` bounds the maximum by $n/(\log n)^{1/10000}$
with coefficient one. `Erdos872.L_log_power` gives the Prolonger-first
specialization. See [Upper](Erdos872/Upper.lean).

In particular, both values are $o(n)$. For Prolonger first,
[`Erdos872.not_eventually_linear`](Solution.lean) rules out an eventual
lower bound $\varepsilon n$ for any fixed $\varepsilon>0$ (part (i)).
`Erdos872.not_eventually_half` rules out the claim that for every
$\varepsilon>0$ the lower bound $(1-\varepsilon)n/2$ holds eventually
(part (ii)). These are the negative answers to the two mathematical
questions. The linked Formal Conjectures statement of part (ii) already
includes the negation.

**Finite lower bounds.** Let $\tau(t)$ count the positive divisors of $t$.
For each $n\ge 2$,

$$
\sum_{n/2<t\le n} 2^{-(\tau(t)-2)} \le L_P(n).
$$

This is [`OrderAudit.upper_half_real`](Erdos872/Lower.lean). For each
$n\ge 2$, [`OrderAudit.shortFirst_sum`](Erdos872/Divisors.lean) gives
**some** prime $p\le n$ for which

$$
1+\sum_{\substack{n/2<t\le n\\p\nmid t}}2^{-(\tau(t)-2)}\le L_S(n).
$$

The prime can depend on $n$. The extra one counts the opening move.
The first theorem uses real weights with integer exponents; the second
uses rational weights $(1/2)^{\tau(t)-2}$ with natural exponents. All the
targets are at least two, so natural subtraction does not truncate a
negative number. The left endpoint in Lean is $\lfloor n/2\rfloor$,
excluded from the sum.

**Asymptotic lower bounds.** Put $H=\log\log n$. For each $i\in\{P,S\}$
and all sufficiently large $n$,

$$
\frac{n}{\log n}
\exp\left(\log H\left(\frac{\log\log H}{\log 2}-D_i\right)\right)
\le L_i(n),\qquad D_P=10,\quad D_S=12.
$$

In [Lower](Erdos872/Lower.lean), these are `OrderAudit.growing_rank_lower`
and `OrderAudit.short_growing_rank_lower`. The gain over $n/\log n$
is a power of $H$ whose exponent tends to infinity. The same file proves
`OrderAudit.dominates_loglog` and `OrderAudit.short_dominates_loglog`:
for each fixed natural $k$ and real $A$, eventually
$A n(\log\log n)^k/\log n\le L_i(n)$. The threshold may depend on $k$ and
$A$.

For saturation games on divisibility graphs, this places both minimax
scores strictly above the scale of any fixed power of $\log\log n$
times $n/\log n$, and gives a logarithmic rate of sublinearity. It leaves
open their exact asymptotic order and whether they are comparable up to
constant factors. The stronger numerical exponents discussed in the
source manuscripts are not results of this formalization.

## Proof outline

For the upper bound, [Comparison](Erdos872/Comparison.lean) bounds the
two ordinary games by auxiliary games with one or two Prolonger openings.
In these auxiliary games the adversary may also erase upward-closed sets
of live integers. For each divisibility-minimal $r>1$ such that
$r$ times its least prime factor exceeds $n$, the multiples of $r$ form a
board of size $q_r=\lfloor n/r\rfloor$. These boards are disjoint.
The [weighted sweep](Erdos872/Sweep.lean) charges half the sum of the
local budgets, plus costs for the openings, the number of boards and the
uncovered integers. [Cover](Erdos872/Cover.lean) bounds small-board tails
using the logarithmic contribution and number of distinct prime factors
in a band. For $w_c(n)=n/(1+\log n)^c$ the resulting moment bound is
$\sum_r w_c(q_r)\le (6/5)w_c(n)$ for $0\le c\le 1/2500$. The factor
$1/2$ in the sweep leaves room to pay the extra costs in a simultaneous
induction over board size for every positive opening allowance.

For the lower bound, the integers in the upper half are pairwise
incomparable. A target $t$ has $\tau(t)-2$ possible blockers initially:
its proper divisors other than one. The [target strategy](Erdos872/Targets.lean)
weights a target with $d$ live blockers by $2^{-d}$ and chooses nested
families of targets sharing blockers. The resulting selection preserves
a lower bound on the total score against every legal reply. If Shortener
opens with $x$, omit the multiples of a prime dividing $x$ before applying
this argument. [Divisors](Erdos872/Divisors.lean) transfers a count of
integers with few divisors on a smaller board to targets avoiding that
prime. [Lower](Erdos872/Lower.lean) counts those integers by induction
using prime multiplication, Chebyshev bounds and a finite Euler product.
The threshold is uniform in the rank parameter $k$ once $n\ge N^{2^k}$
for a fixed $N$, so the proof can choose a growing $k$.

## Checking the proofs

With [elan](https://lean-lang.org/install/) installed, run:

```sh
lake exe cache get
lake build
lake comparator
```

The default build checks the full [Solution](Solution.lean) import closure.
It uses no `sorry`, `native_decide` or additional axioms. For each of the
eleven results, `#print axioms` reports exactly `propext`,
`Classical.choice` and `Quot.sound`. The separate [Challenge](Challenge.lean)
imports only Mathlib. As in [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate),
each theorem there has a deliberate `sorry` in place of its proof.
Compiling the Challenge separately reports those placeholders; the
Solution never imports them. Comparator checks the eleven declarations in
[comparator.json](comparator.json), including all definitions in their
statements. Linux with `bubblewrap` is required for its sandbox.

The [standalone Lean 4.33.1 version](https://github.com/xa8zz/erdos-872-order-lean/tree/f752988b7747c945b8b42c06648a7e08b521ced8)
builds the same eleven theorems with Mathlib 4.33.1. The
[Palomar workflow](.github/workflows/preflight.yml) requires
[Lean 4.35.0-rc2 or newer](https://github.com/PalomarRegistry/PalomarSubmission/blob/371b10270cd842146ac1d535cfa756092da526ff/toolchains.json).
This version therefore uses Lean and Mathlib 4.37.0. Both versions
contain the game and the proofs locally; neither imports Formal Conjectures.

## Prior work and provenance

Paul Erdős posed the game in [*Some of my forgotten problems in number theory*](https://doi.org/10.46298/hrj.1992.125), *Hardy-Ramanujan Journal* **15** (1992), 34–50, p. 47. Thomas F. Bloom catalogs it as [Erdős Problem #872](https://www.erdosproblems.com/872). Erdős does not specify who starts. [Edwin Rosero’s finite minimax model in Google DeepMind’s Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/pull/4226), in [`FormalConjectures/ErdosProblems/872.lean`](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/872.lean#L1-L152), calls the Prolonger-first value $L(n)$. The [game definitions](Erdos872/Game.lean) through `L` are verbatim. `shortFirst` reverses only the initial turn. The recursion starts with one unit of fuel per unclaimed integer. Each move removes one integer from the pool, so fuel cannot cut play short.

### Earlier bounds and formalizations

- **The constant-factor upper bound, part (ii).** Bloom’s problem page credits Liam Price and GPT-5.2 Pro with the Prolonger-first bound $L(n)\le (23/48+o(1))n$. [Pommeret’s Lean formalization](https://www.erdosproblems.com/forum/thread/872#post-6333), assisted by Aristotle and Claude Opus 4.7, bounds a restricted class of $C$-respecting plays. [Ilia Pauzner’s proof](https://github.com/ilpauzner/formal-conjectures/blob/d9299da16287d2347e375d9eec253eec455bae75/FormalConjectures/ErdosProblems/872.lean#L1180), assisted by Gemini 4 Argon, gives the negative answer for the unrestricted Prolonger-first minimax value and is linked in [Formal Conjectures PR #7054](https://github.com/google-deepmind/formal-conjectures/pull/7054).
- **Earlier lower bounds.** [Bloom’s semiprime strategy](https://www.erdosproblems.com/forum/thread/872#post-6042) gives a lower bound of order $n\log\log n/\log n$; [Bloom notes](https://www.erdosproblems.com/forum/thread/872#post-6165) that the argument works for either starter. Separately, every completed play uses at least $\pi(n)$ integers, regardless of strategy. [Manan G. formalized the maximal-primitive-set statement](https://github.com/mnn31/erdos-lean/blob/5cb725981b3ad137103ef908eb6ecff9e7ed9bdf/ErdosLean/Erdos872.lean#L114) (`erdos_872.variants.prime_question`; [Formal Conjectures PR #7213](https://github.com/google-deepmind/formal-conjectures/pull/7213)), crediting [old-bielefelder’s maximal-prime-power argument](https://www.erdosproblems.com/forum/thread/872#post-6532) and S. Elsakhawy’s [divisor-graph result](https://doi.org/10.1186/s42787-023-00159-0), Theorem 2.3(i).
- **Sublinearity, part (i).** [Om Buddhdev’s July 2026 manuscript](https://doi.org/10.5281/zenodo.21545919) presents $L(n)=o(n)$ via a robust game and a root-cone sweep. The [archived Lean development](https://doi.org/10.5281/zenodo.21545890) checks `Erdos872.main` using one problem-specific axiom, `A3_exceptional_set_estimate`; the manuscript supplies the exceptional-set estimate as a paper proof. [Mira Leung’s Formal Conjectures PR #8872](https://github.com/google-deepmind/formal-conjectures/pull/8872) gives a Lean disproof using an elementary cover and the robust game, without that axiom. [Keito Takeyama (`sntntHb`)](https://github.com/sntntHb/erdos-872-lean4/tree/8045a076f4872ec458ce5cb07a86a55457c56afe) gives a separate Lean development using a block-tree construction. [Raditya Muhyidin Wijaya’s paper](https://github.com/deetilya/erdos-872-primitive-game/blob/2a1219f35fe173b0ae8ecf12e9cff60162dc94f6/paper/Erdos872_paper.tex) and [Lean proof](https://github.com/deetilya/erdos-872-primitive-game/blob/2a1219f35fe173b0ae8ecf12e9cff60162dc94f6/lean/Erdos872.erdos_872.parts.i.lean#L963) give a separate proof using an unweighted charging argument and a Chinese remainder theorem estimate. These are results about sublinearity, not determinations of the exact order of the minimax length.

### This development

This Apache-2.0 repository contains the proof development. It ports the [upper-bound Lean files](https://github.com/xa8zz/erdos-harness/tree/517ade9a9495c13c12e889a2a30cf04ded04002a/erdos-872/order-run/audit-63/lean), [lower-bound proof](https://github.com/xa8zz/erdos-harness/blob/d935bf5e87e9ddee9989bf5b8e4feb7bfc46327d/erdos-872/order-run/audit-63/Lower.lean), and [finite game arguments](https://github.com/xa8zz/erdos-harness/tree/d935bf5e87e9ddee9989bf5b8e4feb7bfc46327d/erdos-872/order-run/a4-verify/lean/OrderAudit) from Lean 4.33.1 to Lean 4.37.0. Those antecedents used [Leung’s pinned revision](https://github.com/miraleung/formal-conjectures/blob/000affb1e9dbc719f8521dc0e4e5251e9c46dfbb/FormalConjectures/ErdosProblems/872.lean) for the minimax model and robust recursion. The quantitative upper proof uses the weighted root sweep and an elementary estimate on cone sizes, not Wijaya’s charging argument or the July exceptional-set axiom.

Om Buddhdev is the author and responsible maintainer. GPT-6.3 Astra and
GPT-6.2 Sol assisted with mathematical discovery, audits, Lean formalization
and preparation of this port. The July manuscript separately credits
GPT-5.4, GPT-5.5, GPT-5.6 Pro, Claude Opus 4.8 and Claude Fable 5 for that
earlier work. See the [upper proof audit](https://github.com/xa8zz/erdos-harness/blob/517ade9a9495c13c12e889a2a30cf04ded04002a/erdos-872/order-run/audit-63/UPPER_AUDIT.md#6-what-lean-checked)
and [lower proof audit](https://github.com/xa8zz/erdos-harness/blob/d935bf5e87e9ddee9989bf5b8e4feb7bfc46327d/erdos-872/order-run/audit-63/LOWER_AUDIT.md)
for the earlier Lean checks. No independent human peer review or claim
of priority is asserted.

The [Apache-2.0 license](LICENSE) covers this repository. See
[NOTICE](NOTICE) for the attribution and terms of reused code.
