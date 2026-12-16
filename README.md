# Quantitative bounds for the primitive-set game of Erdős Problem 872

Om Buddhdev (xa8zz)

The players alternately enlarge one primitive subset of `{2, …, n}` until
no legal move remains. Prolonger maximizes the final size, and Shortener
minimizes it. Write $L_P$ and $L_S$ for the values when Prolonger and
Shortener, respectively, move first. The two values satisfy

$$
\max(L_P(n),L_S(n)) \le Cn/(1+\log n)^{1/5000}
$$

for some real $C$ and all natural $n$. With $H=\log\log n$, for each
$i\in\{P,S\}$ and all sufficiently large $n$,

$$
L_i(n)\ge \frac{n}{\log n}
\exp\left(\log H\left(\frac{\log\log H}{\log 2}-D_i\right)\right),
\qquad D_P=10,\quad D_S=12.
$$

This snapshot contains the standalone Lean 4.33.1 proofs. Run
`lake exe cache get` and `lake build`. Import `Solution` to use the results.
The proofs are in [Upper](Erdos872/Upper.lean), [Divisors](Erdos872/Divisors.lean),
[Lower](Erdos872/Lower.lean) and [Solution](Solution.lean).
The two negative answers about eventual linear lower bounds use the
Prolonger-first convention of Formal Conjectures.

The game is due to Paul Erdős (1992); see [Thomas Bloom’s problem page](https://www.erdosproblems.com/872).
This development uses Edwin Rosero’s game definitions in Google DeepMind’s
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/ErdosProblems/872.lean)
and adapts the robust game and arithmetic lemmas from
[Mira Leung’s formalization](https://github.com/google-deepmind/formal-conjectures/pull/8872)
of Buddhdev’s July 2026 sublinearity result. Related work includes the proofs
for part (ii) by Pommeret and Ilia Pauzner, the `prime_question` formalization
by Manan G., and treatments of sublinearity by sntntHb and Wijaya.
GPT-6.3 Astra and GPT-6.2 Sol contributed to discovery, auditing and
formalization. No priority claim is made.

The repository is licensed under [Apache-2.0](LICENSE). See [NOTICE](NOTICE)
for reused material.
