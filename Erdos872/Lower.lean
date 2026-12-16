module

public import Erdos872.Divisors
public import Erdos872.Primes

@[expose] public section

/-! The Prolonger-first minimax value dominates the upper-half divisor sum.
Both starters beat every fixed multiple of `n (log log n)^k / log n`.
The prime incidence argument uses Chebyshev's bounds, not an assumed PNT. -/

open Filter Finset Real Erdos872 Erdos872.PartsIArith

namespace OrderAudit

private theorem target_sum_real {n : ℕ} (F : Finset ℕ)
    (hu : ∀ t ∈ F, 2 ≤ t ∧ t ≤ n ∧ n < 2 * t) :
    (∑ t ∈ F, (1 / 2 : ℝ) ^ (t.divisors.card - 2)) ≤ (L n : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (upper_half_target_sum F hu)
  push_cast at h
  exact h

theorem upper_half_real (n : ℕ) (hn : 2 ≤ n) :
    (∑ t ∈ Ioc (n / 2) n, (2 : ℝ) ^ (-((t.divisors.card : ℤ) - 2))) ≤ (L n : ℝ) := by
  have hu (t : ℕ) (ht : t ∈ Ioc (n / 2) n) : 2 ≤ t ∧ t ≤ n ∧ n < 2 * t := by
    rw [mem_Ioc] at ht
    omega
  refine le_trans (le_of_eq (sum_congr rfl fun t ht => ?_)) (target_sum_real _ hu)
  have ht2 := (hu t ht).1
  have hcard : 2 ≤ t.divisors.card := by
    have hs : ({1, t} : Finset ℕ) ⊆ t.divisors := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
      rcases hx with rfl | rfl <;> simp
    simpa [show 1 ≠ t by omega] using card_le_card hs
  rw [← Nat.cast_ofNat (n := 2) (R := ℤ), ← Nat.cast_sub hcard, zpow_neg, zpow_natCast,
    one_div, inv_pow]

namespace Lower

def shell (n r : ℕ) : Finset ℕ :=
  (Ioc (n / 2) n).filter fun t => t.divisors.card ≤ r

theorem shell_le (n r : ℕ) (hn : 2 ≤ n) :
    ((shell n r).card : ℝ) * (1 / 2 : ℝ) ^ r ≤ (L n : ℝ) := by
  have hu (t : ℕ) (ht : t ∈ shell n r) : 2 ≤ t ∧ t ≤ n ∧ n < 2 * t := by
    have := mem_Ioc.mp (mem_filter.mp ht).1
    omega
  refine le_trans ?_ (target_sum_real _ hu)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun t ht => pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  exact (Nat.sub_le _ _).trans (mem_filter.mp ht).2

private theorem extend {p t n r : ℕ} (hp : p.Prime) (ht : t ∈ shell (n / p) r) :
    t * p ∈ shell n (2 * r) := by
  obtain ⟨ht, hr⟩ := mem_filter.mp ht
  obtain ⟨hl, hu⟩ := mem_Ioc.mp ht
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, (Nat.le_div_iff_mul_le hp.pos).mp hu⟩, ?_⟩
  · have h := (Nat.div_lt_iff_lt_mul hp.pos).mp (show n / p < 2 * t by omega)
    rw [mul_assoc] at h
    omega
  · rw [Nat.divisors_mul, hp.divisors]
    refine card_mul_le.trans ?_
    rw [card_pair (Ne.symm hp.ne_one), mul_comm]
    exact Nat.mul_le_mul_left 2 hr

theorem incidence (n r : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ p ∈ P, (shell (n / p) r).card) ≤ (shell n (2 * r)).card * (2 * r) := by
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun ⟨p, t⟩ => ⟨t * p, p⟩
  let A := P.sigma fun p => shell (n / p) r
  let B := (shell n (2 * r)).sigma Nat.divisors
  have h : A.card ≤ B.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨p, t⟩ hx
      obtain ⟨hp, ht⟩ := mem_sigma.mp hx
      have he := extend (hP p hp) ht
      have hpos := (mem_Ioc.mp (mem_filter.mp he).1).1
      exact mem_sigma.mpr ⟨he, Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,
        ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hpos)⟩⟩
    · rintro ⟨p, t⟩ hx ⟨q, s⟩ _ he
      have hp := (hP p (mem_sigma.mp hx).1).pos
      have hpq : p = q := congrArg Sigma.snd he
      subst q
      have heq : t * p = s * p := congrArg Sigma.fst he
      rw [Nat.eq_of_mul_eq_mul_right hp heq]
  dsimp only [A, B] at h
  rw [card_sigma, card_sigma] at h
  refine h.trans ?_
  rw [← Nat.nsmul_eq_mul (shell n (2 * r)).card, ← sum_const]
  exact sum_le_sum fun t ht => (mem_filter.mp ht).2

private theorem seed (n : ℕ) :
    (primesUpTo n \ primesUpTo (n / 128)).card ≤ (shell n 256).card * 256 := by
  let P := primesUpTo n \ primesUpTo (n / 128)
  refine le_trans ?_ (incidence n 128 P fun _ hp => (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2)
  change P.card ≤ _
  rw [← mul_one P.card, ← Nat.nsmul_eq_mul P.card, ← sum_const]
  refine sum_le_sum fun p hp => card_pos.mpr ⟨n / p, ?_⟩
  obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨hp', hpr⟩ := mem_filter.mp h
  obtain ⟨hpos, hpn⟩ := mem_Icc.mp hp'
  have hl : n / 128 < p := lt_of_not_ge fun he =>
    h' (mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, he⟩, hpr⟩)
  have hu : n / p < 128 := by
    rw [Nat.div_lt_iff_lt_mul hpr.pos, mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 128)).mp hl
  have h1 : 1 ≤ n / p := (Nat.le_div_iff_mul_le hpr.pos).mpr (by simpa using hpn)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, le_rfl⟩, (Nat.card_divisors_le_self _).trans hu.le⟩

private theorem count (n : ℕ) : (primesUpTo n).card = n.primeCounting := by
  rw [primesUpTo_eq_range, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private theorem many_primes :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / 8 ≤ ((primesUpTo n \ primesUpTo (n / 128)).card : ℝ) * log n := by
  have hπ : ∀ᶠ m : ℕ in atTop,
      (m.primeCounting : ℝ) ≤ (log 4 + 1) * m / log m := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le zero_lt_one)
  obtain ⟨M, hM⟩ := eventually_atTop.1 hπ
  filter_upwards [eventually_ge_atTop (128 * M), eventually_ge_atTop 32768] with n hn hn'
  let m := n / 128
  have hmn : 128 * m ≤ n := by dsimp [m]; omega
  have hm : 256 ≤ m := by dsimp [m]; omega
  have hn2 : n ≤ m ^ 2 := by
    have h : n < 128 * (m + 1) := by dsimp [m]; omega
    nlinarith
  have hpos : 0 < log (m : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < m))
  have hln : log (n : ℝ) ≤ 2 * log (m : ℝ) := by
    have h := log_le_log (x := (n : ℝ)) (by positivity) (show (n : ℝ) ≤ (m : ℝ) ^ 2 by
      exact_mod_cast hn2)
    simpa [log_pow] using h
  have hsmall : (m.primeCounting : ℝ) * log n ≤ (n : ℝ) / 8 := by
    have h1 := (le_div_iff₀ hpos).mp (hM m (by dsimp [m]; omega))
    have h2 : (128 : ℝ) * m ≤ n := by exact_mod_cast hmn
    have h3 := mul_le_mul_of_nonneg_right log_four_le_two (Nat.cast_nonneg (α := ℝ) m)
    linarith [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg (α := ℝ) m.primeCounting)]
  have hlarge : (n : ℝ) / 4 ≤ (n.primeCounting : ℝ) * log n := by
    have h1 := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
    have h2 := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / 8 by positivity)
    rw [log_div (by positivity) (by norm_num)] at h2
    have hnR : (32768 : ℝ) ≤ n := by exact_mod_cast hn'
    have h3 := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) n)
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)]
  have hsub : primesUpTo m ⊆ primesUpTo n := by
    intro p hp
    obtain ⟨hp', hp''⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hp').1,
      (mem_Icc.mp hp').2.trans (by omega)⟩, hp''⟩
  have heq := card_sdiff_add_card_eq_card hsub
  rw [count, count] at heq
  have heq' := congrArg (fun x : ℕ => (x : ℝ) * log n) heq
  push_cast at heq'
  change (n : ℝ) / 8 ≤ ((primesUpTo n \ primesUpTo m).card : ℝ) * log n
  linarith

private theorem reciprocals (m : ℕ) (hm : 2 ≤ m) :
    log (log m) ≤ 2 * ∑ p ∈ primesUpTo m, 1 / (p : ℝ) := by
  have h2 (p : ℕ) (hp : p ∈ primesUpTo m) : (2 : ℝ) ≤ p := by
    exact_mod_cast (mem_filter.mp hp).2.two_le
  have hp (p : ℕ) (h : p ∈ primesUpTo m) : 0 < 1 - 1 / (p : ℝ) := by
    have ho := h2 p h
    rw [sub_pos, div_lt_one (by linarith : (0 : ℝ) < p)]
    linarith
  have h := log_le_log (prod_pos hp) (prod_one_sub_inv_le_inv_log m hm)
  rw [log_prod (fun p h => (hp p h).ne'), one_div, log_inv] at h
  have h' := neg_le_neg h
  rw [neg_neg] at h'
  refine h'.trans ?_
  rw [← sum_neg_distrib, mul_sum]
  refine sum_le_sum fun p h => ?_
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr (hp p h))).trans ?_
  have ho := h2 p h
  have hpos : (0 : ℝ) < p := by linarith
  rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (hp p h)]
  field_simp
  nlinarith

private theorem half_loglog {n m : ℕ} (hn : 4 ≤ n) (hH : 4 ≤ log (log n))
    (hm : n.sqrt ≤ m) : log (log n) / 2 ≤ log (log m) := by
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have h4 : n ≤ m ^ 4 := by
    have h := (Nat.sqrt_lt'.mp (lt_add_one n.sqrt)).le
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact h.trans (Nat.pow_le_pow_left (by nlinarith : n.sqrt + 1 ≤ m ^ 2) 2)
  have hm' : 0 < log (m : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog : log (n : ℝ) ≤ 4 * log (m : ℝ) := by
    have h := log_le_log (x := (n : ℝ)) (by positivity)
      (show (n : ℝ) ≤ (m : ℝ) ^ 4 by exact_mod_cast h4)
    simpa [log_pow] using h
  have h := log_le_log (log_pos (by exact_mod_cast (by omega : 1 < n))) hlog
  rw [log_mul (by norm_num) hm'.ne'] at h
  linarith [log_four_le_two]

private theorem each_prime {k n r M : ℕ} {c : ℝ} (hc : 0 < c)
    (hi : ∀ m : ℕ, M ≤ m → c * m * log (log m) ^ k ≤ (shell m r).card * log m)
    (hn : 4 ≤ n) (hH : 4 ≤ log (log n)) (hM : M ≤ n.sqrt)
    (p : ℕ) (hp : p ∈ primesUpTo n.sqrt) :
    c * (n / 2 : ℝ) * (log (log n) / 2) ^ k * (1 / (p : ℝ)) ≤
      (shell (n / p) r).card * log n := by
  let m := n / p
  obtain ⟨hp', hp''⟩ := mem_filter.mp hp
  have hpos := hp''.pos
  have hpm : n.sqrt ≤ m := by
    apply (Nat.le_div_iff_mul_le hpos).mpr
    exact (Nat.mul_le_mul_left n.sqrt (mem_Icc.mp hp').2).trans (Nat.sqrt_le n)
  have hm : 2 ≤ m := (Nat.le_sqrt.mpr hn).trans hpm
  have hmp : (n / 2 : ℝ) * (1 / (p : ℝ)) ≤ m := by
    have h := (Nat.div_lt_iff_lt_mul hpos).mp (show n / p < m + 1 by exact Nat.lt_succ_self _)
    have h1 : n ≤ 2 * m * p := h.le.trans (Nat.mul_le_mul_right p (by omega))
    have h2 : (n : ℝ) ≤ 2 * m * p := by exact_mod_cast h1
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : (0 : ℝ) < p)]
    linarith
  have hh := half_loglog hn hH hpm
  have h0 : 0 ≤ log (log n) / 2 := by linarith
  calc
    _ = c * ((n / 2 : ℝ) * (1 / (p : ℝ))) * (log (log n) / 2) ^ k := by ring
    _ ≤ c * m * log (log m) ^ k := by gcongr
    _ ≤ (shell m r).card * log m := hi m (hM.trans hpm)
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_log (by positivity)
      (by exact_mod_cast (Nat.div_le_self n p))) (by positivity)

theorem loglog_tendsto : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem step {k n r M : ℕ} {c : ℝ} (hr : 0 < r) (hc : 0 < c)
    (hi : ∀ m : ℕ, M ≤ m → c * m * log (log m) ^ k ≤ (shell m r).card * log m)
    (hn : 4 ≤ n) (hH : 4 ≤ log (log n)) (hM : M ≤ n.sqrt) :
    c / (16 * r * 2 ^ k) * n * log (log n) ^ (k + 1) ≤ (shell n (2 * r)).card * log n := by
  have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  have hsum := sum_le_sum (s := primesUpTo n.sqrt) (each_prime hc hi hn hH hM)
  rw [← mul_sum, ← sum_mul] at hsum
  have hrec : log (log n) / 4 ≤ ∑ p ∈ primesUpTo n.sqrt, 1 / (p : ℝ) := by
    linarith [half_loglog hn hH le_rfl, reciprocals n.sqrt hs]
  have hbound : (∑ p ∈ primesUpTo n.sqrt, ((shell (n / p) r).card : ℝ)) ≤
      (shell n (2 * r)).card * (2 * (r : ℝ)) := by
    exact_mod_cast incidence n r (primesUpTo n.sqrt) fun p hp => (mem_filter.mp hp).2
  have hr' : 0 < 2 * (r : ℝ) := by positivity
  have h0 : 0 ≤ log (log n) := by linarith
  apply (mul_le_mul_iff_left₀ hr').mp
  calc
    _ = c * (n / 2 : ℝ) * (log (log n) / 2) ^ k * (log (log n) / 4) := by
      rw [pow_succ, div_pow]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
    _ ≤ _ := hsum
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hbound (log_natCast_nonneg n)
      linarith

private theorem coefficient (k : ℕ) :
    (1 / 2 : ℝ) ^ (12 * 2 ^ (k + 1)) ≤
      (1 / 2 : ℝ) ^ (12 * 2 ^ k) / (16 * ((256 * 2 ^ k : ℕ) : ℝ) * 2 ^ k) := by
  have h : 12 * 2 ^ k + (12 + k + k) ≤ 12 * 2 ^ (k + 1) := by
    rw [pow_succ]
    have := k.lt_two_pow_self
    omega
  refine (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h).trans ?_
  rw [pow_add, pow_add, pow_add]
  simp only [one_div, inv_pow]
  push_cast
  exact le_of_eq (by ring)

theorem shell_growth :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ k n : ℕ, N ^ (2 ^ k) ≤ n →
      (1 / 2 : ℝ) ^ (12 * 2 ^ k) * n * log (log n) ^ k ≤
        (shell n (256 * 2 ^ k)).card * log n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((many_primes.and (eventually_ge_atTop 4)).and (loglog_tendsto.eventually
      (eventually_ge_atTop 4)))
  refine ⟨N, (hN N le_rfl).1.2, ?_⟩
  intro k
  induction k with
  | zero =>
    intro n hn
    simp only [pow_zero, pow_one, mul_one] at hn ⊢
    have h := (hN n hn).1.1
    have h' : ((primesUpTo n \ primesUpTo (n / 128)).card : ℝ) ≤ (shell n 256).card * 256 := by
      exact_mod_cast seed n
    norm_num
    linarith [mul_le_mul_of_nonneg_right h' (log_natCast_nonneg n)]
  | succ k ih =>
    intro n hn
    obtain ⟨⟨_, hn4⟩, hH⟩ := hN n ((Nat.le_self_pow (by positivity) _).trans hn)
    have hM : N ^ (2 ^ k) ≤ n.sqrt := by
      rwa [Nat.le_sqrt', ← pow_mul, ← pow_succ]
    rw [show 256 * 2 ^ (k + 1) = 2 * (256 * 2 ^ k) by ring]
    refine le_trans ?_ (step (by positivity) (by positivity) ih hn4 hH hM)
    have h0 : 0 ≤ log (log n) := by linarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coefficient k) (by positivity)) (by positivity)

end Lower

theorem uniform_lower :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ k n : ℕ, N ^ (2 ^ k) ≤ n →
      (n : ℝ) * log (log n) ^ k / 2 ^ (268 * 2 ^ k) / log n ≤ (L n : ℝ) := by
  obtain ⟨N, hN, h⟩ := Lower.shell_growth
  refine ⟨N, hN, fun k n hn => ?_⟩
  have hn' : 4 ≤ n := hN.trans ((Nat.le_self_pow (by positivity) _).trans hn)
  have hlog := log_pos (show (1 : ℝ) < n by exact_mod_cast (by omega : 1 < n))
  rw [div_le_iff₀ hlog]
  calc
    _ = (1 / 2 : ℝ) ^ (12 * 2 ^ k) * n * log (log n) ^ k * (1 / 2 : ℝ) ^ (256 * 2 ^ k) := by
      rw [show 268 * 2 ^ k = 12 * 2 ^ k + 256 * 2 ^ k by ring, pow_add, one_div, inv_pow, inv_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h k n hn) (by positivity)
    _ = (Lower.shell n (256 * 2 ^ k)).card * (1 / 2 : ℝ) ^ (256 * 2 ^ k) * log n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Lower.shell_le n _ (by omega)) hlog.le

private theorem short_factor (k : ℕ) :
    (8 : ℝ) * 2 ^ k * 2 ^ (12 * 2 ^ k) * 2 ^ (4 * (256 * 2 ^ k)) *
      (4 * ((256 * 2 ^ k : ℕ) : ℝ)) ≤ 2 ^ (1049 * 2 ^ k) := by
  have hk : 3 + k + 12 * 2 ^ k + 4 * (256 * 2 ^ k) + 10 + k ≤ 1049 * 2 ^ k := by
    have := k.lt_two_pow_self
    omega
  refine le_trans (le_of_eq ?_) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  push_cast
  simp only [pow_add]
  ring

theorem uniform_short :
    ∃ N : ℕ, 4 ≤ N ∧ ∀ k n : ℕ, N ^ (2 ^ k) ≤ n →
      (n : ℝ) * log (log n) ^ k / 2 ^ (1049 * 2 ^ k) / log n ≤ (shortFirst n : ℝ) := by
  obtain ⟨M, _, h⟩ := Lower.shell_growth
  obtain ⟨B, hB⟩ := eventually_atTop.1 (Lower.loglog_tendsto.eventually (eventually_ge_atTop 4))
  refine ⟨4 * (M + B + 8), by omega, fun k n hn => ?_⟩
  let m := n / 4
  let r := 256 * 2 ^ k
  have hn' : 4 * (M + B + 8) ≤ n := (Nat.le_self_pow (by positivity) _).trans hn
  have hm : M ^ (2 ^ k) ≤ m := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
    rw [mul_comm]
    rw [mul_pow] at hn
    exact (Nat.mul_le_mul (Nat.le_self_pow (by positivity) _)
      (Nat.pow_le_pow_left (by omega) _)).trans hn
  have hs : n.sqrt ≤ m := by
    have hm8 : 8 ≤ m := by dsimp [m]; omega
    have hm' : n < 4 * (m + 1) := by dsimp [m]; omega
    simpa using Nat.sqrt_le_sqrt (show n ≤ m * m by nlinarith)
  have hn4 : 4 ≤ n := by omega
  have hH := hB n (by omega)
  have h0 : 0 ≤ log (log n) := by linarith
  have hlog := log_pos (show (1 : ℝ) < n by exact_mod_cast (by omega : 1 < n))
  have hmn : log (m : ℝ) ≤ log n := log_le_log
    (by exact_mod_cast (show 0 < m by dsimp [m]; omega)) (by exact_mod_cast Nat.div_le_self n 4)
  have hsize : (m : ℝ) * log (log m) ^ k ≤
      2 ^ (12 * 2 ^ k) * ((Lower.shell m r).card * log n) := by
    have hs' := (h k m hm).trans (mul_le_mul_of_nonneg_left hmn (by positivity))
    rwa [one_div, inv_pow, mul_assoc, inv_mul_le_iff₀ (by positivity)] at hs'
  have hcount : ((Lower.shell m r).card : ℝ) ≤ 2 ^ (4 * r) * shortFirst n * (4 * (r : ℝ)) := by
    exact_mod_cast shortFirst_lower (r := r) (show 2 ≤ n by omega)
      (Lower.shell m r) fun t ht => mem_filter.mp ht
  have hmn' : (n : ℝ) ≤ 8 * m := by exact_mod_cast (show n ≤ 8 * m by dsimp [m]; omega)
  have hH' : log (log n) ≤ 2 * log (log m) := by linarith [Lower.half_loglog hn4 hH hs]
  rw [div_le_iff₀ hlog, div_le_iff₀ (by positivity), mul_comm (_ * log n)]
  calc
    _ ≤ 8 * m * (2 * log (log m)) ^ k := by gcongr
    _ = 8 * 2 ^ k * ((m : ℝ) * log (log m) ^ k) := by ring
    _ ≤ 8 * 2 ^ k * (2 ^ (12 * 2 ^ k) * ((Lower.shell m r).card * log n)) := by gcongr
    _ ≤ 8 * 2 ^ k * (2 ^ (12 * 2 ^ k) * (2 ^ (4 * r) * shortFirst n * (4 * (r : ℝ)) * log n)) := by
      gcongr
    _ = 8 * 2 ^ k * 2 ^ (12 * 2 ^ k) * 2 ^ (4 * r) * (4 * (r : ℝ)) *
      (shortFirst n * log n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (short_factor k) (by positivity)

private theorem dominates {V : ℕ → ℕ} {C : ℕ}
    (hV : ∃ N : ℕ, 4 ≤ N ∧ ∀ k n : ℕ, N ^ (2 ^ k) ≤ n →
      (n : ℝ) * log (log n) ^ k / 2 ^ (C * 2 ^ k) / log n ≤ (V n : ℝ))
    (k : ℕ) (A : ℝ) : ∀ᶠ n : ℕ in atTop, A * n * log (log n) ^ k / log n ≤ (V n : ℝ) := by
  obtain ⟨N, _, h⟩ := hV
  filter_upwards [eventually_ge_atTop (N ^ (2 ^ (k + 1))), Lower.loglog_tendsto.eventually
    (eventually_ge_atTop (A * 2 ^ (C * 2 ^ (k + 1)))), Lower.loglog_tendsto.eventually
    (eventually_ge_atTop 0)] with n hn hn' hH
  refine le_trans (div_le_div_of_nonneg_right ?_ (log_natCast_nonneg n)) (h _ n hn)
  rw [le_div_iff₀ (by positivity), pow_succ (log (log n))]
  linarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ (n : ℝ) * log (log n) ^ k by positivity)]

theorem dominates_loglog (k : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * n * log (log n) ^ k / log n ≤ (L n : ℝ) :=
  dominates uniform_lower k A

theorem short_dominates_loglog (k : ℕ) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * n * log (log n) ^ k / log n ≤ (shortFirst n : ℝ) :=
  dominates uniform_short k A

private theorem choose_rank {x : ℝ} (hx : 256 ≤ x) :
    ∃ k : ℕ, 256 * (2 : ℝ) ^ k ≤ x ∧ log x / log 2 - 9 ≤ (k : ℝ) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h : 8 ≤ log x / log 2 := by
    rw [le_div_iff₀ h2]
    have hp := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 8)
      (show (2 : ℝ) ^ 8 ≤ x by norm_num; exact hx)
    rw [log_pow] at hp
    norm_num at hp
    exact hp
  let k := ⌊log x / log 2 - 8⌋₊
  have hl : (k : ℝ) ≤ log x / log 2 - 8 := Nat.floor_le (by linarith)
  have hu : log x / log 2 - 8 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨k, ?_, by linarith⟩
  have hp : (k : ℝ) + 8 ≤ log x / log 2 := by linarith
  have he : (256 : ℝ) * 2 ^ k = 2 ^ (k + 8) := by rw [pow_add]; ring
  rw [he, ← log_le_log_iff (by positivity) (by linarith : 0 < x), log_pow]
  push_cast
  exact (le_div_iff₀ h2).mp hp

private theorem rank_ready {N k n : ℕ} (hN : 4 ≤ N) (hn : 4 ≤ n)
    (hH : log N ≤ log (log n)) (hk : 256 * (2 : ℝ) ^ k ≤ log (log (log n))) :
    N ^ (2 ^ k) ≤ n := by
  let H := log (log n)
  have hN' : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < N))
  have h0 : 0 < H := hN'.trans_le hH
  have he : 2 * log H ≤ H := by
    have h := log_le_sub_one_of_pos (show 0 < H / 2 by positivity)
    rw [log_div h0.ne' (by norm_num)] at h
    linarith [log_two_lt_d9]
  have hs : H ^ 2 ≤ log n := by
    rw [← log_le_log_iff (by positivity) (log_pos (by exact_mod_cast (by omega : 1 < n))), log_pow]
    norm_num
    exact he
  have hpow : (2 : ℝ) ^ k ≤ H := by
    change 256 * (2 : ℝ) ^ k ≤ log H at hk
    linarith [log_le_sub_one_of_pos h0]
  suffices (N : ℝ) ^ (2 ^ k : ℕ) ≤ n by exact_mod_cast this
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
  push_cast
  exact (mul_le_mul hpow hH hN'.le h0.le).trans (by rwa [← pow_two])

private theorem growing_rank {V : ℕ → ℕ} {C : ℕ} {D : ℝ}
    (hV : ∃ N : ℕ, 4 ≤ N ∧ ∀ k n : ℕ, N ^ (2 ^ k) ≤ n →
      (n : ℝ) * log (log n) ^ k / 2 ^ (C * 2 ^ k) / log n ≤ (V n : ℝ))
    (hC : C * log 2 ≤ 256 * D) (hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, let H := log (log n)
      (n : ℝ) * exp (log H * (log (log H) / log 2 - (9 + D))) / log n ≤ (V n : ℝ) := by
  obtain ⟨N, hN, h⟩ := hV
  filter_upwards [eventually_ge_atTop 4, Lower.loglog_tendsto.eventually
    (eventually_ge_atTop (log N)), (tendsto_log_atTop.comp Lower.loglog_tendsto).eventually
    (eventually_ge_atTop 256)] with n hn hH hx
  let H := log (log n)
  have h0 : 0 < H := (log_pos (show (1 : ℝ) < N by exact_mod_cast (by omega : 1 < N))).trans_le hH
  change 256 ≤ log H at hx
  obtain ⟨k, hk, hk'⟩ := choose_rank hx
  have hpow : C * (2 : ℝ) ^ k * log 2 ≤ D * log H := by
    linarith [mul_le_mul_of_nonneg_left hC (show 0 ≤ (2 : ℝ) ^ k by positivity),
      mul_le_mul_of_nonneg_left hk hD]
  have hgain : exp (log H * (log (log H) / log 2 - (9 + D))) ≤ H ^ k / 2 ^ (C * 2 ^ k) := by
    rw [← le_log_iff_exp_le (by positivity), log_div (by positivity) (by positivity),
      log_pow, log_pow]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hk' (show 0 ≤ log H by linarith)]
  refine le_trans (div_le_div_of_nonneg_right ?_ (log_natCast_nonneg n))
    (h k n (rank_ready hN hn hH hk))
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hgain (by positivity)

theorem growing_rank_lower :
    ∀ᶠ n : ℕ in atTop, let H := log (log n)
      (n : ℝ) * exp (log H * (log (log H) / log 2 - 10)) / log n ≤ (L n : ℝ) := by
  simpa only [show (9 : ℝ) + 1 = 10 by norm_num] using
    growing_rank (D := 1) uniform_lower (by push_cast; linarith [log_two_lt_d9]) zero_le_one

theorem short_growing_rank_lower :
    ∀ᶠ n : ℕ in atTop, let H := log (log n)
      (n : ℝ) * exp (log H * (log (log H) / log 2 - 12)) / log n ≤ (shortFirst n : ℝ) := by
  simpa only [show (9 : ℝ) + 3 = 12 by norm_num] using
    growing_rank (D := 3) uniform_short (by push_cast; linarith [log_two_lt_d9]) (by norm_num)

end OrderAudit
