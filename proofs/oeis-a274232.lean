import OMAStatements.S_oeis_a274232

open OMA.S_oeis_a274232

def f (N : ℕ) : ℕ := ∑ c ∈ Finset.range (N / 3 + 1), ((N - c) / 2 + 1 - c)

lemma f_step (N : ℕ) : f (N + 6) = f N + N + 6 := by
  unfold f
  rw [show (N + 6) / 3 + 1 = N / 3 + 1 + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_congr rfl fun c hc => show (N + 6 - c) / 2 + 1 - c = (N - c) / 2 + 1 - c + 3 by
      simp at hc; omega, Finset.sum_add_distrib]
  simp
  omega

lemma f_closed (N : ℕ) (h₂ : 2 ∣ N) (h₃ : ¬ 3 ∣ N) :
    12 * f N = N ^ 2 + 6 * N + 8 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < 6
    · rcases (show N = 2 ∨ N = 4 by omega) with rfl | rfl <;> decide
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 6 ≤ N by omega)
      rw [f_step]
      linarith [ih m (by omega) (by omega) (by omega)]

lemma closed (n : ℕ) (hn : 0 < n) : 12 * a n = 8 + 3 * 2 ^ (n + 1) + 4 ^ n := by
  rw [show a n = f (2 ^ n) by simp [a, f], f_closed _ (dvd_pow_self 2 hn.ne') (mt (Nat.Prime.dvd_of_dvd_pow (by decide)) (by decide)), ← pow_right_comm]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a274232.main := by
  refine ⟨closed, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := closed (m + 1) (by omega)
  have := closed (m + 2) (by omega)
  have := closed (m + 3) (by omega)
  have := closed (m + 4) (by omega)
  simp only [Nat.reduceSubDiff, pow_succ] at *
  omega
