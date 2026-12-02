import OMAStatements.S_oeis_a320047

open Polynomial OMA.S_oeis_a320047

private lemma Pe (l : ℕ) : P l = C ((l : ℚ) - l * (l + 1) * (2 * l + 1)) + C (3 * (l : ℚ) * (l + 1)) * X := by
  induction l with
  | zero => simp [P]
  | succ l ih =>
    rw [P, Finset.sum_Icc_succ_top (by omega), ← P, ih]
    simp [Finset.sum_range_succ, R, C_ofNat]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a320047.main := by
  have closed (n : ℕ) : a n = (4 - 4 * (-1) ^ n - 3 * (-5 + (-1) ^ n) * (n : ℚ) -
      3 * (-3 + (-1) ^ n) * (n : ℚ)^2 + (1 + (-1)^(1+n)) * (n : ℚ)^3) / 8 := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n <;>
      simp only [a, U, Pe, coeff_add, coeff_C, coeff_C_mul_X]
    · simp [pow_add, pow_mul]; ring
    · simp [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.add_mod, pow_add, pow_mul]; ring
  refine ⟨fun n _ => closed n, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
  simp only [closed, Nat.reduceSubDiff]
  norm_num [pow_add]
  ring
