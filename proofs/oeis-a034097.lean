import OMAStatements.S_oeis_a034097
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_oeis_a034097.main := by
  intro n hd
  let k := n.sqrt
  let lo := k^2 + k / 5 + 1
  let hi := k^2 + 2 * k / 5
  have expand (c : ℕ) : (10 * k + c)^2 = 100 * k^2 + 20 * k * c + c^2 := by ring
  have bounds (j c d : ℕ) :
      (10*k+c ≤ (100*j).sqrt ∧ (100*j).sqrt < 10*k+d) ↔
      100*k^2+20*k*c+c^2 ≤ 100*j ∧ 100*j < 100*k^2+20*k*d+d^2 := by
    simp only [Nat.le_sqrt', Nat.sqrt_lt', expand]
  have hk : k^2 ≤ n := Nat.sqrt_le' n
  have ku : n ≤ k^2 + 2*k := by
    simpa [pow_two, two_mul, add_assoc] using Nat.sqrt_le_add n
  have h := (bounds n 0 10).2 ⟨by omega, by omega⟩
  obtain ⟨hl, hu⟩ := (bounds n 1 2).1 (by omega)
  refine ⟨lo, hi, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj hj'
    have := (bounds j 1 2).2 ⟨by omega, by omega⟩
    omega
  · have := (bounds (lo-1) 0 1).2 ⟨by omega, by omega⟩
    omega
  · have := (bounds (hi+1) 2 11).2 ⟨by omega, by omega⟩
    omega
  · have rem : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases rem with h | h | h | h | h <;> omega
