import OMAStatements.S_oeis_a003108
import Mathlib.Tactic

/-! The proposed inverse is the product of the geometric series in X and X⁸.
Its coefficient at degree 27 is four, but the cube partitions include 27 as a fifth option. -/

namespace OMAA003108Helpers
open OMA.S_oeis_a003108

private def withEights (k : Fin 4) : Nat.Partition 27 where
  parts := Multiset.replicate (27 - 8 * k.val) 1 + Multiset.replicate k.val 8
  parts_pos := by intro i hi; simp [Multiset.mem_replicate] at hi; omega
  parts_sum := by have := k.isLt; simp; omega

private def wholeCube : Nat.Partition 27 := ⟨{27}, by decide, by decide⟩

private theorem lower : 5 ≤ a003108 27 := by
  let S : Finset (Nat.Partition 27) := {wholeCube, withEights 0, withEights 1, withEights 2, withEights 3}
  have count : S.card = 5 := by decide
  classical
  rw [← count]
  apply Finset.card_le_card
  intro p hp
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · simp [wholeCube] at hx
    exact ⟨3, by decide, hx⟩
  all_goals
    simp [withEights] at hx
    rcases (show x = 1 ∨ x = 8 by omega) with rfl | rfl
    exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩]

end OMAA003108Helpers

open OMAA003108Helpers OMA.S_oeis_a003108 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003108.main) := fun h => by
  have := lower
  generalize a003108 = f at *
  have c : ∀ i ∈ Finset.range 27, _ := fun i _ => congrArg (coeff (i + 1)) h
  have d := congrArg (coeff 0) h
  simp [sub_mul, add_mul, coeff_X_pow_mul', Finset.range_add_one] at c d
  omega
