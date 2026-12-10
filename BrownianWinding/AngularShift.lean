import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace BrownianWinding

/-- Move the normalized principal angle to its representative in the angular sector interval. -/
noncomputable def normalizedIncrementShift (q : ℝ) : ℝ := if 0 ≤ q then q else 1 + q

theorem normalizedIncrementShift_mem {q : ℝ} (hq : -1 / 2 ≤ q ∧ q ≤ 1 / 2) :
    0 ≤ normalizedIncrementShift q ∧ normalizedIncrementShift q < 1 := by
  unfold normalizedIncrementShift
  split_ifs with hq'
  · exact ⟨hq', by linarith [hq.2]⟩
  · exact ⟨by linarith [hq.1], by linarith⟩

theorem normalizedIncrementShift_reflect {q : ℝ} (hq : q ≠ 0) :
    normalizedIncrementShift q + normalizedIncrementShift (-q) = 1 := by
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · rw [normalizedIncrementShift, ite_eq_right (by linarith), normalizedIncrementShift,
      ite_eq_left (by linarith)]
    linarith
  · rw [normalizedIncrementShift, ite_eq_left hq'.le, normalizedIncrementShift,
      ite_eq_right (by linarith)]
    linarith

/-- The real angle interval in Proposition 1.4 picks a single chord-closed integer index. -/
theorem increment_sector_iff_index {n k : ℤ} {q : ℝ}
    (hq : -1 / 2 ≤ q ∧ q ≤ 1 / 2) :
    ((n : ℝ) ≤ (k : ℝ) + q ∧ (k : ℝ) + q < (n : ℝ) + 1) ↔
      k = n + if 0 ≤ q then 0 else 1 := by
  by_cases hq' : 0 ≤ q
  · rw [ite_eq_left hq', add_zero]
    constructor
    · rintro ⟨hlow, hhi⟩
      have hleft : (((n - 1 : ℤ)) : ℝ) < (k : ℝ) := by
        push_cast
        linarith [hq.2]
      have hright : (k : ℝ) < (((n + 1 : ℤ)) : ℝ) := by
        push_cast
        linarith
      have hleftZ : n - 1 < k := by exact_mod_cast hleft
      have hrightZ : k < n + 1 := by exact_mod_cast hright
      omega
    · rintro rfl
      exact ⟨by linarith, by linarith [hq.2]⟩
  · rw [ite_eq_right hq']
    constructor
    · rintro ⟨hlow, hhi⟩
      have hleft : (n : ℝ) < (k : ℝ) := by linarith
      have hright : (k : ℝ) < (((n + 2 : ℤ)) : ℝ) := by
        push_cast
        linarith [hq.1]
      have hleftZ : n < k := by exact_mod_cast hleft
      have hrightZ : k < n + 2 := by exact_mod_cast hright
      omega
    · rintro rfl
      push_cast
      exact ⟨by linarith [hq.1], by linarith⟩

theorem increment_sector_index_abs_ge_two {n : ℤ} (hn : 3 ≤ |n|) (q : ℝ) :
    2 ≤ |n + if 0 ≤ q then 0 else 1| := by
  split_ifs
  · simpa only [add_zero] using (show 2 ≤ |n| by omega)
  · by_cases hn' : 0 ≤ n
    · rw [abs_of_nonneg hn'] at hn
      rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_neg (by omega)] at hn
      rw [abs_of_neg (by omega)]
      omega

#print axioms normalizedIncrementShift_reflect
#print axioms increment_sector_iff_index
#print axioms increment_sector_index_abs_ge_two

end BrownianWinding
