import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace BrownianWinding

open scoped BigOperators

/-- The ordered sum inequality in the discrete Kac argument. The suffix starts
at the chosen time, so it also accounts for repeated time indices. -/
theorem finset_sum_pow_succ_le_suffix {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    (∑ i ∈ S, f i) ^ (k + 1) ≤
      ((k : ℝ) + 1) * ∑ i ∈ S, f i * (∑ j ∈ S.filter (i ≤ ·), f j) ^ k := by
  classical
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (ha _ h)
    let X := ∑ i ∈ S, f i
    let Y := f a + X
    have hX : 0 ≤ X := Finset.sum_nonneg (fun i _ => hf i)
    have hXY : X ≤ Y := le_add_of_nonneg_left (hf a)
    have hY : 0 ≤ Y := hX.trans hXY
    have hA : (insert a S).filter (a ≤ ·) = insert a S := by
      apply Finset.filter_true_of_mem
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact (ha i hi).le
    have hB (i : ι) (hi : i ∈ S) : (insert a S).filter (i ≤ ·) = S.filter (i ≤ ·) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hj, hij⟩
        · exact False.elim ((not_le_of_gt (ha i hi)) hij)
        · exact ⟨hj, hij⟩
      · exact fun hj => ⟨Or.inr hj.1, hj.2⟩
    have hdiff :
        Y ^ (k + 1) - X ^ (k + 1) ≤ ((k : ℝ) + 1) * (f a * Y ^ k) := by
      have hp : X ^ (k + 1) ≤ Y ^ (k + 1) := pow_le_pow_left₀ hX hXY _
      have hdiff₀ : 0 ≤ Y ^ (k + 1) - X ^ (k + 1) := sub_nonneg.mpr hp
      have hdiffY : Y - X = f a := add_sub_cancel_right _ _
      have h := abs_pow_sub_pow_le (a := Y) (b := X) (n := k + 1)
      rw [abs_of_nonneg hdiff₀, hdiffY, abs_of_nonneg (hf a),
        abs_of_nonneg hX, abs_of_nonneg hY, max_eq_left hXY, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one] at h
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    have hs :
        (∑ i ∈ S, f i * (∑ j ∈ (insert a S).filter (i ≤ ·), f j) ^ k) =
        ∑ i ∈ S, f i * (∑ j ∈ S.filter (i ≤ ·), f j) ^ k := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hB i hi]
    rw [Finset.sum_insert haS, Finset.sum_insert haS, hA, Finset.sum_insert haS, hs]
    change Y ^ (k + 1) ≤ ((k : ℝ) + 1) *
      (f a * Y ^ k + ∑ i ∈ S, f i * (∑ j ∈ S.filter (i ≤ ·), f j) ^ k)
    rw [mul_add]
    exact (sub_le_iff_le_add.mp hdiff).trans (add_le_add_right ih _)

#print axioms finset_sum_pow_succ_le_suffix

end BrownianWinding
