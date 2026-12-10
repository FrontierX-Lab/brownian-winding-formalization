import BrownianWinding.GaussianWalkLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Logic.Equiv.Fin.Basic

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Concatenating two lists of independent unit steps gives the unit-step product
measure on the joined list. -/
noncomputable def gaussianWalkAppend (A B : ℕ) :
    ((Fin A → ℂ) × (Fin B → ℂ)) ≃ᵐ (Fin (A + B) → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin A ⊕ Fin B => ℂ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (A + B) => ℂ) finSumFinEquiv)

theorem gaussianWalkAppend_apply {A B : ℕ} (u : Fin A → ℂ) (v : Fin B → ℂ) :
    gaussianWalkAppend A B (u, v) = Fin.append u v := by
  funext i
  have hEval (s : Fin A ⊕ Fin B) :
      gaussianWalkAppend A B (u, v) (finSumFinEquiv s) =
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin A ⊕ Fin B => ℂ)).symm (u, v) s := by
    rw [gaussianWalkAppend, MeasurableEquiv.coe_trans, Function.comp_apply,
      MeasurableEquiv.piCongrLeft_apply_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, ← finSumFinEquiv_apply_left, hEval]
    rfl
  · rw [Fin.append_right, ← finSumFinEquiv_apply_right, hEval]
    rfl

theorem measurePreserving_gaussianWalkAppend (A B : ℕ) :
    MeasurePreserving (gaussianWalkAppend A B)
      ((gaussianWalkLaw A).prod (gaussianWalkLaw B)) (gaussianWalkLaw (A + B)) := by
  have := gaussianIncrement_isGaussian 1
  exact (measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : Fin A ⊕ Fin B => ℂ) (fun _ => gaussianIncrement 1)).trans
    (measurePreserving_piCongrLeft (α := fun _ : Fin (A + B) => ℂ)
      (fun _ => gaussianIncrement 1) finSumFinEquiv)

theorem gaussianWalkPosition_append_left {A B : ℕ} (x : ℂ) (u : Fin A → ℂ) (v : Fin B → ℂ)
    {j : ℕ} (hj : j ≤ A) :
    gaussianWalkPosition x (Fin.append u v) j = gaussianWalkPosition x u j := by
  unfold gaussianWalkPosition
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right,
    show ∀ i : Fin B, ¬A + i.val < j from fun i => by have := hj; omega,
    if_false, Finset.sum_const_zero, add_zero]

theorem gaussianWalkPosition_append_right {A B : ℕ} (x : ℂ)
    (u : Fin A → ℂ) (v : Fin B → ℂ) (j : ℕ) :
    gaussianWalkPosition x (Fin.append u v) (A + j) =
      gaussianWalkPosition (gaussianWalkPosition x u A) v j := by
  unfold gaussianWalkPosition
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.append_left, Fin.append_right,
    show ∀ i : Fin A, i.val < A + j from fun i => by have := i.isLt; omega,
    Nat.add_lt_add_iff_left, Fin.isLt, if_true, add_assoc]

/-- The bounded finite occupation functional whose expectation is the walk potential. -/
noncomputable def walkOccupation {T : ℕ} (f : ℂ → ℝ) (x : ℂ) (v : Fin T → ℂ) : ℝ :=
  ∑ j : Fin T, f (gaussianWalkPosition x v j.val)

theorem measurable_walkOccupation_joint {T : ℕ} {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℂ × (Fin T → ℂ) => walkOccupation f p.1 p.2) := by
  unfold walkOccupation
  apply Finset.measurable_fun_sum
  intro j _
  apply hf.comp
  unfold gaussianWalkPosition
  apply measurable_fst.add
  apply Finset.measurable_fun_sum
  intro i _
  by_cases h : i.val < j.val
  · simp only [if_pos h]
    exact (measurable_pi_apply i).comp measurable_snd
  · simpa only [if_neg h] using
      (measurable_const : Measurable fun _ : ℂ × (Fin T → ℂ) => (0 : ℂ))

theorem measurable_walkOccupation {T : ℕ} {f : ℂ → ℝ} (hf : Measurable f) (x : ℂ) :
    Measurable (walkOccupation (T := T) f x) :=
  (measurable_walkOccupation_joint hf).comp (measurable_const.prodMk measurable_id)

theorem walkOccupation_nonneg_le {T : ℕ} (f : ℂ → ℝ)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (x : ℂ) (v : Fin T → ℂ) :
    0 ≤ walkOccupation f x v ∧ walkOccupation f x v ≤ (T : ℝ) := by
  unfold walkOccupation
  constructor
  · exact Finset.sum_nonneg (fun _ _ => (hf _).1)
  · simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T)))
      (f := fun i => f (gaussianWalkPosition x v i.val)) (g := fun _ => (1 : ℝ))
      (fun _ _ => (hf _).2))

theorem walkOccupation_append {A B : ℕ} (f : ℂ → ℝ) (x : ℂ)
    (u : Fin A → ℂ) (v : Fin B → ℂ) :
    walkOccupation f x (Fin.append u v) =
      walkOccupation f x u + walkOccupation f (gaussianWalkPosition x u A) v := by
  unfold walkOccupation
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => congrArg f (gaussianWalkPosition_append_left x u v i.isLt.le)
  · exact Finset.sum_congr rfl fun i _ => congrArg f (gaussianWalkPosition_append_right x u v i.val)

/-- Growing the walk horizon only increases the nonnegative occupation potential. -/
theorem walkPotential_mono_time {f : ℂ → ℝ} (hf : Measurable f)
    (hBounds : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (x : ℂ) {A T : ℕ} (hAT : A ≤ T) :
    walkPotential A f x ≤ walkPotential T f x := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hAT
  have := gaussianWalkLaw_isProbabilityMeasure A
  have := gaussianWalkLaw_isProbabilityMeasure B
  have := gaussianWalkLaw_isProbabilityMeasure (A + B)
  change (∫ u, walkOccupation f x u ∂gaussianWalkLaw A) ≤
    ∫ w, walkOccupation f x w ∂gaussianWalkLaw (A + B)
  rw [← (measurePreserving_gaussianWalkAppend A B).integral_comp']
  have hfirst : Integrable (fun p : (Fin A → ℂ) × (Fin B → ℂ) => walkOccupation f x p.1)
      ((gaussianWalkLaw A).prod (gaussianWalkLaw B)) := by
    apply (integrable_const (A : ℝ)).mono'
      ((measurable_walkOccupation hf x).comp measurable_fst).aestronglyMeasurable
    exact ae_of_all _ fun p => by
      have h := walkOccupation_nonneg_le f hBounds x p.1
      change ‖walkOccupation f x p.1‖ ≤ _
      rw [Real.norm_of_nonneg h.1]
      exact h.2
  have htotal : Integrable (fun p => walkOccupation f x (gaussianWalkAppend A B p))
      ((gaussianWalkLaw A).prod (gaussianWalkLaw B)) := by
    apply (integrable_const ((A + B : ℕ) : ℝ)).mono'
      ((measurable_walkOccupation hf x).comp (gaussianWalkAppend A B).measurable).aestronglyMeasurable
    exact ae_of_all _ fun p => by
      have h := walkOccupation_nonneg_le f hBounds x (gaussianWalkAppend A B p)
      change ‖walkOccupation f x (gaussianWalkAppend A B p)‖ ≤ _
      rw [Real.norm_of_nonneg h.1]
      exact h.2
  calc
    _ = ∫ p : (Fin A → ℂ) × (Fin B → ℂ), walkOccupation f x p.1
        ∂(gaussianWalkLaw A).prod (gaussianWalkLaw B) := by
      rw [integral_fun_fst, probReal_univ, one_smul]
    _ ≤ _ := integral_mono hfirst htotal (by
      rintro ⟨u, v⟩
      change walkOccupation f x u ≤ walkOccupation f x (gaussianWalkAppend A B (u, v))
      rw [gaussianWalkAppend_apply, walkOccupation_append]
      exact le_add_of_nonneg_right (walkOccupation_nonneg_le f hBounds _ _).1)

#print axioms measurePreserving_gaussianWalkAppend
#print axioms walkPotential_mono_time

end BrownianWinding
