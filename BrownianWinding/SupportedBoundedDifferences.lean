import BrownianWinding.BoundedDifferences

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- Bounds and coordinate oscillations need only hold on the product of
measurable coordinate sets of full probability. -/
theorem finite_boundedDifferences_of_ae_mem {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
    (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (D : ∀ i, Set (Ω i)) (hD : ∀ i, MeasurableSet (D i))
    (hDae : ∀ i, ∀ᵐ w ∂ν i, w ∈ D i)
    (f : (∀ i, Ω i) → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ w, (∀ i, w i ∈ D i) → |f w| ≤ K)
    (d : Fin n → ℝ≥0)
    (hDiff : ∀ (i : Fin n) (u v : ∀ j, Ω j),
      (∀ j, u j ∈ D j) → (∀ j, v j ∈ D j) →
      (∀ j, j ≠ i → u j = v j) → |f u - f v| ≤ (d i : ℝ))
    (a : ℝ) (ha : 0 ≤ a) :
    Measure.pi ν {w | a < |f w - ∫ u, f u ∂Measure.pi ν|} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * a ^ 2) / ∑ i : Fin n, (d i : ℝ) ^ 2)) := by
  classical
  let P := Measure.pi ν
  choose b hb using fun i => Filter.Eventually.exists (hDae i)
  let r (i : Fin n) (w : Ω i) := if w ∈ D i then w else b i
  let q (w : ∀ i, Ω i) (i : Fin n) := r i (w i)
  have hr (i : Fin n) : Measurable (r i) := by
    dsimp only [r]
    exact Measurable.ite (hD i) measurable_id
      (show Measurable (fun _ : Ω i => b i) from measurable_const)
  have hqMeas : Measurable q := Measurable.of_eval fun i =>
    (hr i).comp (measurable_pi_apply i)
  have hq_mem (w : ∀ i, Ω i) (i : Fin n) : q w i ∈ D i := by
    by_cases hw : w i ∈ D i
    · simpa [q, r, hw] using hw
    · simpa [q, r, hw] using hb i
  have hqDiff (i : Fin n) (u v : ∀ j, Ω j) (hSame : ∀ j, j ≠ i → u j = v j)
      (j : Fin n) (hj : j ≠ i) : q u j = q v j :=
    congrArg (r j) (hSame j hj)
  have hqAE : ∀ᵐ w ∂P, q w = w := by
    have hAll : ∀ᵐ w ∂P, ∀ i, w i ∈ D i := by
      rw [ae_all_iff]
      intro i
      exact (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hDae i)
    filter_upwards [hAll] with w hw
    exact funext fun i => by simp only [q, r, if_pos (hw i)]
  let g := f ∘ q
  have hgEq : g =ᵐ[P] f := by
    filter_upwards [hqAE] with w hw
    exact congrArg f hw
  have hEvent : {w | a < |g w - ∫ u, g u ∂P|} =ᵐ[P]
      {w | a < |f w - ∫ u, f u ∂P|} := by
    filter_upwards [hgEq] with w hw
    change (a < |g w - ∫ u, g u ∂P|) = (a < |f w - ∫ u, f u ∂P|)
    rw [hw, integral_congr_ae hgEq]
  have h := finite_boundedDifferences ν g (hf.comp hqMeas) K
    (fun w => hK (q w) (hq_mem w)) d
    (fun i u v hSame => hDiff i (q u) (q v) (hq_mem u) (hq_mem v) (hqDiff i u v hSame)) a ha
  rw [measure_congr hEvent] at h
  exact h

#print axioms finite_boundedDifferences_of_ae_mem

end BrownianWinding
