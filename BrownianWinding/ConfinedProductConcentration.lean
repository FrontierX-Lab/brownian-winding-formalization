import BrownianWinding.ConfinedBridgeSupport
import BrownianWinding.MeshSizes
import BrownianWinding.GluedPathSupport
import BrownianWinding.RadiusBound
import BrownianWinding.SupportedBoundedDifferences

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- A short path has the prescribed endpoints and stays inside its confinement disk. -/
def confinedBridgePaths {n : ℕ} (κ : ℝ) (z : Vertices n) (i : Fin (meshSize n)) : Set PlanarPath :=
  {w | (w 0 = z i.castSucc ∧ w 1 = z i.succ) ∧ w ∈ staysIn (confinementDisk κ z i)}

private theorem confinedBridgeLaw_eq_zero_of_null (μ : Measure PlanarPath)
    {n : ℕ} (κ : ℝ) (z : Vertices n) (i : Fin (meshSize n))
    (h : meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) = 0) :
    confinedBridgeLaw μ κ z i = 0 := by
  change _ • (meshBridgeLaw μ z i).restrict (staysIn (confinementDisk κ z i)) = 0
  rw [Measure.restrict_eq_zero.mpr h, smul_zero]

private theorem measurableSet_confinedBridgePaths {n : ℕ} (κ : ℝ) (z : Vertices n)
    (i : Fin (meshSize n)) : MeasurableSet (confinedBridgePaths κ z i) :=
  ((measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const).inter
    (measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const)).inter
      (measurableSet_staysIn_ball _ _)

private theorem ae_mem_confinedBridgePaths (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (κ : ℝ) (z : Vertices n) (i : Fin (meshSize n)) :
    ∀ᵐ w ∂confinedBridgeLaw μ κ z i, w ∈ confinedBridgePaths κ z i :=
  Filter.Eventually.and
    ((confinedBridgeLaw_absolutelyContinuous μ κ z i).ae_le (ae_meshBridgeLaw_endpoints μ hμ z i))
    ((confinedBridgeLaw_absolutelyContinuous_restrict μ κ z i).ae_le
      (ae_restrict_mem (measurableSet_staysIn_ball _ _)))

/-- The confined product law satisfies bounded differences for functions
whose bounds are valid on the endpoint-pinned confined families. -/
theorem confinedProduct_boundedDifferences {n : ℕ} (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (κ : ℝ) (z : Vertices n)
    (f : (Fin (meshSize n) → PlanarPath) → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ w, (∀ i, w i ∈ confinedBridgePaths κ z i) → |f w| ≤ K)
    (d : Fin (meshSize n) → ℝ≥0)
    (hDiff : ∀ i u v, (∀ j, u j ∈ confinedBridgePaths κ z j) →
      (∀ j, v j ∈ confinedBridgePaths κ z j) →
      (∀ j, j ≠ i → u j = v j) → |f u - f v| ≤ (d i : ℝ))
    (a : ℝ) (ha : 0 ≤ a) :
    let P := confinedProductLaw μ κ z
    P {w | a < |f w - ∫ u, f u ∂P|} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * a ^ 2) / ∑ i : Fin (meshSize n), (d i : ℝ) ^ 2)) := by
  classical
  let ν (i : Fin (meshSize n)) := confinedBridgeLaw μ κ z i
  let P := Measure.pi ν
  change P _ ≤ _
  by_cases hPos : ∀ i : Fin (meshSize n),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0
  · letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => probability_confinedBridgeLaw μ hμ κ z i (hPos i)
    exact finite_boundedDifferences_of_ae_mem ν (confinedBridgePaths κ z)
      (measurableSet_confinedBridgePaths κ z) (ae_mem_confinedBridgePaths μ hμ κ z)
      f hf K hK d hDiff a ha
  · push_neg at hPos
    obtain ⟨i, hi⟩ := hPos
    have hZero : ν i = 0 := confinedBridgeLaw_eq_zero_of_null μ κ z i hi
    letI : ∀ j : Fin (meshSize n), IsFiniteMeasure (ν j) := fun j => by
      by_cases h : meshBridgeLaw μ z j (staysIn (confinementDisk κ z j)) = 0
      · rw [show ν j = 0 from confinedBridgeLaw_eq_zero_of_null μ κ z j h]
        infer_instance
      · letI := probability_confinedBridgeLaw μ hμ κ z j h
        infer_instance
    have hP : P = 0 := by
      apply Measure.measure_univ_eq_zero.1
      rw [Measure.pi_univ ν]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hZero])
    simp [hP]

/-- A confined glued path stays within the maximum vertex radius plus one disk radius. -/
theorem pathRadius_glueMesh_le_range_add_radius {n : ℕ} (hn : 0 < n)
    {κ B : ℝ} {z : Vertices n} (hz : GoodMesh κ B z)
    (w : Fin (meshSize n) → PlanarPath) (hw : ∀ i, w i ∈ confinedBridgePaths κ z i) :
    pathRadius (glueMesh z w) ≤ meshRange κ n + meshRadius κ n := by
  have hR : 0 ≤ meshRange κ n := Real.sqrt_nonneg _
  have hρ : 0 ≤ meshRadius κ n := by unfold meshRadius; positivity
  change (⨆ t, ‖glueMesh z w t‖) ≤ _
  rw [← ContinuousMap.norm_eq_iSup_norm]
  apply (ContinuousMap.norm_le (glueMesh z w) (add_nonneg hR hρ)).2
  intro t
  obtain ⟨i, s, hs⟩ := exists_meshCellParameter (meshSize_pos hn) t
  rw [← hs, glueMesh_meshCellParameter z w (fun j => (hw j).1)]
  have hCell : ‖w i s - z i.castSucc‖ < meshRadius κ n := by
    simpa only [dist_eq_norm] using
      (show dist (w i s) (z i.castSucc) < meshRadius κ n from (hw i).2 s)
  calc
    ‖w i s‖ = ‖(w i s - z i.castSucc) + z i.castSucc‖ := by rw [sub_add_cancel]
    _ ≤ ‖w i s - z i.castSucc‖ + ‖z i.castSucc‖ := norm_add_le _ _
    _ ≤ meshRange κ n + meshRadius κ n := by linarith [hz.1 i.castSucc]

#print axioms confinedProduct_boundedDifferences
#print axioms pathRadius_glueMesh_le_range_add_radius

end BrownianWinding
