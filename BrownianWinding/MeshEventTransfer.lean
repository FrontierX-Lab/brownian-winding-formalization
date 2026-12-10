import BrownianWinding.MeshTailTransfer
import BrownianWinding.ConfinedConditionalMean

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Transfer a measurable event of the glued path from the confined mesh
products, using one sum of exit probabilities. -/
theorem meshEvent_le_of_confinedProducts (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (loop : Bool) {n : ℕ} (hn : 3 ≤ n) {κ : ℝ}
    (E : Set (Vertices n)) (hE : MeasurableSet E) (S : Set PlanarPath) (hS : MeasurableSet S)
    {η J : ℝ} (hη : 0 ≤ η) (hη₁ : η < 1) (hJ : 0 ≤ J)
    (hExit : ∀ z ∈ E, ∀ i : Fin (meshSize n),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η)
    (hConfined : ∀ z ∈ E, (confinedProductLaw μ κ z).real ((glueMesh z) ⁻¹' S) ≤ J) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    P S ≤ P ((fun w => meshVertices w n) ⁻¹' E)ᶜ +
      ENNReal.ofReal ((meshSize n : ℝ) * η + J) := by
  classical
  let V (w : PlanarPath) := meshVertices w n
  let P := if loop then bridgeLaw μ 1 0 0 else μ
  let Z := Measure.map V P
  let U := (meshSize n : ℝ) * η + J
  let G (z : Vertices n) := (glueMesh z) ⁻¹' S
  let F (z : Vertices n) (w : Fin (meshSize n) → PlanarPath) :=
    (G z).indicator (fun _ => (1 : ℝ)) w
  letI : IsProbabilityMeasure μ := hμ.probability
  letI : IsProbabilityMeasure P := by
    cases loop
    · exact hμ.probability
    · exact (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2
        hμ.probability
  have hV : Measurable V := measurable_meshVertices n
  letI : IsProbabilityMeasure Z := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have hG (z : Vertices n) : MeasurableSet (G z) := hS.preimage (measurable_glueMesh z)
  have hF : Measurable (fun p : Vertices n × (Fin (meshSize n) → PlanarPath) => F p.1 p.2) := by
    change Measurable (((fun p : Vertices n × (Fin (meshSize n) → PlanarPath) =>
      glueMesh p.1 p.2) ⁻¹' S).indicator (fun _ => (1 : ℝ)))
    exact measurable_const.indicator (hS.preimage (measurable_glueMesh_joint n))
  have hFBound : ∃ K : ℝ, ∀ z w, |F z w| ≤ K := by
    refine ⟨1, ?_⟩
    intro z w
    by_cases hw : w ∈ G z <;> simp [F, hw]
  have hBack : (fun w => F (V w) (meshRestriction w)) = S.indicator (fun _ => (1 : ℝ)) := by
    funext w
    have hw : meshRestriction w ∈ G (V w) ↔ w ∈ S := by
      change glueMesh (meshVertices w n) (meshRestriction w) ∈ S ↔ w ∈ S
      rw [glueMesh_meshRestriction (meshSize_pos (show 0 < n by omega))]
    change (G (V w)).indicator (fun _ => (1 : ℝ)) (meshRestriction w) =
      S.indicator (fun _ => (1 : ℝ)) w
    by_cases h : w ∈ S
    · rw [Set.indicator_of_mem (hw.mpr h), Set.indicator_of_mem h]
    · have hG' : meshRestriction w ∉ G (V w) := fun hg => h (hw.mp hg)
      rw [Set.indicator_of_notMem hG', Set.indicator_of_notMem h]
  let K (z : Vertices n) := (Measure.pi (meshBridgeLaw μ z)).real (G z)
  have hEquality : P.real S = ∫ z, K z ∂Z := by
    have h := meshBridgeDisintegration μ hμ n hn loop F hF hFBound
    change (∫ w, F (V w) (meshRestriction w) ∂P) =
      ∫ z, (∫ w, F z w ∂Measure.pi (meshBridgeLaw μ z)) ∂Z at h
    rw [hBack, integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one] at h
    refine h.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    change (∫ w, (G z).indicator (fun _ => (1 : ℝ)) w ∂Measure.pi (meshBridgeLaw μ z)) = K z
    rw [integral_indicator_const (1 : ℝ) (hG z), smul_eq_mul, mul_one] <;> rfl
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hK (z : Vertices n) (hz : z ∈ E) : K z ≤ U := by
    have hPos (i : Fin (meshSize n)) :
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0 :=
      confinement_mass_ne_zero μ hμ κ z i hη₁ (hExit z hz i)
    have hTransfer := confinedProduct_event_error μ hμ z κ (G z) (hG z) hPos
    have hMass : (∑ i : Fin (meshSize n),
        (meshBridgeLaw μ z i).real (staysIn (confinementDisk κ z i))ᶜ) ≤ (meshSize n : ℝ) * η := by
      calc
        _ ≤ ∑ _i : Fin (meshSize n), η := Finset.sum_le_sum (fun i _ => by
          simpa only [Measure.real, ENNReal.toReal_ofReal hη] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hExit z hz i))
        _ = _ := by simp [nsmul_eq_mul]
    have hDiff := (le_abs_self _).trans (hTransfer.trans hMass)
    change K z - (confinedProductLaw μ κ z).real (G z) ≤ _ at hDiff
    have hHere := hConfined z hz
    change (confinedProductLaw μ κ z).real (G z) ≤ J at hHere
    change K z ≤ (meshSize n : ℝ) * η + J
    linarith only [hHere, hDiff]
  have hInt : Integrable (Eᶜ.indicator (fun _ => (1 : ℝ))) Z :=
    (integrable_indicator_iff hE.compl).2 (integrable_const _)
  have hUpper : (∫ z, K z ∂Z) ≤ U + Z.real Eᶜ := by
    calc
      _ ≤ ∫ z, U + Eᶜ.indicator (fun _ => (1 : ℝ)) z ∂Z := by
        apply integral_mono_of_nonneg (ae_of_all _ fun z => (show 0 ≤ K z from ENNReal.toReal_nonneg))
          ((integrable_const U).add hInt)
        apply ae_of_all
        intro z
        change K z ≤ U + Eᶜ.indicator (fun _ => (1 : ℝ)) z
        by_cases hz : z ∈ E
        · rw [Set.indicator_of_notMem (show z ∉ Eᶜ from fun h => h hz), add_zero]
          exact hK z hz
        · rw [Set.indicator_of_mem (show z ∈ Eᶜ from hz)]
          letI : ∀ i, IsProbabilityMeasure (meshBridgeLaw μ z i) :=
            fun i => probability_meshBridgeLaw μ hμ z i
          have hOne : K z ≤ 1 := measureReal_le_one (μ := Measure.pi (meshBridgeLaw μ z))
          exact hOne.trans (le_add_of_nonneg_left hU)
      _ = _ := by
        rw [integral_add (integrable_const U) hInt,
          integral_indicator_const (1 : ℝ) hE.compl, smul_eq_mul, mul_one]
        simp
  have hZ : Z.real Eᶜ = P.real (V ⁻¹' E)ᶜ := by
    unfold Z Measure.real
    rw [Measure.map_apply hV hE.compl, preimage_compl]
  have hLift (A : Set PlanarPath) : ENNReal.ofReal (P.real A) = P A :=
    ENNReal.ofReal_toReal (measure_ne_top P A)
  change P S ≤ P (V ⁻¹' E)ᶜ + ENNReal.ofReal U
  calc
    _ = ENNReal.ofReal (P.real S) := (hLift S).symm
    _ ≤ ENNReal.ofReal (U + Z.real Eᶜ) := ENNReal.ofReal_le_ofReal (hEquality.trans_le hUpper)
    _ = _ := by
      rw [ENNReal.ofReal_add hU (show 0 ≤ Z.real Eᶜ from ENNReal.toReal_nonneg), hZ, hLift, add_comm]

end BrownianWinding
