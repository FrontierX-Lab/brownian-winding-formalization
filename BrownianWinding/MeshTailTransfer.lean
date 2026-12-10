import BrownianWinding.ConfinedConcentration
import BrownianWinding.MeshEstimates
import BrownianWinding.SectorRateCore

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Gluing the cells of a path with their vertices recovers the original path. -/
theorem glueMesh_meshRestriction {n : ℕ} (hn : 0 < meshSize n) (w : PlanarPath) :
    glueMesh (meshVertices w n) (meshRestriction w) = w := by
  have hEnds (i : Fin (meshSize n)) :
      meshRestriction w i 0 = meshVertices w n i.castSucc ∧
        meshRestriction w i 1 = meshVertices w n i.succ := by
    change w (meshCellParameter i 0) = w (meshTime n i.castSucc) ∧
      w (meshCellParameter i 1) = w (meshTime n i.succ)
    constructor
    · congr 1
      apply Subtype.ext
      change ((i.val : ℝ) + ((0 : unitInterval) : ℝ)) / (meshSize n : ℝ) =
        (i.castSucc.val : ℝ) / (meshSize n : ℝ)
      simp
    · congr 1
      apply Subtype.ext
      change ((i.val : ℝ) + ((1 : unitInterval) : ℝ)) / (meshSize n : ℝ) =
        (i.succ.val : ℝ) / (meshSize n : ℝ)
      simp
  ext t
  obtain ⟨i, s, hs⟩ := exists_meshCellParameter hn t
  rw [← hs, glueMesh_meshCellParameter _ _ hEnds] <;> rfl

/-- Gluing is jointly measurable in vertices and cell paths. -/
theorem measurable_glueMesh_joint (n : ℕ) :
    Measurable (fun p : Vertices n × (Fin (meshSize n) → PlanarPath) => glueMesh p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  let Ω := Vertices n × (Fin (meshSize n) → PlanarPath)
  have hz (i : Fin (meshSize n + 1)) : Measurable (fun p : Ω => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hw (i : Fin (meshSize n)) (s : unitInterval) : Measurable (fun p : Ω => p.2 i s) :=
    (ContinuousMap.measurable_eval s).comp ((measurable_pi_apply i).comp measurable_snd)
  have hp : Measurable (fun p : Ω => meshPolygon p.1 t) := by
    change Measurable (fun p : Ω => ∑ i : Fin (meshSize n + 1),
      max 0 (1 - |(meshSize n : ℝ) * (t : ℝ) - (i.val : ℝ)|) • p.1 i)
    exact Finset.measurable_fun_sum _ (fun i _ => (hz i).const_smul
      (max 0 (1 - |(meshSize n : ℝ) * (t : ℝ) - (i.val : ℝ)|)))
  let f (i : Fin (meshSize n)) (p : Ω) : ℂ :=
    let s := cellTime i t
    p.2 i s - ((1 - (s : ℝ)) • p.2 i 0 + (s : ℝ) • p.2 i 1)
  have hf (i : Fin (meshSize n)) : Measurable (f i) := by
    dsimp only [f]
    exact (hw i (cellTime i t)).sub
      (((hw i 0).const_smul (1 - (cellTime i t : ℝ))).add
        ((hw i 1).const_smul ((cellTime i t : ℝ))))
  change Measurable (fun p : Ω => meshPolygon p.1 t + ∑ i, f i p)
  exact hp.add (Finset.measurable_fun_sum _ (fun i _ => hf i))

/-- Combining the conditional mean, confinement comparison, and concentration
on a good mesh gives the original-process estimate at a fixed level. -/
theorem singleLevelTail_of_good_event (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (loop : Bool) {k : ℤ} (hk : 3 ≤ k.natAbs) (c : Convention) {κ B : ℝ} (hκ : 0 < κ)
    (E : Set (Vertices k.natAbs)) (hE : MeasurableSet E) (hGood : ∀ z ∈ E, GoodMesh κ B z)
    {b a η : ℝ} (hb : 0 ≤ b) (ha : 0 < a) (hη : 0 ≤ η) (hη₁ : η < 1)
    (hMean : ∀ z ∈ E, |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k - 1| ≤ b)
    (hExit : ∀ z ∈ E, ∀ i : Fin (meshSize k.natAbs),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    P {w | b + a < |areaError c 1 k w|} ≤
      P ((fun w => meshVertices w k.natAbs) ⁻¹' E)ᶜ +
        ENNReal.ofReal ((meshSize k.natAbs : ℝ) * η +
          2 * Real.exp (-(a ^ 2 * meshSize k.natAbs) /
            (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * (meshRange κ k.natAbs) ^ 4))) := by
  classical
  let n := k.natAbs
  let V (w : PlanarPath) := meshVertices w n
  let P := if loop then bridgeLaw μ 1 0 0 else μ
  let Z := Measure.map V P
  let J := 2 * Real.exp (-(a ^ 2 * meshSize n) /
    (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * (meshRange κ n) ^ 4))
  let U := (meshSize n : ℝ) * η + J
  let S := {w : PlanarPath | b + a < |areaError c 1 k w|}
  let G (z : Vertices n) := (glueMesh z) ⁻¹' S
  let F (z : Vertices n) (w : Fin (meshSize n) → PlanarPath) := (G z).indicator (fun _ => (1 : ℝ)) w
  letI : IsProbabilityMeasure μ := hμ.probability
  letI : IsProbabilityMeasure P := by
    cases loop
    · exact hμ.probability
    · exact (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2
        hμ.probability
  have hV : Measurable V := measurable_meshVertices n
  letI : IsProbabilityMeasure Z := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have hS : MeasurableSet S := by
    have hError : Measurable (areaError c 1 k) := by
      unfold areaError
      exact ((measurable_const (a := 2 * Real.pi * (k : ℝ) ^ 2)).mul
        (measurable_sectorArea c k)).sub (measurable_const (a := (1 : ℝ)))
    exact measurableSet_lt (measurable_const (a := b + a))
      (by simpa only [Real.norm_eq_abs] using hError.norm)
  have hG (z : Vertices n) : MeasurableSet (G z) := hS.preimage (measurable_glueMesh z)
  have hF : Measurable (fun p : Vertices n × (Fin (meshSize n) → PlanarPath) => F p.1 p.2) := by
    change Measurable (((fun p : Vertices n × (Fin (meshSize n) → PlanarPath) =>
      glueMesh p.1 p.2) ⁻¹' S).indicator (fun _ => (1 : ℝ)))
    exact measurable_const.indicator (hS.preimage (measurable_glueMesh_joint n))
  have hFBound : ∃ K : ℝ, ∀ z w, |F z w| ≤ K := by
    refine ⟨1, ?_⟩
    intro z w
    by_cases hw : w ∈ G z <;> simp [F, hw]
  have hn : 0 < n := by omega
  have hBack : (fun w => F (V w) (meshRestriction w)) = S.indicator (fun _ => (1 : ℝ)) := by
    funext w
    have hw : meshRestriction w ∈ G (V w) ↔ w ∈ S := by
      change glueMesh (meshVertices w n) (meshRestriction w) ∈ S ↔ w ∈ S
      rw [glueMesh_meshRestriction (meshSize_pos hn)]
    change (G (V w)).indicator (fun _ => (1 : ℝ)) (meshRestriction w) =
      S.indicator (fun _ => (1 : ℝ)) w
    by_cases h : w ∈ S
    · rw [Set.indicator_of_mem (hw.mpr h), Set.indicator_of_mem h]
    · have hG' : meshRestriction w ∉ G (V w) := fun hg => h (hw.mp hg)
      rw [Set.indicator_of_notMem hG', Set.indicator_of_notMem h]
  let K (z : Vertices n) := (Measure.pi (meshBridgeLaw μ z)).real (G z)
  have hEquality : P.real S = ∫ z, K z ∂Z := by
    have h := meshBridgeDisintegration μ hμ n hk loop F hF hFBound
    change (∫ w, F (V w) (meshRestriction w) ∂P) =
      ∫ z, (∫ w, F z w ∂Measure.pi (meshBridgeLaw μ z)) ∂Z at h
    rw [hBack, integral_indicator_const (1 : ℝ) hS, smul_eq_mul, mul_one] at h
    refine h.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    change (∫ w, (G z).indicator (fun _ => (1 : ℝ)) w ∂Measure.pi (meshBridgeLaw μ z)) = K z
    rw [integral_indicator_const (1 : ℝ) (hG z), smul_eq_mul, mul_one] <;> rfl
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hU : 0 ≤ U := by unfold U J; positivity
  have hK (z : Vertices n) (hz : z ∈ E) : K z ≤ U := by
    let L (i : Fin (meshSize n)) := meshBridgeLaw μ z i
    let D (i : Fin (meshSize n)) := staysIn (confinementDisk κ z i)
    letI : ∀ i, IsProbabilityMeasure (L i) := fun i => probability_meshBridgeLaw μ hμ z i
    have hPos (i : Fin (meshSize n)) : L i (D i) ≠ 0 := by
      intro hi
      have hMass := measure_add_measure_compl (μ := L i) (measurableSet_staysIn_ball
        (z i.castSucc) (meshRadius κ n))
      change L i (D i) + L i (D i)ᶜ = _ at hMass
      rw [hi, zero_add, measure_univ] at hMass
      have he : (ENNReal.ofReal η) < 1 := by
        simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hη₁
      have hex : L i (D i)ᶜ ≤ ENNReal.ofReal η := hExit z hz i
      rw [hMass] at hex
      exact (not_le_of_gt he) hex
    have hTransfer := confinedProduct_event_error μ hμ z κ (G z) (hG z) hPos
    have hMass : ∑ i, (L i).real (D i)ᶜ ≤ (meshSize n : ℝ) * η := by
      calc
        _ ≤ ∑ _i : Fin (meshSize n), η := Finset.sum_le_sum (fun i _ => by
          simpa only [Measure.real, ENNReal.toReal_ofReal hη] using
            ENNReal.toReal_mono ENNReal.ofReal_ne_top (hExit z hz i))
        _ = _ := by simp [nsmul_eq_mul]
    let H := {w | a < |2 * Real.pi * (k : ℝ) ^ 2 *
        (sectorArea c (glueMesh z w) k - confinedAreaMean μ κ z c k)|}
    have hSub : G z ⊆ H := by
      intro w hw
      change b + a < |2 * Real.pi * (k : ℝ) ^ 2 * sectorArea c (glueMesh z w) k - 1| at hw
      change a < |2 * Real.pi * (k : ℝ) ^ 2 *
        (sectorArea c (glueMesh z w) k - confinedAreaMean μ κ z c k)|
      rw [mul_sub]
      have ht := abs_sub_le (2 * Real.pi * (k : ℝ)^2 * sectorArea c (glueMesh z w) k)
        (2 * Real.pi * (k : ℝ)^2 * confinedAreaMean μ κ z c k) 1
      linarith only [ht, hMean z hz, hw]
    have hConc := confinedConcentration hk μ hμ hκ z (hGood z hz) c a ha
    have hProb : (confinedProductLaw μ κ z).real (G z) ≤ J := by
      have h : confinedProductLaw μ κ z (G z) ≤ ENNReal.ofReal J :=
        (measure_mono hSub).trans hConc
      change (confinedProductLaw μ κ z (G z)).toReal ≤ J
      simpa only [ENNReal.toReal_ofReal hJ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    have hDiff := (le_abs_self _).trans (hTransfer.trans hMass)
    change K z - (confinedProductLaw μ κ z).real (G z) ≤ _ at hDiff
    linarith only [hProb, hDiff, show U = (meshSize n : ℝ) * η + J by rfl]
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
