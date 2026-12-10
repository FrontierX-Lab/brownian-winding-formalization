import BrownianWinding.WeightedSectorError
import BrownianWinding.WeightedConditionalMean
import BrownianWinding.MeshEventTransfer
import BrownianWinding.MeshGoodOrigin
import BrownianWinding.MeshTailScales
import BrownianWinding.GluedPieces

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- On the confined bridge products, the actual occupation of the glued path
obeys the deterministic Riemann sum estimate with the prescribed vertices. -/
theorem meshOccupation_glueMesh_close_of_confined {n : ℕ} (hn : 0 < n)
    (κ : ℝ) (z : Vertices n) (w : Fin (meshSize n) → PlanarPath)
    (hw : ∀ i, w i ∈ confinedBridgePaths κ z i)
    (f : ℂ →ᵇ ℝ) {L : ℝ≥0} (hL : LipschitzWith L f) :
    |(∫ y, f y ∂occupationMeasure 1 (glueMesh z w)) - meshOccupationSum f z| ≤
      (L : ℝ) * meshRadius κ n := by
  have hEnds (i : Fin (meshSize n)) : w i 0 = z i.castSucc ∧ w i 1 = z i.succ := (hw i).1
  have hVertex (i : Fin (meshSize n)) :
      meshVertices (glueMesh z w) n i.castSucc = z i.castSucc := by
    have hTime : meshCellParameter i 0 = meshTime n i.castSucc := by
      apply Subtype.ext
      change ((i.val : ℝ) + ((0 : unitInterval) : ℝ)) / (meshSize n : ℝ) =
        (i.castSucc.val : ℝ) / (meshSize n : ℝ)
      simp
    change glueMesh z w (meshTime n i.castSucc) = z i.castSucc
    rw [← hTime, glueMesh_meshCellParameter z w hEnds]
    exact (hEnds i).1
  have hCell (i : Fin (meshSize n)) : meshRestriction (glueMesh z w) i = w i := by
    ext t
    change glueMesh z w (meshCellParameter i t) = w i t
    exact glueMesh_meshCellParameter z w hEnds i t
  have hStays (i : Fin (meshSize n)) : meshRestriction (glueMesh z w) i ∈
      staysIn (Metric.ball (meshVertices (glueMesh z w) n i.castSucc) (meshRadius κ n)) := by
    rw [hCell i, hVertex i]
    exact (hw i).2
  have hSum : meshOccupationSum f (meshVertices (glueMesh z w) n) = meshOccupationSum f z := by
    unfold meshOccupationSum
    simp_rw [hVertex]
  have hρ : 0 ≤ meshRadius κ n := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← hSum]
  exact meshOccupation_close_of_staysIn (meshSize_pos hn) hρ hStays f hL

/-- Weighted concentration at a fixed signed level on the original path law.
The actual occupation on confined paths is compared before transferring the
single tail event. -/
theorem weightedSectorTail_of_good_event (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (loop : Bool) {k : ℤ} (hk : 3 ≤ k.natAbs) (c : Convention) {κ B : ℝ} (hκ : 0 < κ)
    (E : Set (Vertices k.natAbs)) (hE : MeasurableSet E) (hGood : ∀ z ∈ E, GoodMesh κ B z)
    (f : ℂ →ᵇ ℝ) {L : ℝ≥0} (hL : LipschitzWith L f)
    {M : ℝ} (hM : 0 < M) (hf : ∀ y, |f y| ≤ M)
    {b a η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hη₁ : η < 1)
    (hMean : ∀ z ∈ E, |confinedWeightedMean μ κ z c k f - meshOccupationSum f z| ≤ b)
    (hExit : ∀ z ∈ E, ∀ i : Fin (meshSize k.natAbs),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    P {w | b + (L : ℝ) * meshRadius κ k.natAbs + a < |weightedSectorError c 1 f k w|} ≤
      P ((fun w => meshVertices w k.natAbs) ⁻¹' E)ᶜ +
        ENNReal.ofReal ((meshSize k.natAbs : ℝ) * η +
          2 * Real.exp (-(a ^ 2 * (meshSize k.natAbs : ℝ)) /
            (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * (meshRange κ k.natAbs) ^ 4))) := by
  let n := k.natAbs
  let ρ := meshRadius κ n
  let J := 2 * Real.exp (-(a ^ 2 * (meshSize n : ℝ)) /
    (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * (meshRange κ n) ^ 4))
  let S : Set PlanarPath := {w | b + (L : ℝ) * ρ + a < |weightedSectorError c 1 f k w|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (by simpa only [Real.norm_eq_abs] using (measurable_weightedSectorError c 1 f k).norm)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  refine meshEvent_le_of_confinedProducts μ hμ loop hk E hE S hS hη hη₁ hJ hExit ?_
  intro z hz
  let Q := confinedProductLaw μ κ z
  let F (w : Fin (meshSize n) → PlanarPath) := ∫ y, f y ∂sectorMeasure c (glueMesh z w) k
  let mean := confinedWeightedMean μ κ z c k f
  let R := meshOccupationSum f z
  let G := (glueMesh z) ⁻¹' S
  let H := {w | a < |F w - mean|}
  have hPos (i : Fin (meshSize n)) : meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0 :=
    confinement_mass_ne_zero μ hμ κ z i hη₁ (hExit z hz i)
  have hSupp : ∀ᵐ w ∂Q, ∀ i, w i ∈ confinedBridgePaths κ z i :=
    ae_confinedProductLaw_mem_bridgePaths μ hμ κ z hPos
  have hSub : G ≤ᵐ[Q] H := by
    filter_upwards [hSupp] with w hw
    intro hwG
    let O := ∫ y, f y ∂occupationMeasure 1 (glueMesh z w)
    have hOcc : |O - R| ≤ (L : ℝ) * ρ :=
      meshOccupation_glueMesh_close_of_confined (show 0 < n by omega) κ z w hw f hL
    have hwG' : b + (L : ℝ) * ρ + a < |F w - O| := hwG
    have hOcc' : |R - O| ≤ (L : ℝ) * ρ := by rwa [abs_sub_comm]
    change a < |F w - mean|
    linarith only [abs_sub_le (F w) mean O, abs_sub_le mean R O, hMean z hz, hOcc', hwG']
  have hConc : Q H ≤ ENNReal.ofReal J :=
    confinedWeightedConcentration hk μ hμ hκ z (hGood z hz) c f f.continuous.measurable hM hf a ha
  change (Q G).toReal ≤ J
  rw [← ENNReal.toReal_ofReal hJ]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono_ae hSub).trans hConc)

private theorem weightedMeshConcentrationScale {κ M : ℝ} (hκ : 0 < κ) (hM : 0 < M)
    {k : ℤ} (hk : 3 ≤ k.natAbs) :
    (k.natAbs : ℝ) ^ 4 * (Real.log k.natAbs) ^ 24 / (2 * Real.pi ^ 4 * κ ^ 2 * M ^ 2) ≤
      sectorRate k.natAbs ^ 2 * (meshSize k.natAbs : ℝ) /
        (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * (meshRange κ k.natAbs) ^ 4) := by
  have h := div_le_div_of_nonneg_right (meshConcentrationScale hκ hk) (sq_nonneg M)
  simp only [div_div] at h
  refine h.trans ?_
  rw [show (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * (meshRange κ k.natAbs) ^ 4) * M ^ 2 =
    2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * (meshRange κ k.natAbs) ^ 4 by ring]

/-- The original-law weighted tail of §8, using the exact polygon winding
estimate as its remaining upstream geometric input. -/
theorem weightedSectorTail_of_winding (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hWinding : MeshWindingTail μ) :
    ∀ (c : Convention) (loop : Bool) (f : BoundedContinuousFunction ℂ ℝ)
      (L : ℝ≥0), LipschitzWith L f → ∀ β : ℝ, 0 < β → ∃ C > 0, ∀ n : ℤ,
        3 ≤ n.natAbs →
        let P := if loop then bridgeLaw μ 1 0 0 else μ
        P {w | C * sectorRate n.natAbs < |weightedSectorError c 1 f n w|} ≤
          ENNReal.ofReal (C * (n.natAbs : ℝ) ^ (-β) +
            2 * Real.exp (-(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C)) := by
  intro c loop f L hL β hβ
  let κ := max 2048 (128 * (β + 15))
  have hκExit : 128 * (β + 15) ≤ κ := le_max_right _ _
  have hκMean : 2048 ≤ κ := le_max_left _ _
  have hκRange : 128 * (β + 10) ≤ κ := by linarith only [hκExit]
  have hκ : 0 < κ := by linarith only [hκMean]
  obtain ⟨K, hK, hEvent⟩ :=
    goodMeshProbability_at_range_of_winding μ hμ hWinding β hβ κ hκRange
  obtain ⟨Kmean, hKmean, N, hN, hMean⟩ :=
    confinedWeightedMean_sectorRate μ hμ K hK κ hκMean f L hL
  let M := ‖f‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hf (y : ℂ) : |f y| ≤ M := by
    have hy : |f y| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y
    exact hy.trans (le_add_of_nonneg_right zero_le_one)
  let D := 2 * Real.pi ^ 4 * κ ^ 2 * M ^ 2
  let C := Kmean + (L : ℝ) * Real.sqrt κ + 1 + K + 128 + D + (N : ℝ) ^ β
  have hD : 0 < D := by dsimp [D]; positivity
  have hLκ : 0 ≤ (L : ℝ) * Real.sqrt κ := by positivity
  have hNβ : 0 ≤ (N : ℝ) ^ β := by positivity
  have hC : 0 < C := by dsimp [C]; linarith only [hKmean, hLκ, hK, hD, hNβ]
  refine ⟨C, hC, ?_⟩
  intro k hk P
  let n := k.natAbs
  let x : ℝ := n
  let b := sectorRate n
  let η := 128 * Real.exp (-(meshRange κ n) ^ 2 / 128)
  have hx : 1 < x := by
    change (1 : ℝ) < (k.natAbs : ℝ)
    exact_mod_cast (show 1 < k.natAbs by omega)
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hLog := Real.log_pos hx
  have hb : 0 < b := by
    change 0 < Real.log x ^ 13 / x
    positivity
  by_cases hkN : N ≤ k.natAbs
  · obtain ⟨E, hE, hBad, hGood⟩ := hEvent n hk loop
    obtain ⟨hη, hη₁, hSum⟩ := meshExitScale hβ hκExit hk
    change (meshSize n : ℝ) * η ≤ 128 * x ^ (-β) at hSum
    have hTransfer := weightedSectorTail_of_good_event μ hμ loop hk c hκ E hE hGood f hL hM hf
      (b := Kmean * b) (a := b) (η := η) hb.le hη hη₁
      (fun z hz => hMean k hkN z (hGood z hz) c)
      (fun z hz i => meshBridgeExit_le_128 μ hμ (hGood z hz) i)
    let A := x ^ 4 * (Real.log x) ^ 24
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hScale := weightedMeshConcentrationScale hκ hM hk
    have hCD : D ≤ C := by dsimp [C]; linarith only [hKmean, hLκ, hK, hNβ]
    have hExpArg :
        -(b ^ 2 * (meshSize n : ℝ)) /
          (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * (meshRange κ n) ^ 4) ≤ -A / C := by
      calc
        _ = -(b ^ 2 * (meshSize n : ℝ) /
          (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * M ^ 2 * (meshRange κ n) ^ 4)) := by rw [neg_div]
        _ ≤ -(A / D) := neg_le_neg hScale
        _ ≤ -A / C := by rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_left hA hD hCD)
    have hRadius : (L : ℝ) * meshRadius κ n ≤ ((L : ℝ) * Real.sqrt κ) * b := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (meshRadius_le_sqrt_rangeConstant_mul_sectorRate hκ.le hk) L.2
    have hThreshold : Kmean * b + (L : ℝ) * meshRadius κ n + b ≤ C * b := by
      calc
        _ ≤ Kmean * b + ((L : ℝ) * Real.sqrt κ) * b + b := by linarith only [hRadius]
        _ = (Kmean + (L : ℝ) * Real.sqrt κ + 1) * b := by ring
        _ ≤ C * b := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hK, hD, hNβ]) hb.le
    have hSubset : {w | C * sectorRate n < |weightedSectorError c 1 f k w|} ⊆
        {w | Kmean * b + (L : ℝ) * meshRadius κ n + b < |weightedSectorError c 1 f k w|} :=
      fun _ hw => hThreshold.trans_lt hw
    have hExp := Real.exp_le_exp.mpr hExpArg
    have hPoly : K * x ^ (-β) + 128 * x ^ (-β) ≤ C * x ^ (-β) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by dsimp [C]; linarith only [hKmean, hLκ, hD, hNβ]) (Real.rpow_nonneg hx₀.le _)
    have hExponent : -(k.natAbs : ℝ) ^ 4 * (Real.log k.natAbs) ^ 24 / C = -A / C := by
      dsimp [A, x, n]
      ring
    refine (measure_mono hSubset).trans (hTransfer.trans ?_)
    refine (add_le_add hBad le_rfl).trans ?_
    rw [hExponent, ← ENNReal.ofReal_add (by positivity : 0 ≤ K * x ^ (-β)) (by dsimp [η]; positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hSum, hExp, hPoly])
  · letI : IsProbabilityMeasure μ := hμ.probability
    letI : IsProbabilityMeasure P := by
      cases loop
      · exact hμ.probability
      · exact (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2
          hμ.probability
    have hxN : x ≤ N := by
      change (k.natAbs : ℝ) ≤ N
      exact_mod_cast (show k.natAbs ≤ N by omega)
    have hPow : x ^ β ≤ (N : ℝ) ^ β := Real.rpow_le_rpow hx₀.le hxN hβ.le
    have hPC : (N : ℝ) ^ β ≤ C := by dsimp [C]; linarith only [hKmean, hLκ, hK, hD]
    have hOne : 1 ≤ C * x ^ (-β) := by
      rw [Real.rpow_neg hx₀.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hx₀ _), one_mul]
      exact hPow.trans hPC
    refine (prob_le_one (μ := P)).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hOne.trans (le_add_of_nonneg_right (by positivity)))

#print axioms meshOccupation_glueMesh_close_of_confined
#print axioms weightedSectorTail_of_good_event
#print axioms weightedSectorTail_of_winding

end BrownianWinding
