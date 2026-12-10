import BrownianWinding.MeshWindingEventually
import BrownianWinding.WienerSampledAngleTail
import BrownianWinding.MeshCore
import BrownianWinding.MeshGrid
import BrownianWinding.MeshOverlapHalf
import BrownianWinding.MeshOverlapScales
import BrownianWinding.MeshRangeIncrements
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.ExponentialBounds
import BrownianWinding.GaussianWalkKac
import BrownianWinding.GaussianWalkPotential
import BrownianWinding.MeshDisintegration
import BrownianWinding.BridgeKernel
import BrownianWinding.ConfinementGeneric
import BrownianWinding.MeshOverlapEstimates
import BrownianWinding.MeshAngleTail

/-! The winding estimate for the mesh polygon away from its tube. -/

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

private theorem meshTime_zero_for_winding (n : ℕ) : meshTime n 0 = 0 := by
  apply Subtype.ext
  simp [meshTime]

private theorem meshTime_step_for_winding {n : ℕ} (i : Fin (meshSize n)) :
    (meshTime n i.succ : ℝ) - (meshTime n i.castSucc : ℝ) = meshStep n := by
  change (i.val.succ : ℝ) / meshSize n - (i.val : ℝ) / meshSize n = 1 / meshSize n
  rw [Nat.cast_succ, ← sub_div, add_sub_cancel_left]

private theorem chronologicalMeshTime_zero_for_winding (n : ℕ) :
    meshTime n (chronologicalHalfIndex n 0) = 0 := by
  rw [show chronologicalHalfIndex n 0 = 0 by apply Fin.ext; rfl, meshTime_zero_for_winding]

/-- The mesh polygon index has the required uniform winding bound at large levels. -/
private theorem meshWindingProbability_eventual (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ β : ℝ, 0 < β → ∃ W > 0, ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℕ, N ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | ∃ y ∉ polygonTube (meshVertices w n), W * (Real.log n) ^ 2 <
        |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ≤
        ENNReal.ofReal (W * (n : ℝ) ^ (-β)) := by
  classical
  intro β hβ
  obtain ⟨B, hB, N, hN, hTail⟩ := sampledWiener_angleTail_polynomial μ hμ β hβ
  let κ := 128 * (β + 10)
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * κ)
  let W := B + 2000
  have hW : 0 < W := by dsimp [W]; positivity
  refine ⟨W, hW, max N M, hN.trans (le_max_left _ _), ?_⟩
  intro n hn loop
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hn₃ : 3 ≤ n := hN.trans hnN
  have hn₀ : 0 < n := by omega
  have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnR₀ : 0 < (n : ℝ) := zero_lt_one.trans hnR
  have hMle : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right N M).trans hn
  have hR := meshRange_le_half (κ := κ) (by dsimp [κ]; positivity) hn₀ (hM.le.trans hMle)
  let L := Real.log (n : ℝ)
  let x := B * L ^ 2
  let p := (n : ℝ) ^ (-β)
  let q := (n : ℝ) ^ (-(β + 84))
  let P := if loop then bridgeLaw μ 1 0 0 else μ
  let E := ((fun w : PlanarPath => meshVertices w n) ⁻¹' meshRangeIncrementEvent κ)ᶜ
  let D (j : ℤ × ℤ) : Set PlanarPath := {w |
    (∀ i : Fin (meshSize n), meshGridPoint n j ∉ segment ℝ
      (meshVertices w n i.castSucc) (meshVertices w n i.succ)) ∧
    2 * x < |meshPolygonPrincipalAngleSum (meshVertices w n) (meshGridPoint n j)|}
  have hx : 0 ≤ x := mul_nonneg hB.le (sq_nonneg _)
  have hL₁ : 1 ≤ L := by
    have hn₃R : (3 : ℝ) ≤ n := by exact_mod_cast hn₃
    have hExp : Real.exp 1 ≤ (n : ℝ) := Real.exp_one_lt_d9.le.trans
      ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans hn₃R)
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hExp
  have hL₂ : 1 ≤ L ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (show 0 ≤ (1 : ℝ) by norm_num) hL₁ 2
  have hIndexBound : (2 * x + Real.pi) / (2 * Real.pi) ≤ W * L ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2
    have hπ : (2 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    have hLeft : 2 * x ≤ x * (2 * Real.pi) := by
      simpa only [mul_comm (2 : ℝ) x] using mul_le_mul_of_nonneg_left hπ hx
    have hRight : Real.pi ≤ L ^ 2 * (2 * Real.pi) := by
      calc
        _ ≤ 1 * (2 * Real.pi) := by nlinarith only [Real.pi_pos.le]
        _ ≤ _ := mul_le_mul_of_nonneg_right hL₂ (by positivity)
    calc
      _ ≤ x * (2 * Real.pi) + L ^ 2 * (2 * Real.pi) := add_le_add hLeft hRight
      _ = ((B + 1) * L ^ 2) * (2 * Real.pi) := by dsimp [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [W]; linarith : B + 1 ≤ W) (sq_nonneg _)) (by positivity)
  have hSub : {w | ∃ y ∉ polygonTube (meshVertices w n), W * L ^ 2 <
      |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ⊆ E ∪ ⋃ j ∈ meshGrid n, D j := by
    rintro w ⟨y, hy, hw⟩
    by_contra hOut
    have hGood : meshVertices w n ∈ meshRangeIncrementEvent κ :=
      not_not.mp (fun h => hOut (Or.inl h))
    have hVert (i : Fin (meshSize n + 1)) : ‖meshVertices w n i‖ ≤ (n : ℝ) :=
      ((hGood.1 i).trans hR).trans (by linarith only [hnR₀.le])
    have hGrid (j : ℤ × ℤ) (hj : j ∈ meshGrid n)
        (hTrace : meshGridPoint n j ∉ pathTrace (meshPolygon (meshVertices w n))) :
        |meshPolygonPrincipalAngleSum (meshVertices w n) (meshGridPoint n j)| ≤ 2 * x := by
      apply le_of_not_gt
      intro hAngle
      have hEdges (i : Fin (meshSize n)) : meshGridPoint n j ∉ segment ℝ
          (meshVertices w n i.castSucc) (meshVertices w n i.succ) :=
        fun h => hTrace (meshSegment_subset_polygonTrace (meshVertices w n) i h)
      exact hOut (Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, ⟨hEdges, hAngle⟩⟩⟩))
    have h := meshPolygon_abs_index_le_of_grid_angle_bounds_off_trace hn₀ (meshVertices w n)
      hVert (by positivity : 0 ≤ 2 * x) hGrid hy
    exact (not_lt_of_ge (h.trans hIndexBound)) hw
  have hMeshStep : 0 < meshStep n := one_div_pos.mpr (by exact_mod_cast meshSize_pos hn₀)
  have hHalfSize : overlapHalfSize n ≤ meshSize n := by rw [meshSize_eq_overlapHalves]; omega
  have hFull {y : ℂ} (hy : y ≠ 0) :
      μ {w | x < |meshPolygonPrincipalAngleSum (meshVertices w n) y|} ≤ ENNReal.ofReal (4 * q) :=
    hTail n hnN le_rfl (meshTime n) (meshTime_monotone n) (meshTime_zero_for_winding n)
      hMeshStep meshTime_step_for_winding hy
  have hHalf {y : ℂ} (hy : y ≠ 0) :
      μ {w | x < |halfMeshPrincipalAngleSum n (firstHalfPath w) y|} ≤ ENNReal.ofReal (4 * q) := by
    unfold halfMeshPrincipalAngleSum
    simp_rw [firstHalfPath_overlapHalfTime hn₀]
    exact hTail n hnN hHalfSize (fun i => meshTime n (chronologicalHalfIndex n i))
      (chronologicalMeshTime_monotone n) (chronologicalMeshTime_zero_for_winding n)
      hMeshStep chronologicalMeshTime_sub hy
  have hD (j : ℤ × ℤ) : P (D j) ≤ ENNReal.ofReal (16 * q) := by
    let y := meshGridPoint n j
    have hy := meshGridPoint_ne_zero (j := j) hn₀
    cases loop
    · change μ (D j) ≤ _
      have hEvent : D j ⊆ {w | x < |meshPolygonPrincipalAngleSum (meshVertices w n) y|} := by
        intro w hw
        change _ ∧ 2 * x < |meshPolygonPrincipalAngleSum (meshVertices w n) y| at hw
        exact (by linarith only [hx] : x ≤ 2 * x).trans_lt hw.2
      have hq₀ : 0 ≤ q := Real.rpow_nonneg hnR₀.le _
      exact (measure_mono hEvent).trans ((hFull hy).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by norm_num) hq₀)))
    · change bridgeLaw μ 1 0 0 (D j) ≤ _
      refine (meshPolygonPrincipalAngleSum_loop_tail hn₀ hμ y x).trans ?_
      calc
        _ ≤ 4 * ENNReal.ofReal (4 * q) := mul_le_mul_of_nonneg_left (hHalf hy) (by positivity)
        _ = ENNReal.ofReal (16 * q) := by
          rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have hGridProb : P (⋃ j ∈ meshGrid n, D j) ≤ ENNReal.ofReal (1936 * p) := calc
    _ ≤ ∑ j ∈ meshGrid n, P (D j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ meshGrid n, ENNReal.ofReal (16 * q) := Finset.sum_le_sum (fun j _ => hD j)
    _ = ENNReal.ofReal ((meshGrid n).card * (16 * q)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast (meshGrid n).card,
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (1936 * p) := by
      apply ENNReal.ofReal_le_ofReal
      have hCard : ((meshGrid n).card : ℝ) ≤ 121 * (n : ℝ) ^ 82 := by
        exact_mod_cast meshGrid_card_le hn₀
      have hq : q ≤ (n : ℝ) ^ (-(β + 82)) :=
        Real.rpow_le_rpow_of_exponent_le hnR.le (by linarith)
      calc
        _ ≤ (121 * (n : ℝ) ^ 82) * (16 * (n : ℝ) ^ (-(β + 82))) := by gcongr
        _ = _ := by
          rw [← Real.rpow_natCast (n : ℝ) 82]
          calc
            _ = 1936 * ((n : ℝ) ^ (82 : ℝ) * (n : ℝ) ^ (-(β + 82))) := by ring
            _ = _ := by rw [← Real.rpow_add hnR₀, show (82 : ℝ) + -(β + 82) = -β by ring]
  have hE : P E ≤ ENNReal.ofReal (12 * p) := meshRangeIncrementsProbability μ hμ hβ le_rfl hn₃ loop
  change P {w | ∃ y ∉ polygonTube (meshVertices w n), W * L ^ 2 <
    |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ≤ ENNReal.ofReal (W * p)
  calc
    _ ≤ P (E ∪ ⋃ j ∈ meshGrid n, D j) := measure_mono hSub
    _ ≤ P E + P (⋃ j ∈ meshGrid n, D j) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (12 * p) + ENNReal.ofReal (1936 * p) := add_le_add hE hGridProb
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hW' : (1948 : ℝ) ≤ W := by dsimp [W]; linarith only [hB]
      have hp : 0 ≤ p := Real.rpow_nonneg hnR₀.le _
      nlinarith only [mul_le_mul_of_nonneg_right hW' hp]

/-- The polygon-winding bound off the closed tube, uniform in the spatial point. -/
theorem meshWindingProbability (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ β : ℝ, 0 < β → ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | ∃ y ∉ polygonTube (meshVertices w n),
          C * (Real.log n) ^ 2 <
            |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-β)) :=
  meshWindingProbability_of_eventually μ hμ (meshWindingProbability_eventual μ hμ)

#print axioms meshWindingProbability

end BrownianWinding
