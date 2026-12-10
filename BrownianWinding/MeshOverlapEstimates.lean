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
import BrownianWinding.SampledWienerOccupation

/-! Spatial overlap estimates for the actual motion and rooted loop. -/

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

theorem meshTime_monotone (n : ℕ) : Monotone (meshTime n) := by
  intro i j hij
  change (i.val : ℝ) / meshSize n ≤ (j.val : ℝ) / meshSize n
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

theorem chronologicalMeshTime_monotone (n : ℕ) :
    Monotone (meshTime n ∘ chronologicalHalfIndex n) := by
  intro i j hij
  apply meshTime_monotone n
  exact hij

theorem chronologicalMeshTime_sub {n : ℕ} (i : Fin (overlapHalfSize n)) :
    (meshTime n (chronologicalHalfIndex n i.succ) : ℝ) -
        (meshTime n (chronologicalHalfIndex n i.castSucc) : ℝ) = meshStep n := by
  change ((i.val + 1 : ℕ) : ℝ) / meshSize n - (i.val : ℝ) / meshSize n = 1 / meshSize n
  rw [← sub_div, Nat.cast_add, Nat.cast_one]
  ring

open MeasureTheory Set Finset
open scoped BigOperators ENNReal

private theorem meshGrid_controls_real_overlap {n : ℕ} (hn : 0 < n) {κ B : ℝ}
    (hB : 0 ≤ B) (z : Vertices n) (hZ : ∀ i, ‖z i‖ ≤ (n : ℝ) / 2)
    (hRad : meshRadius κ n ≤ (n : ℝ) / 2) (hNet : tubeRadius n / 2 ≤ meshRadius κ n)
    (hGrid : ∀ j ∈ meshGrid n, leftEndpointSum
      (diskOccupationTest (meshGridPoint n j) (2 * meshRadius κ n)) z ≤ B) (y : ℂ) :
    (overlapCount κ z y : ℝ) ≤ B := by
  classical
  refine (show (overlapCount κ z y : ℝ) ≤ (⌊B⌋₊ : ℝ) from ?_).trans (Nat.floor_le hB)
  exact_mod_cast overlapCount_le_of_meshGrid hn z hZ hRad hNet ⌊B⌋₊ (fun j hj => by
    apply Nat.le_floor
    rw [Finset.natCast_card_filter]
    refine (le_of_eq ?_).trans (hGrid j hj)
    unfold leftEndpointSum
    apply Finset.sum_congr rfl
    intro i hi
    simp [diskOccupationTest, Set.indicator, Metric.mem_closedBall]) y

private theorem wiener_mesh_disk_tail {n : ℕ} {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (hn : 0 < n) (y : ℂ) (r U a : ℝ) (hU : 0 < U) (ha : 0 ≤ a)
    (hPot : ∀ x, walkPotential (meshSize n)
      (diskOccupationTest ((Real.sqrt (meshStep n))⁻¹ • y) r) x ≤ U) :
    μ {w | 2 * U * a < leftEndpointSum (diskOccupationTest y (r * Real.sqrt (meshStep n)))
      (meshVertices w n)} ≤ ENNReal.ofReal (2 * Real.exp (-a)) := by
  have hh : 0 < meshStep n := by
    have hSize : (0 : ℝ) < meshSize n := by exact_mod_cast meshSize_pos hn
    exact one_div_pos.mpr hSize
  exact sampledWiener_disk_tail hμ (meshTime n) (meshTime_monotone n) (by apply Subtype.ext; simp [meshTime])
    hh (meshEndpoints_sub (n := n)) y r U a hU ha hPot

private theorem wiener_halfMesh_disk_tail {n : ℕ} {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (hn : 0 < n) (y : ℂ) (r U a : ℝ) (hU : 0 < U) (ha : 0 ≤ a)
    (hPot : ∀ x, walkPotential (overlapHalfSize n)
      (diskOccupationTest ((Real.sqrt (meshStep n))⁻¹ • y) r) x ≤ U) :
    μ {w | 2 * U * a < leftEndpointSum (diskOccupationTest y (r * Real.sqrt (meshStep n)))
      (fun i => firstHalfPath w (overlapHalfTime n i))} ≤ ENNReal.ofReal (2 * Real.exp (-a)) := by
  have hh : 0 < meshStep n := by
    have hSize : (0 : ℝ) < meshSize n := by exact_mod_cast meshSize_pos hn
    exact one_div_pos.mpr hSize
  simp_rw [firstHalfPath_overlapHalfTime hn]
  exact sampledWiener_disk_tail hμ (meshTime n ∘ chronologicalHalfIndex n)
    (chronologicalMeshTime_monotone n) (by apply Subtype.ext; simp [chronologicalHalfIndex, meshTime])
    hh (chronologicalMeshTime_sub (n := n)) y r U a hU ha hPot

private theorem mesh_disk_tail_for_both {n : ℕ} {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (hn : 0 < n) (loop : Bool) (y : ℂ) (r U a : ℝ)
    (hU : 0 < U) (ha : 0 ≤ a)
    (hPot : ∀ (m : ℕ), m ≤ meshSize n → ∀ x, walkPotential m
      (diskOccupationTest ((Real.sqrt (meshStep n))⁻¹ • y) r) x ≤ U) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    P {w | 4 * U * a + 1 < leftEndpointSum (diskOccupationTest y (r * Real.sqrt (meshStep n)))
      (meshVertices w n)} ≤ ENNReal.ofReal (8 * Real.exp (-a)) := by
  let f := diskOccupationTest y (r * Real.sqrt (meshStep n))
  have hhalf : overlapHalfSize n ≤ meshSize n := by rw [meshSize_eq_overlapHalves]; omega
  cases loop
  · change μ {w | 4 * U * a + 1 < leftEndpointSum f (meshVertices w n)} ≤ _
    refine (measure_mono (t := {w | 2 * U * a < leftEndpointSum f (meshVertices w n)}) ?_).trans
      ((wiener_mesh_disk_tail hμ hn y r U a hU ha (hPot _ le_rfl)).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith only [(Real.exp_pos (-a)).le])))
    intro w hw
    change 4 * U * a + 1 < leftEndpointSum f (meshVertices w n) at hw
    change 2 * U * a < leftEndpointSum f (meshVertices w n)
    nlinarith only [hw, mul_nonneg hU.le ha]
  · change bridgeLaw μ 1 0 0 {w | 4 * U * a + 1 < leftEndpointSum f (meshVertices w n)} ≤ _
    rw [show 4 * U * a + 1 = 2 * (2 * U * a) + 1 by ring]
    refine (mesh_leftEndpointSum_loop_tail hn hμ f (measurable_diskOccupationTest _ _)
      (diskOccupationTest_bounds _ _) (2 * U * a)).trans ?_
    have hTail := wiener_halfMesh_disk_tail hμ hn y r U a hU ha (hPot _ hhalf)
    calc
      _ ≤ 4 * ENNReal.ofReal (2 * Real.exp (-a)) := by gcongr
      _ = _ := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- Formula (5.2) for every fixed range parameter above the same threshold
as the canonical range result. The constant may depend on the range parameter. -/
theorem meshOverlapProbability_uniform (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ β : ℝ, 0 < β → ∀ κ : ℝ, 128 * (β + 10) ≤ κ → ∃ C > 0, ∀ (n : ℕ), 3 ≤ n →
      ∀ loop : Bool, let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | ∃ y : ℂ, C * (Real.log n) ^ 3 < (overlapCount κ (meshVertices w n) y : ℝ)} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-β)) := by
  classical
  intro β hβ κ hκ
  obtain ⟨K, hK, hPot⟩ := gaussianWalk_potential_bounds
  have hκ₁ : 1 ≤ κ := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  let C := 980 + (4 * κ) ^ β + 192 * K * κ * (β + 82) + 8
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro n hn loop
  let x : ℝ := n
  let ℓ := Real.log x
  let p := x ^ (-β)
  let R := meshRange κ n
  let r := 2 * R
  let U := K * r ^ 2 * Real.log ((meshSize n : ℝ) + 2)
  let a := (β + 82) * ℓ
  let P := if loop then bridgeLaw μ 1 0 0 else μ
  let V (w : PlanarPath) := meshVertices w n
  let E := (V ⁻¹' meshRangeIncrementEvent κ)ᶜ
  let B : Set PlanarPath := {w | ∃ y : ℂ, C * ℓ ^ 3 < (overlapCount κ (V w) y : ℝ)}
  change P B ≤ ENNReal.ofReal (C * p)
  have hx3 : 3 ≤ x := by
    change 3 ≤ (n : ℝ)
    exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hn0 : 0 < n := by omega
  have hlog : (1 / 2 : ℝ) ≤ ℓ := by
    have h₂ := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h₂
    exact h₂.trans (Real.log_le_log (by norm_num) (by linarith))
  have hp : 0 ≤ p := by positivity
  have hCκ : (4 * κ) ^ β ≤ C := by
    have h : 0 ≤ 192 * K * κ * (β + 82) := by positivity
    dsimp only [C]
    linarith only [h]
  by_cases hSmall : x < 4 * κ
  · haveI : IsProbabilityMeasure μ := hμ.probability
    haveI : IsProbabilityMeasure P := by
      cases loop
      · exact hμ.probability
      · change IsProbabilityMeasure (Measure.map (bridgePath 1 0 0) μ)
        exact (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2 inferInstance
    have hOne : 1 ≤ C * p := calc
      _ = x ^ β * p := by dsimp [p]; rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
      _ ≤ (4 * κ) ^ β * p := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx0.le hSmall.le hβ.le) hp
      _ ≤ C * p := mul_le_mul_of_nonneg_right hCκ hp
    exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hOne)
  have hR : R ≤ x / 2 := meshRange_le_half hκ0 hn0 (le_of_not_gt hSmall)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hh : 0 < meshStep n ∧ meshStep n ≤ 1 := by
    have hSize : (1 : ℝ) ≤ meshSize n := by exact_mod_cast meshSize_pos hn0
    exact ⟨one_div_pos.mpr (by linarith), (div_le_one (by linarith)).2 hSize⟩
  have hRad : meshRadius κ n ≤ x / 2 := by
    have hroot : Real.sqrt (meshStep n) ≤ 1 := by simpa using Real.sqrt_le_sqrt hh.2
    exact (mul_le_of_le_one_right hR0 hroot).trans hR
  have hr₂ : r ^ 2 = 4 * κ * ℓ := by
    dsimp only [r, R, meshRange, ℓ, x]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hκ0 (by linarith only [hlog]))]
    ring
  have hr : 1 ≤ r := by
    have hpos : 0 ≤ r := by dsimp [r]; positivity
    have hκℓ := mul_le_mul_of_nonneg_right hκ₁ (show 0 ≤ ℓ by linarith)
    by_contra! hbad
    have hprod := mul_lt_mul_of_pos_right hbad (show 0 < 1 + r by linarith only [hpos])
    nlinarith only [hprod, hr₂, hκℓ, hlog]
  have hU : 0 < U := by
    dsimp only [U]
    have hT0 : 0 ≤ (meshSize n : ℝ) := by positivity
    have hLp : 0 < Real.log ((meshSize n : ℝ) + 2) := Real.log_pos (by linarith only [hT0])
    positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hA (y : ℂ) (m : ℕ) (hm : m ≤ meshSize n) (v : ℂ) :
      walkPotential m (diskOccupationTest ((Real.sqrt (meshStep n))⁻¹ • y) r) v ≤ U := by
    refine (hPot m v _ r hr).1.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 2)
  have hThresh : 4 * U * a + 1 ≤ C * ℓ ^ 3 := by
    have hℓ3 : 1 ≤ 8 * ℓ ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hlog 3
      norm_num at h
      linarith
    have hLogT : Real.log ((meshSize n : ℝ) + 2) ≤ 12 * ℓ := log_meshSize_add_two_le hn
    have hUV : U ≤ K * (4 * κ * ℓ) * (12 * ℓ) := by
      dsimp only [U]
      rw [hr₂]
      exact mul_le_mul_of_nonneg_left hLogT (by positivity)
    have hBound : 4 * U * a ≤ 192 * K * κ * (β + 82) * ℓ ^ 3 := calc
      _ ≤ 4 * (K * (4 * κ * ℓ) * (12 * ℓ)) * a := by gcongr
      _ = _ := by dsimp only [a]; ring
    have hC' : 192 * K * κ * (β + 82) + 8 ≤ C := by
      dsimp only [C]
      have h := Real.rpow_nonneg (by positivity : 0 ≤ 4 * κ) β
      linarith
    exact (add_le_add hBound hℓ3).trans (by rw [← add_mul]; gcongr)
  let D (j : ℤ × ℤ) : Set PlanarPath := {w | C * ℓ ^ 3 <
    leftEndpointSum (diskOccupationTest (meshGridPoint n j) (2 * meshRadius κ n)) (V w)}
  have hSub : B ⊆ E ∪ ⋃ j ∈ meshGrid n, D j := by
    intro w hw
    by_contra hOut
    have hGood : V w ∈ meshRangeIncrementEvent κ := by
      by_contra hb
      exact hOut (Or.inl hb)
    have hVert (i) : ‖V w i‖ ≤ (n : ℝ) / 2 := (hGood.1 i).trans hR
    have hGrid (j) (hj : j ∈ meshGrid n) : leftEndpointSum
        (diskOccupationTest (meshGridPoint n j) (2 * meshRadius κ n)) (V w) ≤ C * ℓ ^ 3 :=
      le_of_not_gt fun h => hOut (Or.inr (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, h⟩⟩))
    obtain ⟨y, hy⟩ := hw
    exact (not_lt_of_ge (meshGrid_controls_real_overlap hn0 (by positivity) (V w) hVert hRad
      (half_tubeRadius_le_meshRadius hκ₁ hn) hGrid y)) hy
  have hD (j : ℤ × ℤ) : P (D j) ≤ ENNReal.ofReal (8 * Real.exp (-a)) := by
    let y := meshGridPoint n j
    have hRadEq : r * Real.sqrt (meshStep n) = 2 * meshRadius κ n := by
      dsimp only [r, R, meshRadius]
      ring
    have h := mesh_disk_tail_for_both hμ hn0 loop y r U a hU ha (hA y)
    rw [hRadEq] at h
    exact (measure_mono (fun w (hw : w ∈ D j) => hThresh.trans_lt hw)).trans h
  have hGridProb : P (⋃ j ∈ meshGrid n, D j) ≤ ENNReal.ofReal (968 * p) := calc
    _ ≤ ∑ j ∈ meshGrid n, P (D j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ meshGrid n, ENNReal.ofReal (8 * Real.exp (-a)) := Finset.sum_le_sum (fun j _ => hD j)
    _ = ENNReal.ofReal ((meshGrid n).card * (8 * Real.exp (-a))) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast (meshGrid n).card,
        ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (968 * p) := by
      apply ENNReal.ofReal_le_ofReal
      have hCard : ((meshGrid n).card : ℝ) ≤ 121 * x ^ 82 := by
        change ((meshGrid n).card : ℝ) ≤ 121 * (n : ℝ) ^ 82
        exact_mod_cast meshGrid_card_le hn0
      have hexp : Real.exp (-a) = x ^ (-(β + 82)) := by
        rw [Real.rpow_def_of_pos hx0]
        congr 1
        dsimp only [a, ℓ]
        ring
      calc
        _ ≤ (121 * x ^ 82) * (8 * Real.exp (-a)) := mul_le_mul_of_nonneg_right hCard (by positivity)
        _ = 968 * p := by
          rw [hexp, ← Real.rpow_natCast x 82]
          calc
            _ = 968 * (x ^ (82 : ℝ) * x ^ (-(β + 82))) := by ring
            _ = _ := by rw [← Real.rpow_add hx0, show (82 : ℝ) + -(β + 82) = -β by ring]
  have hE : P E ≤ ENNReal.ofReal (12 * p) := meshRangeIncrementsProbability μ hμ hβ hκ hn loop
  calc
    _ ≤ P (E ∪ ⋃ j ∈ meshGrid n, D j) := measure_mono hSub
    _ ≤ P E + P (⋃ j ∈ meshGrid n, D j) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (12 * p) + ENNReal.ofReal (968 * p) := add_le_add hE hGridProb
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hC' : 980 ≤ C := by
        dsimp only [C]
        have h := Real.rpow_nonneg (by positivity : 0 ≤ 4 * κ) β
        have h' : 0 ≤ 192 * K * κ * (β + 82) := by positivity
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right hC' hp]

/-- The exact existing paper interface, obtained by choosing the common
range parameter from `meshOverlapProbability_uniform`. -/
theorem meshOverlapProbability_fromPotential (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ β : ℝ, 0 < β → ∃ κ > 0, ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | ∃ y : ℂ, C * (Real.log n) ^ 3 < (overlapCount κ (meshVertices w n) y : ℝ)} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-β)) := by
  intro β hβ
  exact ⟨128 * (β + 10), by positivity, meshOverlapProbability_uniform μ hμ β hβ _ le_rfl⟩

/-- Overlap estimate with failure exponent as in the proof of Lemma 5.1. -/
theorem meshOverlapProbability (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ β : ℝ, 0 < β → ∃ κ > 0, ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | ∃ y : ℂ, C * (Real.log n) ^ 3 < (overlapCount κ (meshVertices w n) y : ℝ)} ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-β)) :=
  meshOverlapProbability_fromPotential μ hμ

end BrownianWinding
