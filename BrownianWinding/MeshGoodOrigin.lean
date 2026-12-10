import BrownianWinding.MeshRangeIncrements
import BrownianWinding.MeshEstimates
import BrownianWinding.MeshVertexEvents
import BrownianWinding.MeshTubeVolume

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- The motion and pinned loop start at zero, so the origin vertex can be
required without changing the measure of the complement of a good event. -/
theorem ae_meshVertices_zero_of_wiener (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (n : ℕ) (loop : Bool) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    ∀ᵐ w ∂P, meshVertices w n 0 = 0 := by
  intro P
  have hTime : meshTime n 0 = 0 := by
    apply Subtype.ext
    simp [meshTime]
  suffices hStart : ∀ᵐ w ∂P, w 0 = 0 by
    filter_upwards [hStart] with w hw
    change w (meshTime n 0) = 0
    rw [hTime, hw]
  cases loop
  · exact hμ.startsAtZero
  · change ∀ᵐ w ∂Measure.map (bridgePath 1 0 0) μ, w 0 = 0
    apply (ae_map_iff (measurable_bridgePath 1 0 0).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)).2
    filter_upwards [hμ.startsAtZero] with w hw
    exact bridgePath_zero 1 0 0 w hw

/-- Intersect the range, overlap, winding and probability-one origin events
and apply the deterministic tube bounds on the resulting vertex event. -/
theorem goodMesh_event_of_bounds_at_origin {n : ℕ} (hn : 3 ≤ n) {κ β V D W T : ℝ}
    (hV : 0 < V) (hD : 0 < D) (hW : 0 < W) (hT : 0 < T) (P : Measure PlanarPath)
    (hOrigin : ∀ᵐ w ∂P, meshVertices w n 0 = 0)
    (hRange : P ((fun w => meshVertices w n) ⁻¹' meshRangeIncrementEvent κ)ᶜ ≤
      ENNReal.ofReal (V * (n : ℝ) ^ (-β)))
    (hOverlap : P {w | ∃ y, D * (Real.log n) ^ 3 <
        (overlapCount κ (meshVertices w n) y : ℝ)} ≤ ENNReal.ofReal (D * (n : ℝ) ^ (-β)))
    (hWinding : P {w | ∃ y ∉ polygonTube (meshVertices w n), W * (Real.log n) ^ 2 <
        |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ≤
        ENNReal.ofReal (W * (n : ℝ) ^ (-β)))
    (hTube : ∀ z : Vertices n, z ∈ meshRangeIncrementEvent κ → z 0 = 0 →
      let α := (volume (polygonTube z)).toReal
      α ≤ 2 * tubeRadius n * (meshRange κ n * Real.sqrt (meshSize n) / 2 + meshRange κ n) +
          Real.pi * (meshSize n + 1) * tubeRadius n ^ 2 ∧
      α ≤ T * (1 / (n : ℝ) ^ 35) * Real.sqrt (Real.log n)) :
    ∃ E : Set (Vertices n), MeasurableSet E ∧
      P ((fun w => meshVertices w n) ⁻¹' E)ᶜ ≤ ENNReal.ofReal ((V + D + W + T) * (n : ℝ) ^ (-β)) ∧
      ∀ z ∈ E, GoodMesh κ (V + D + W + T) z := by
  let A : Set (Vertices n) := meshRangeIncrementEvent κ
  let B : Set (Vertices n) := {z | ∃ y, D * (Real.log n) ^ 3 < (overlapCount κ z y : ℝ)}
  let C : Set (Vertices n) := {z | ∃ y ∉ polygonTube z,
      W * (Real.log n) ^ 2 < |(chordClosedIndex (meshPolygon z) y : ℝ)|}
  let O : Set (Vertices n) := {z | z 0 = 0}
  let E := ((A ∩ Bᶜ) ∩ Cᶜ) ∩ O
  let F (w : PlanarPath) := meshVertices w n
  let r := (n : ℝ) ^ (-β)
  let K := V + D + W + T
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hMeasO : MeasurableSet O := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  have hZero : P (F ⁻¹' O)ᶜ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hOrigin] with w hw
    simpa only [mem_compl_iff, not_not, mem_preimage, O, F, mem_setOf_eq] using hw
  have hMeas : MeasurableSet E := (((measurableSet_meshRangeIncrementEvent n κ).inter
    (measurableSet_badOverlap κ _).compl).inter (measurableSet_badWinding _).compl).inter hMeasO
  refine ⟨E, hMeas, ?_, ?_⟩
  · have hBad : (F ⁻¹' E)ᶜ ⊆ (F ⁻¹' A)ᶜ ∪ (F ⁻¹' B ∪ (F ⁻¹' C ∪ (F ⁻¹' O)ᶜ)) := by
      intro w hw
      simp only [E, mem_compl_iff, mem_preimage, mem_inter_iff, mem_union] at hw ⊢
      tauto
    calc
      _ ≤ P ((F ⁻¹' A)ᶜ ∪ (F ⁻¹' B ∪ (F ⁻¹' C ∪ (F ⁻¹' O)ᶜ))) := measure_mono hBad
      _ ≤ P (F ⁻¹' A)ᶜ + (P (F ⁻¹' B) + (P (F ⁻¹' C) + P (F ⁻¹' O)ᶜ)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl
          ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))))
      _ = P (F ⁻¹' A)ᶜ + (P (F ⁻¹' B) + P (F ⁻¹' C)) := by rw [hZero, add_zero]
      _ ≤ ENNReal.ofReal (V * r) + (ENNReal.ofReal (D * r) + ENNReal.ofReal (W * r)) :=
        add_le_add hRange (add_le_add hOverlap hWinding)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_add (mul_nonneg hD.le hr) (mul_nonneg hW.le hr),
          ← ENNReal.ofReal_add (mul_nonneg hV.le hr) (add_nonneg (mul_nonneg hD.le hr) (mul_nonneg hW.le hr))]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [mul_nonneg hT.le hr]
  · intro z hz
    have hzA : z ∈ A := hz.1.1.1
    have hzB : z ∉ B := hz.1.1.2
    have hzC : z ∉ C := hz.1.2
    have hzO : z 0 = 0 := hz.2
    have hZ₁ : z ∈ meshRangeIncrementEvent κ := hzA
    have hZ₂ (y : ℂ) : (overlapCount κ z y : ℝ) ≤ D * (Real.log n) ^ 3 :=
      le_of_not_gt fun hy => hzB ⟨y, hy⟩
    have hZ₃ (y : ℂ) (hy : y ∉ polygonTube z) :
        |(chordClosedIndex (meshPolygon z) y : ℝ)| ≤ W * (Real.log n) ^ 2 :=
      le_of_not_gt fun hbad => hzC ⟨y, hy, hbad⟩
    obtain ⟨hTube₁, hTube₂⟩ := hTube z hZ₁ hzO
    have hDK : D ≤ K := by dsimp [K]; linarith
    have hWK : W ≤ K := by dsimp [K]; linarith
    have hTK : T ≤ K := by dsimp [K]; linarith
    exact ⟨hZ₁.1, hZ₁.2,
      fun y => (hZ₂ y).trans (mul_le_mul_of_nonneg_right hDK (pow_nonneg hLog _)),
      fun y hy => (hZ₃ y hy).trans (mul_le_mul_of_nonneg_right hWK (sq_nonneg _)),
      hTube₁, hTube₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hTK (by positivity)) (Real.sqrt_nonneg _))⟩

/-- The polygon winding tail in both path laws, with a common constant. -/
def MeshWindingTail (μ : Measure PlanarPath) : Prop :=
  ∀ β : ℝ, 0 < β → ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ loop : Bool,
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    P {w | ∃ y ∉ polygonTube (meshVertices w n),
        C * (Real.log n) ^ 2 <
          |(chordClosedIndex (meshPolygon (meshVertices w n)) y : ℝ)|} ≤
      ENNReal.ofReal (C * (n : ℝ) ^ (-β))

/-- The good-mesh event with a range parameter fixed before choosing its constant. -/
theorem goodMeshProbability_at_range_of_winding (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (hWinding : MeshWindingTail μ)
    (β : ℝ) (hβ : 0 < β) (κ : ℝ) (hκRange : 128 * (β + 10) ≤ κ) :
    ∃ K > 0, ∀ n : ℕ, 3 ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      ∃ E : Set (Vertices n), MeasurableSet E ∧
        P ((fun w => meshVertices w n) ⁻¹' E)ᶜ ≤ ENNReal.ofReal (K * (n : ℝ) ^ (-β)) ∧
        ∀ z ∈ E, GoodMesh κ K z := by
  have hκ₀ : 0 ≤ κ := by linarith only [hκRange, hβ]
  obtain ⟨D, hD, hOverlap⟩ := meshOverlapProbability_uniform μ hμ β hβ κ hκRange
  obtain ⟨W, hW, hWind⟩ := hWinding β hβ
  let T := 4 * Real.sqrt κ + 6 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let K := (12 : ℝ) + D + W + T
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro n hn loop P
  exact goodMesh_event_of_bounds_at_origin hn (show 0 < (12 : ℝ) by norm_num)
    hD hW hT P (ae_meshVertices_zero_of_wiener μ hμ n loop)
    (meshRangeIncrementsProbability μ hμ hβ hκRange hn loop)
    (hOverlap n hn loop) (hWind n hn loop) (fun z hz h₀ => by
      simpa only [Nat.cast_add, Nat.cast_one, T] using
        polygonTube_bounds_of_vertex_bounds hn hκ₀ z h₀ hz.1 hz.2)

/-- Lemma 5.1 follows once the polygon winding tail is available. -/
theorem goodMeshProbability_of_winding (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (hWinding : MeshWindingTail μ) :
    ∀ β : ℝ, 0 < β → ∃ κ > 0, ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ loop : Bool,
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      ∃ E : Set (Vertices n), MeasurableSet E ∧
        P ((fun w => meshVertices w n) ⁻¹' E)ᶜ ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-β)) ∧
        ∀ z ∈ E, GoodMesh κ C z := by
  intro β hβ
  refine ⟨128 * (β + 10), by positivity, ?_⟩
  exact goodMeshProbability_at_range_of_winding μ hμ hWinding β hβ _ le_rfl

end BrownianWinding
