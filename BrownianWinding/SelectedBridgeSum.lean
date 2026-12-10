import BrownianWinding.MeshAtomTail
import BrownianWinding.PathContinuity

namespace BrownianWinding

open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- The original bridge-product atom estimate for any selected family of mesh
cells, with the signed target displacement supplied by the mesh geometry. -/
theorem selectedMeshBridge_sumAtom_estimate (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (B : ℝ) :
    ∃ K > 0, ∃ N : ℕ, 3 ≤ N ∧ ∀ (k : ℤ), N ≤ k.natAbs →
      ∀ (z : Vertices k.natAbs) {y : ℂ}, y ∉ polygonTube z →
      ∀ {m : ℕ} (σ : Fin m → Fin (meshSize k.natAbs)),
      (m : ℝ) ≤ B * Real.log (k.natAbs : ℝ)^3 →
      ∀ v : ℤ, |((v - k : ℤ) : ℝ)| ≤ B * Real.log (k.natAbs : ℝ)^2 + 1 →
      let ν := Measure.pi (fun i => meshBridgeLaw μ z (σ i))
      let X := fun (i : Fin m) (w : Fin m → PlanarPath) => chordClosedIndex (w i) y
      let A := ∑ i, bridgeCoefficient (meshStep k.natAbs) (z (σ i).castSucc) (z (σ i).succ) y
      |sumAtom ν X v - A / (k : ℝ)^2| ≤
        K * A * Real.log (k.natAbs : ℝ)^13 / (k.natAbs : ℝ)^3 := by
  obtain ⟨C₀, _, hAtoms⟩ := meshBridge_atomTailBounds μ hμ
  let D := max B 81
  obtain ⟨K, hK, N, hN, hBigJump⟩ := oneBigJumpAtLogScale C₀ D
  refine ⟨K, hK, N, hN, ?_⟩
  intro k hk z y hy m σ hm v hv
  let n := k.natAbs
  let θ (i : Fin m) := meshBridgeLaw μ z (σ i)
  let ν := Measure.pi θ
  let I := fun w : PlanarPath => chordClosedIndex w y
  let X := fun (i : Fin m) (w : Fin m → PlanarPath) => I (w i)
  let c (i : Fin m) := bridgeCoefficient (meshStep n) (z (σ i).castSucc) (z (σ i).succ) y
  let q := Real.log (n : ℝ)
  letI : IsProbabilityMeasure μ := hμ.probability
  letI : ∀ i, IsProbabilityMeasure (θ i) := fun i => by
    unfold θ meshBridgeLaw bridgeLaw
    exact ⟨by rw [Measure.map_apply (measurable_bridgePath _ _ _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hI : Measurable I := measurable_chordClosedIndex_joint.comp (measurable_id.prodMk measurable_const)
  have hX (i : Fin m) : Measurable (X i) := hI.comp (measurable_pi_apply i)
  have hIndep : iIndepFun X ν := iIndepFun_pi (μ := θ) (X := fun _ => I) (fun _ => hI.aemeasurable)
  have hMarginal (i : Fin m) (r : ℤ) : integerAtom ν (X i) r = integerAtom (θ i) I r := by
    let E : Set PlanarPath := {w | I w = r}
    have hE : MeasurableSet E := measurableSet_eq_fun hI measurable_const
    unfold integerAtom Measure.real
    change (ν ((Function.eval i) ⁻¹' E)).toReal = (θ i E).toReal
    rw [← Measure.map_apply (measurable_pi_apply i) hE, (measurePreserving_eval θ i).map_eq]
  have hTail : AtomTailBounds (fun i => integerAtom ν (X i)) c C₀ (81 * q) := by
    have he : (fun i => integerAtom ν (X i)) = fun i => integerAtom (θ i) I := by
      funext i r
      exact hMarginal i r
    rw [he]
    exact hAtoms (hN.trans hk) z hy σ
  have hq : 0 ≤ q := by
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hN.trans hk
    exact Real.log_nonneg (by linarith)
  have hm' : (m : ℝ) ≤ D * q^3 := hm.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hL' : 81 * q ≤ D * q := mul_le_mul_of_nonneg_right (le_max_right _ _) hq
  have hv' : abs (|(v : ℝ)| - (n : ℝ)) ≤ D * q^2 + 1 := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← Int.cast_sub]
    exact hv.trans (add_le_add_left (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) _)
  have hSquare : (n : ℝ)^2 = (k : ℝ)^2 := by
    dsimp [n]
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hEstimate := (hBigJump ν X hX hIndep c (81 * q) hTail n hk v hm' hL' hv').2
  rw [hSquare] at hEstimate
  exact hEstimate

end BrownianWinding

#print axioms BrownianWinding.selectedMeshBridge_sumAtom_estimate
