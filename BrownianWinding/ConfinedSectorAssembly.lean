import BrownianWinding.FiniteProductSelection
import BrownianWinding.PointwiseEventGeometry
import BrownianWinding.SelectedBridgeSum
import BrownianWinding.MeshTarget
import BrownianWinding.MeshPointAvoidance
import BrownianWinding.ConfinementGeneric

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal BigOperators

set_option maxHeartbeats 1200000 in
/-- Equation (6.4) for each winding convention and both signs of the level. -/
theorem pointwiseConfinedSector_complete (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ κ B : ℝ, 0 < κ → 0 < B → ∃ C > 0, ∃ N : ℕ, 3 ≤ N ∧ ∀ (k : ℤ), N ≤ k.natAbs →
      ∀ z : Vertices k.natAbs, GoodMesh κ B z →
      ∀ η : ℝ, 0 ≤ η →
      (∀ i : Fin (meshSize k.natAbs),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) →
      (∀ i : Fin (meshSize k.natAbs),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0) →
      ∀ (y : ℂ), y ∉ polygonTube z → ∀ c : Convention,
      let p := (confinedProductLaw μ κ z {w | y ∈ sector c (glueMesh z w) k}).toReal
      let a := activeCoefficient κ z y
      |p - a / (k : ℝ) ^ 2| ≤ C * sectorRate k.natAbs * a / (k : ℝ) ^ 2 +
        (overlapCount κ z y : ℝ) * η := by
  intro κ B _ _
  obtain ⟨C, hC, N, hN, hSum⟩ := selectedMeshBridge_sumAtom_estimate μ hμ B
  refine ⟨C, hC, N, hN, ?_⟩
  intro k hk z hz η hη hExit hPos y hy c
  let n := k.natAbs
  let m := overlapCount κ z y
  let σ (j : Fin m) : Fin (meshSize n) := (activeBridgeEnumeration κ z y j).val
  let θ (i : Fin (meshSize n)) := confinedBridgeLaw μ κ z i
  let P (j : Fin m) := meshBridgeLaw μ z (σ j)
  let Q (j : Fin m) := θ (σ j)
  let X (j : Fin m) (w : Fin m → PlanarPath) := chordClosedIndex (w j) y
  let v := targetIndex (meshPolygon z) c k y - chordClosedIndex (meshPolygon z) y
  let A : Set (Fin m → PlanarPath) := {w | ∑ j, X j w = v}
  let S : Set (Fin (meshSize n) → PlanarPath) := {w | y ∈ sector c (glueMesh z w) k}
  let a := activeCoefficient κ z y
  let select (w : Fin (meshSize n) → PlanarPath) (j : Fin m) := w (σ j)
  letI : ∀ i, IsProbabilityMeasure (θ i) := fun i => probability_confinedBridgeLaw μ hμ κ z i (hPos i)
  letI : ∀ j, IsProbabilityMeasure (P j) := fun j => probability_meshBridgeLaw μ hμ z (σ j)
  have hT : 0 < meshSize n := by
    have hn : 0 < n := (by decide : 0 < 3).trans_le (hN.trans hk)
    have hPow : 0 < n^10 := pow_pos hn _
    unfold meshSize
    omega
  have hX (j : Fin m) : Measurable (X j) := by
    have hEval : Measurable (fun w : Fin m → PlanarPath => w j) := measurable_pi_apply j
    exact measurable_chordClosedIndex_joint.comp (hEval.prodMk measurable_const)
  have hA : MeasurableSet A := by
    change MeasurableSet {w : Fin m → PlanarPath | (∑ j, X j w) = v}
    exact measurableSet_eq_fun (Finset.measurable_fun_sum _ (fun j _ => hX j)) measurable_const
  have hSupport : ∀ᵐ w ∂Measure.pi θ, ∀ i,
      (w i 0 = z i.castSucc ∧ w i 1 = z i.succ) ∧
        w i ∈ staysIn (confinementDisk κ z i) ∧ y ∉ pathTrace (w i) :=
    confinedProductLaw_ae_support_off_polygonTube μ hμ κ hPos hy
  have hSEq : S =ᵐ[Measure.pi θ] select ⁻¹' A := by
    filter_upwards [hSupport] with w hw
    exact propext (mem_glued_sector_iff_active_sum hT (fun i => (hw i).1)
      (fun i => (hw i).2.1) hy (fun i => (hw i).2.2) c k)
  have hProj : MeasurePreserving select (Measure.pi θ) (Measure.pi Q) :=
    measurePreserving_select_product θ (activeBridgeIndices κ z y) (activeBridgeEnumeration κ z y)
  have hSMass : confinedProductLaw μ κ z S = Measure.pi Q A := by
    change Measure.pi θ S = _
    rw [measure_congr hSEq, ← Measure.map_apply hProj.measurable hA, hProj.map_eq]
  let E (j : Fin m) := staysIn (confinementDisk κ z (σ j))
  have hTV : |(Measure.pi P).real A - (Measure.pi Q).real A| ≤ (m : ℝ) * η := by
    have hEvent := pi_normalizeRestrict_event_error P E (fun j => measurableSet_staysIn_ball _ _)
      (fun j => hPos (σ j)) hA
    refine hEvent.trans ?_
    calc
      (∑ j, (P j).real (E j)ᶜ) ≤ ∑ _j : Fin m, η := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        simpa only [Measure.real, ENNReal.toReal_ofReal hη] using
          (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hExit (σ j)))
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hShift : |((v - k : ℤ) : ℝ)| ≤ B * Real.log (n : ℝ)^2 + 1 :=
    meshTargetIndex_displacement hz (meshPolygon z) c k y hy
  have hCoef : a = ∑ j : Fin m, bridgeCoefficient (meshStep n) (z (σ j).castSucc) (z (σ j).succ) y :=
    activeCoefficient_eq_sum_activeBridgeEnumeration κ z y
  have hRaw := hSum k hk z hy σ (hz.2.2.1 y) v hShift
  change |(Measure.pi P).real A - _| ≤ _ at hRaw
  rw [← hCoef] at hRaw
  have hn₀ : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hSquare : (k : ℝ)^2 = (n : ℝ)^2 := by
    dsimp [n]
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  have hRate : C * a * Real.log (n : ℝ)^13 / (n : ℝ)^3 =
      C * sectorRate n * a / (k : ℝ)^2 := by
    rw [hSquare, sectorRate]
    field_simp [hn₀.ne']
    <;> ring
  rw [hRate] at hRaw
  change |(confinedProductLaw μ κ z S).toReal - a / (k : ℝ)^2| ≤ _
  rw [hSMass]
  change |(Measure.pi Q).real A - a / (k : ℝ)^2| ≤ _
  calc
    _ ≤ |(Measure.pi Q).real A - (Measure.pi P).real A| +
        |(Measure.pi P).real A - a / (k : ℝ)^2| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [abs_sub_comm ((Measure.pi Q).real A) ((Measure.pi P).real A), add_comm]
      exact add_le_add hRaw hTV

#print axioms pointwiseConfinedSector_complete

/-- Equation (6.4). The exit bounds used here are for the original laws. -/
theorem pointwiseConfinedSector (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ κ B : ℝ, 0 < κ → 0 < B → ∃ C > 0, ∃ N : ℕ, 3 ≤ N ∧ ∀ (k : ℤ), N ≤ k.natAbs →
      ∀ z : Vertices k.natAbs, GoodMesh κ B z →
      ∀ η : ℝ, 0 ≤ η →
      (∀ i : Fin (meshSize k.natAbs),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) →
      (∀ i : Fin (meshSize k.natAbs),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0) →
      ∀ (y : ℂ), y ∉ polygonTube z → ∀ c : Convention,
      let p := (confinedProductLaw μ κ z {w | y ∈ sector c (glueMesh z w) k}).toReal
      let a := activeCoefficient κ z y
      |p - a / (k : ℝ) ^ 2| ≤ C * sectorRate k.natAbs * a / (k : ℝ) ^ 2 +
        (overlapCount κ z y : ℝ) * η :=
  pointwiseConfinedSector_complete μ hμ

#print axioms pointwiseConfinedSector

end BrownianWinding
