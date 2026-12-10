import BrownianWinding.BridgePointAvoidance
import BrownianWinding.ConfinedBridgeSupport
import BrownianWinding.GluedPieces
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- A point outside the polygon tube is almost surely avoided by each mesh bridge. -/
theorem meshBridgeLaw_ae_avoids_off_polygonTube (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) {n : ℕ} {z : Vertices n} {y : ℂ}
    (hy : y ∉ polygonTube z) (i : Fin (meshSize n)) :
    ∀ᵐ w ∂meshBridgeLaw μ z i, y ∉ pathTrace w := by
  have hSize : 0 < (meshSize n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hStep : 0 < meshStep n := one_div_pos.mpr hSize
  have hRadius : 0 ≤ tubeRadius n := by unfold tubeRadius; positivity
  have hVertex {v : ℂ} (hv : v ∈ pathTrace (meshPolygon z)) : v ≠ y := by
    intro he
    apply hy
    exact ⟨y, Or.inl (he ▸ hv), by simpa only [dist_self] using hRadius⟩
  have hStart : z i.castSucc ≠ y := hVertex
    ⟨meshCellParameter i 0, by simpa using meshPolygon_meshCellParameter z i 0⟩
  have hEnd : z i.succ ≠ y := hVertex
    ⟨meshCellParameter i 1, by simpa using meshPolygon_meshCellParameter z i 1⟩
  exact bridgeLaw_ae_avoids_point hμ hStep hStart hEnd

/-- Each conditioned coordinate has its prescribed endpoints, stays confined,
and almost surely avoids any point outside the polygon tube. -/
theorem confinedBridgeLaw_ae_support_off_polygonTube (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) {n : ℕ} (κ : ℝ) {z : Vertices n} {y : ℂ}
    (hy : y ∉ polygonTube z) (i : Fin (meshSize n)) :
    ∀ᵐ w ∂confinedBridgeLaw μ κ z i,
      (w 0 = z i.castSucc ∧ w 1 = z i.succ) ∧
        w ∈ staysIn (confinementDisk κ z i) ∧ y ∉ pathTrace w := by
  have hMeas : MeasurableSet (staysIn (confinementDisk κ z i)) := measurableSet_staysIn_ball _ _
  have hConfined : ∀ᵐ w ∂confinedBridgeLaw μ κ z i,
      w ∈ staysIn (confinementDisk κ z i) :=
    (confinedBridgeLaw_absolutelyContinuous_restrict μ κ z i).ae_le (ae_restrict_mem hMeas)
  have hAC := confinedBridgeLaw_absolutelyContinuous μ κ z i
  have hEnds : ∀ᵐ w ∂confinedBridgeLaw μ κ z i, w 0 = z i.castSucc ∧ w 1 = z i.succ :=
    hAC.ae_le (ae_meshBridgeLaw_endpoints μ hμ z i)
  have hAvoid : ∀ᵐ w ∂confinedBridgeLaw μ κ z i, y ∉ pathTrace w :=
    hAC.ae_le (meshBridgeLaw_ae_avoids_off_polygonTube μ hμ hy i)
  exact hEnds.and (hConfined.and hAvoid)

/-- On the actual confined product, all cell endpoint, confinement, and
off-tube avoidance conditions hold together almost surely. -/
theorem confinedProductLaw_ae_support_off_polygonTube (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) {n : ℕ} (κ : ℝ) {z : Vertices n} {y : ℂ}
    (hPos : ∀ i : Fin (meshSize n), meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0)
    (hy : y ∉ polygonTube z) :
    ∀ᵐ w ∂confinedProductLaw μ κ z, ∀ i,
      (w i 0 = z i.castSucc ∧ w i 1 = z i.succ) ∧
        w i ∈ staysIn (confinementDisk κ z i) ∧ y ∉ pathTrace (w i) := by
  let θ := confinedBridgeLaw μ κ z
  letI : ∀ i, IsProbabilityMeasure (θ i) := fun i => probability_confinedBridgeLaw μ hμ κ z i (hPos i)
  change ∀ᵐ w ∂Measure.pi θ, ∀ i, _
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval θ i).quasiMeasurePreserving.ae
    (confinedBridgeLaw_ae_support_off_polygonTube μ hμ κ hy i)

#print axioms meshBridgeLaw_ae_avoids_off_polygonTube
#print axioms confinedBridgeLaw_ae_support_off_polygonTube
#print axioms confinedProductLaw_ae_support_off_polygonTube

end BrownianWinding
