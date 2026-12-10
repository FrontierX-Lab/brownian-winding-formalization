import BrownianWinding.GeometryCore
import BrownianWinding.GluedPieces
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Set MeasureTheory
open scoped BigOperators

/-- The finite set of mesh cells whose confinement disks contain the point. -/
noncomputable def activeBridgeIndices {n : ℕ} (κ : ℝ) (z : Vertices n) (y : ℂ) :
    Finset (Fin (meshSize n)) := by
  classical
  exact Finset.univ.filter (fun i => y ∈ confinementDisk κ z i)

/-- The local overlap is the number of active bridge coordinates. -/
theorem card_activeBridgeIndices {n : ℕ} (κ : ℝ) (z : Vertices n) (y : ℂ) :
    (activeBridgeIndices κ z y).card = overlapCount κ z y := rfl

/-- Express the leading pointwise coefficient as the sum over active cells. -/
theorem activeCoefficient_eq_sum_activeBridgeIndices {n : ℕ}
    (κ : ℝ) (z : Vertices n) (y : ℂ) :
    activeCoefficient κ z y = ∑ i ∈ activeBridgeIndices κ z y,
      bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y := by
  classical
  simp [activeCoefficient, activeBridgeIndices, Finset.sum_filter]

/-- Enumerate exactly the active coordinates by the overlap count. -/
noncomputable def activeBridgeEnumeration {n : ℕ} (κ : ℝ) (z : Vertices n) (y : ℂ) :
    Fin (overlapCount κ z y) ≃ activeBridgeIndices κ z y :=
  (Finset.equivFinOfCardEq (card_activeBridgeIndices κ z y)).symm

/-- The coefficient in the large-jump bound over the enumerated coordinates
is the geometric active coefficient. -/
theorem activeCoefficient_eq_sum_activeBridgeEnumeration {n : ℕ}
    (κ : ℝ) (z : Vertices n) (y : ℂ) :
    activeCoefficient κ z y =
      ∑ j : Fin (overlapCount κ z y),
        let i := (activeBridgeEnumeration κ z y j).val
        bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y := by
  let f (i : Fin (meshSize n)) := bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y
  rw [activeCoefficient_eq_sum_activeBridgeIndices]
  change (∑ i ∈ activeBridgeIndices κ z y, f i) = ∑ j, f (activeBridgeEnumeration κ z y j).val
  rw [← Finset.sum_coe_sort]
  exact ((activeBridgeEnumeration κ z y).sum_comp (fun i => f i.val)).symm

/-- The leading coefficient is nonnegative, including at points with no active cells. -/
theorem activeCoefficient_nonneg {n : ℕ} (κ : ℝ) (z : Vertices n) (y : ℂ) :
    0 ≤ activeCoefficient κ z y := by
  rw [activeCoefficient_eq_sum_activeBridgeIndices]
  exact Finset.sum_nonneg (fun i _ => bridgeCoefficient_nonneg _ _ _ _)

/-- The active-cell leading coefficient is dominated by the sum over all cells. -/
theorem activeCoefficient_le_sum_bridgeCoefficient {n : ℕ}
    (κ : ℝ) (z : Vertices n) (y : ℂ) : activeCoefficient κ z y ≤
      ∑ i : Fin (meshSize n), bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y := by
  rw [activeCoefficient_eq_sum_activeBridgeIndices]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => bridgeCoefficient_nonneg _ _ _ _)

/-- If the observation point lies on the trace, the fallback value in the
angular-increment definition always yields chord index zero. -/
theorem chordClosedIndex_eq_zero_on_trace {w : PlanarPath} {y : ℂ}
    (hy : y ∈ pathTrace w) : chordClosedIndex w y = 0 := by
  let φ := Complex.arg ((w 1 - y) / (w 0 - y))
  have hφ₀ : -Real.pi < φ := Complex.neg_pi_lt_arg _
  have hφ₁ : φ ≤ Real.pi := Complex.arg_le_pi _
  have hπ : 0 < 2 * Real.pi := by positivity
  have ha : angularIncrement w y = 0 := by simp [angularIncrement, hy]
  unfold chordClosedIndex
  rw [ha]
  change ⌊(0 - φ) / (2 * Real.pi) + (1 / 2 : ℝ)⌋ = 0
  have hlo : -(1 / 2 : ℝ) ≤ (0 - φ) / (2 * Real.pi) :=
    (le_div_iff₀ hπ).2 (by linarith only [hφ₁])
  have hhi : (0 - φ) / (2 * Real.pi) < (1 / 2 : ℝ) :=
    (div_lt_iff₀ hπ).2 (by linarith only [hφ₀])
  simp only [zero_sub] at hlo hhi
  apply Int.floor_eq_iff.2
  norm_num
  constructor <;> linarith

/-- For a nonzero index the raw atom is precisely the off-trace atom that
appears in the original bridge winding law. -/
theorem chordClosedIndex_nonzero_atom_eq_off_trace (y : ℂ) {k : ℤ} (hk : k ≠ 0) :
    {w : PlanarPath | chordClosedIndex w y = k} =
      {w : PlanarPath | y ∉ pathTrace w ∧ chordClosedIndex w y = k} := by
  ext w
  constructor
  · intro hi
    refine ⟨?_, hi⟩
    intro hy
    exact hk (hi.symm.trans (chordClosedIndex_eq_zero_on_trace hy))
  · exact fun h => h.2

/-- By definition of the closed tube, all polygon locations are strictly
farther from a point outside the tube than the tube radius. -/
theorem tubeRadius_lt_dist_meshPolygon {n : ℕ} {z : Vertices n} {y : ℂ}
    (hy : y ∉ polygonTube z) (t : unitInterval) :
    tubeRadius n < dist y (meshPolygon z t) := by
  apply lt_of_not_ge
  intro hd
  exact hy ⟨meshPolygon z t, Or.inl ⟨t, rfl⟩, hd⟩

/-- The two endpoints of a mesh cell inherit the off-tube distance bound. -/
theorem tubeRadius_lt_mesh_endpoint_norms {n : ℕ} {z : Vertices n} {y : ℂ}
    (hy : y ∉ polygonTube z) (i : Fin (meshSize n)) :
    tubeRadius n < ‖z i.castSucc - y‖ ∧ tubeRadius n < ‖z i.succ - y‖ := by
  have h0 : meshPolygon z (meshCellParameter i 0) = z i.castSucc := by
    simpa using meshPolygon_meshCellParameter z i 0
  have h1 : meshPolygon z (meshCellParameter i 1) = z i.succ := by
    simpa using meshPolygon_meshCellParameter z i 1
  constructor
  · have hdist := tubeRadius_lt_dist_meshPolygon hy (meshCellParameter i 0)
    rw [h0, dist_comm, dist_eq_norm] at hdist
    exact hdist
  · have hdist := tubeRadius_lt_dist_meshPolygon hy (meshCellParameter i 1)
    rw [h1, dist_comm, dist_eq_norm] at hdist
    exact hdist

/-- The entire joining segment of a mesh cell lies on the polygon, so it
cannot meet a point outside the closed tube. -/
theorem not_mem_meshSegment_of_not_mem_polygonTube {n : ℕ} {z : Vertices n} {y : ℂ}
    (hy : y ∉ polygonTube z) (i : Fin (meshSize n)) :
    y ∉ segment ℝ (z i.castSucc) (z i.succ) := by
  rintro ⟨a, b, ha, hb, hab, hpoint⟩
  let t : unitInterval := ⟨b, ⟨hb, by linarith⟩⟩
  have he : meshPolygon z (meshCellParameter i t) = y := by
    rw [meshPolygon_meshCellParameter]
    change (1 - b) • z i.castSucc + b • z i.succ = y
    rw [show 1 - b = a by linarith]
    exact hpoint
  have hd := tubeRadius_lt_dist_meshPolygon hy (meshCellParameter i t)
  rw [he, dist_self] at hd
  have hr : 0 ≤ tubeRadius n := by unfold tubeRadius; positivity
  exact (not_lt_of_ge hr) hd

/-- Off the closed tube the radial parameter in the atom law has uniformly
controlled positive logarithm, with the explicit exponent from the mesh. -/
theorem logPlus_inv_bridgeU_le_off_polygonTube {n : ℕ} (hn : 3 ≤ n) {z : Vertices n}
    {y : ℂ} (hy : y ∉ polygonTube z) (i : Fin (meshSize n)) :
    logPlus (1 / bridgeU (meshStep n) (z i.castSucc) (z i.succ) y) ≤
      80 * Real.log (n : ℝ) := by
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by linarith
  have hr : 0 < tubeRadius n := by unfold tubeRadius; positivity
  have hT : (0 : ℝ) < (meshSize n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hNat : 1 ≤ meshSize n := Nat.zero_lt_of_lt i.isLt
  have hT1 : (1 : ℝ) ≤ (meshSize n : ℝ) := by exact_mod_cast hNat
  have hStep : 0 < meshStep n := by unfold meshStep; positivity
  have hStep1 : meshStep n ≤ 1 := by unfold meshStep; exact (div_le_one hT).2 hT1
  obtain ⟨hx, hz⟩ := tubeRadius_lt_mesh_endpoint_norms hy i
  have hρ : (tubeRadius n)^2 ≤ ‖z i.castSucc - y‖ * ‖z i.succ - y‖ := by
    rw [pow_two]
    exact mul_le_mul hx.le hz.le hr.le (norm_nonneg _)
  have hden : 0 < ‖z i.castSucc - y‖ * ‖z i.succ - y‖ := mul_pos (hr.trans hx) (hr.trans hz)
  have hInv : 0 < 1 / bridgeU (meshStep n) (z i.castSucc) (z i.succ) y := by
    unfold bridgeU
    exact one_div_pos.mpr (div_pos hden hStep)
  have hBound : 1 / bridgeU (meshStep n) (z i.castSucc) (z i.succ) y ≤ (n : ℝ)^80 := by
    calc
      _ = meshStep n / (‖z i.castSucc - y‖ * ‖z i.succ - y‖) := by rw [bridgeU, one_div_div]
      _ ≤ 1 / (‖z i.castSucc - y‖ * ‖z i.succ - y‖) := div_le_div_of_nonneg_right hStep1 hden.le
      _ ≤ 1 / (tubeRadius n)^2 := one_div_le_one_div_of_le (by positivity) hρ
      _ = _ := by
        unfold tubeRadius
        rw [div_pow, one_pow, one_div_div, div_one, ← pow_mul]
  have hlog : Real.log (1 / bridgeU (meshStep n) (z i.castSucc) (z i.succ) y) ≤
      80 * Real.log (n : ℝ) := by
    calc
      _ ≤ Real.log ((n : ℝ)^80) := Real.log_le_log hInv hBound
      _ = _ := by rw [Real.log_pow] <;> norm_num
  exact max_le (mul_nonneg (by norm_num) (Real.log_nonneg hn1)) hlog

end BrownianWinding

#print axioms BrownianWinding.activeCoefficient_eq_sum_activeBridgeIndices
#print axioms BrownianWinding.activeCoefficient_eq_sum_activeBridgeEnumeration
#print axioms BrownianWinding.activeCoefficient_nonneg
#print axioms BrownianWinding.activeCoefficient_le_sum_bridgeCoefficient
#print axioms BrownianWinding.chordClosedIndex_nonzero_atom_eq_off_trace
#print axioms BrownianWinding.not_mem_meshSegment_of_not_mem_polygonTube
#print axioms BrownianWinding.logPlus_inv_bridgeU_le_off_polygonTube
