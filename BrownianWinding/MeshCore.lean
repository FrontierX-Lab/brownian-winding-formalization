import BrownianWinding.Paths
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open Set MeasureTheory
open scoped ENNReal NNReal Topology

/-- The even integer `2⌈n^10/2⌉`. -/
def meshSize (n : ℕ) : ℕ := 2 * ((n ^ 10 + 1) / 2)

noncomputable def meshStep (n : ℕ) : ℝ := 1 / meshSize n
noncomputable def meshRange (κ : ℝ) (n : ℕ) : ℝ := Real.sqrt (κ * Real.log n)
noncomputable def meshRadius (κ : ℝ) (n : ℕ) : ℝ := meshRange κ n * Real.sqrt (meshStep n)
noncomputable def tubeRadius (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 40

abbrev Vertices (n : ℕ) := Fin (meshSize n + 1) → ℂ

noncomputable def meshTime (n : ℕ) (i : Fin (meshSize n + 1)) : unitInterval :=
  ⟨(i.val : ℝ) / meshSize n, by
    by_cases h : (meshSize n : ℝ) = 0
    · simp [h]
    · have hp : (0 : ℝ) < meshSize n := lt_of_le_of_ne (by positivity) (Ne.symm h)
      refine ⟨by positivity, (div_le_one hp).2 ?_⟩
      exact_mod_cast Nat.lt_succ_iff.mp i.isLt⟩

noncomputable def meshVertices (w : PlanarPath) (n : ℕ) : Vertices n :=
  fun i => w (meshTime n i)

/-- A mesh subinterval, viewed as a continuous path with unit time parameter. -/
noncomputable def meshRestriction {n : ℕ} (w : PlanarPath) (i : Fin (meshSize n)) :
    PlanarPath :=
  let t (s : unitInterval) : unitInterval :=
    ⟨((i.val : ℝ) + (s : ℝ)) / meshSize n, by
      have hT : (0 : ℝ) < meshSize n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
      have hi : (i.val : ℝ) + 1 ≤ meshSize n := by exact_mod_cast i.isLt
      exact ⟨div_nonneg (add_nonneg (by positivity) s.prop.1) hT.le,
        (div_le_one hT).2 ((add_le_add le_rfl s.prop.2).trans hi)⟩⟩
  ⟨fun u => w (t u), w.continuous.comp (by
    apply Continuous.subtype_mk
    fun_prop)⟩

/-- Polygonal interpolation by the continuous piecewise linear functions
which are 1 at a mesh vertex and 0 at all other mesh vertices. -/
noncomputable def meshPolygon {n : ℕ} (z : Vertices n) : PlanarPath :=
  ⟨fun t => ∑ i : Fin (meshSize n + 1),
      max 0 (1 - |(meshSize n : ℝ) * (t : ℝ) - (i.val : ℝ)|) • z i, by fun_prop⟩

/-- Closed tube about the polygon and its return segment. -/
noncomputable def polygonTube {n : ℕ} (z : Vertices n) : Set ℂ :=
  {y | ∃ u ∈ pathTrace (meshPolygon z) ∪ closingChord (meshPolygon z),
    dist y u ≤ tubeRadius n}

noncomputable def confinementDisk {n : ℕ} (κ : ℝ) (z : Vertices n)
    (i : Fin (meshSize n)) : Set ℂ :=
  Metric.ball (z i.castSucc) (meshRadius κ n)

noncomputable def overlapCount {n : ℕ} (κ : ℝ) (z : Vertices n) (y : ℂ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin (meshSize n) => y ∈ confinementDisk κ z i)).card

/-- Deterministic inequalities defining a good vertex configuration in (5.2). -/
def GoodMesh {n : ℕ} (κ C : ℝ) (z : Vertices n) : Prop :=
  (∀ i, ‖z i‖ ≤ meshRange κ n) ∧
  (∀ i : Fin (meshSize n), ‖z i.succ - z i.castSucc‖ ≤ meshRadius κ n / 2) ∧
  (∀ y, (overlapCount κ z y : ℝ) ≤ C * (Real.log n) ^ 3) ∧
  (∀ y ∉ polygonTube z, |(chordClosedIndex (meshPolygon z) y : ℝ)| ≤
    C * (Real.log n) ^ 2) ∧
  let α := (volume (polygonTube z)).toReal
  α ≤ 2 * tubeRadius n * (meshRange κ n * Real.sqrt (meshSize n) / 2 +
    meshRange κ n) + Real.pi * (meshSize n + 1) * tubeRadius n ^ 2 ∧
  α ≤ C * (1 / (n : ℝ) ^ 35) * Real.sqrt (Real.log n)

/-- Short bridge with endpoints from the mesh, parameterized on `[0,1]`. -/
noncomputable def meshBridgeLaw {n : ℕ} (μ : Measure PlanarPath) (z : Vertices n)
    (i : Fin (meshSize n)) : Measure PlanarPath :=
  bridgeLaw μ (meshStep n) (z i.castSucc) (z i.succ)

def staysIn (D : Set ℂ) : Set PlanarPath := {w | ∀ s, w s ∈ D}

/-- A continuous path remains in the open disk exactly when its uniform
distance from the constant central path is smaller than the radius. -/
theorem measurableSet_staysIn_ball (x : ℂ) (r : ℝ) :
    MeasurableSet (staysIn (Metric.ball x r)) := by
  let w₀ : PlanarPath := ContinuousMap.const unitInterval x
  have heq : staysIn (Metric.ball x r) = {w : PlanarPath | ‖w - w₀‖ < r} := by
    ext w
    change (∀ t, dist (w t) x < r) ↔ ‖w - w₀‖ < r
    rw [ContinuousMap.norm_lt_iff_of_nonempty]
    simp [w₀, dist_eq_norm]
  rw [heq]
  exact (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet

/-- Restrict each short-bridge law to its confinement event, then normalize.
The conditioning is used only when this event has positive probability. -/
noncomputable def confinedBridgeLaw {n : ℕ} (μ : Measure PlanarPath) (κ : ℝ)
    (z : Vertices n) (i : Fin (meshSize n)) : Measure PlanarPath :=
  let P := meshBridgeLaw μ z i
  let E := staysIn (confinementDisk κ z i)
  (P E)⁻¹ • P.restrict E

noncomputable def confinedProductLaw {n : ℕ} (μ : Measure PlanarPath) (κ : ℝ)
    (z : Vertices n) : Measure (Fin (meshSize n) → PlanarPath) :=
  Measure.pi (confinedBridgeLaw μ κ z)

/-- Local time on one mesh cell, extended by constants off that cell for
the purpose of gluing continuous paths. -/
noncomputable def cellTime {n : ℕ} (i : Fin (meshSize n)) (t : unitInterval) : unitInterval :=
  ⟨min 1 (max 0 ((meshSize n : ℝ) * (t : ℝ) - i.val)),
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩

/-- Concatenation of bridges with the indicated endpoints. Write the glued
path as the polygon plus deviations from the chords, each extended by zero
off its own mesh interval. -/
noncomputable def glueMesh {n : ℕ} (z : Vertices n)
    (w : Fin (meshSize n) → PlanarPath) : PlanarPath :=
  ⟨fun t => meshPolygon z t + ∑ i : Fin (meshSize n),
      let u := cellTime i t
      w i u - ((1 - (u : ℝ)) • w i 0 + (u : ℝ) • w i 1), by
    have hcell (i : Fin (meshSize n)) : Continuous (cellTime i) := by
      apply Continuous.subtype_mk
      fun_prop
    fun_prop⟩

noncomputable def confinedAreaMean {n : ℕ} (μ : Measure PlanarPath)
    (κ : ℝ) (z : Vertices n) (c : Convention) (k : ℤ) : ℝ :=
  ∫ w, sectorArea c (glueMesh z w) k ∂confinedProductLaw μ κ z

end BrownianWinding
