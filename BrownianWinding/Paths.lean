import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

/-- Continuous path on a unit parameter interval. A path of duration `h` is
evaluated at actual time `h * s` when the parameter is `s`. -/
abbrev PlanarPath := C(unitInterval, ℂ)

/-- The increment law, with the degenerate case included for repeated times. -/
noncomputable def gaussianIncrement (t : ℝ≥0) : Measure ℂ :=
  Measure.map (fun xy : ℝ × ℝ => (xy.1 : ℂ) + (xy.2 : ℂ) * Complex.I)
    ((gaussianReal 0 t).prod (gaussianReal 0 t))

/-- Canonical characterization of planar Wiener measure on continuous paths. -/
structure IsPlanarWienerLaw (μ : Measure PlanarPath) : Prop where
  probability : IsProbabilityMeasure μ
  startsAtZero : ∀ᵐ w ∂μ, w 0 = 0
  indepIncrements : HasIndepIncrements (fun s w => w s) μ
  gaussianIncrements : ∀ (s t : unitInterval) (hst : s ≤ t),
    Measure.map (fun w : PlanarPath => w t - w s) μ =
      gaussianIncrement ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩

/-- The endpoint-pinned Gaussian bridge on the unit parameter interval. -/
noncomputable def bridgePath (h : ℝ) (x z : ℂ) (w : PlanarPath) : PlanarPath :=
  ⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • z +
      Real.sqrt h • (w t - (t : ℝ) • w 1), by fun_prop⟩

@[simp] theorem bridgePath_one (h : ℝ) (x z : ℂ) (w : PlanarPath) :
    bridgePath h x z w 1 = z := by
  simp [bridgePath]

theorem bridgePath_zero (h : ℝ) (x z : ℂ) (w : PlanarPath) (hw : w 0 = 0) :
    bridgePath h x z w 0 = x := by
  simp [bridgePath, hw]

theorem measurable_bridgePath (h : ℝ) (x z : ℂ) : Measurable (bridgePath h x z) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun w : PlanarPath => (1 - (t : ℝ)) • x + (t : ℝ) • z +
    Real.sqrt h • (w t - (t : ℝ) • w 1))
  have ht := ContinuousMap.measurable_eval (Y := ℂ) t
  have h₁ := ContinuousMap.measurable_eval (Y := ℂ) (1 : unitInterval)
  fun_prop

/-- Bridge measure obtained by subtracting the linear terminal component. -/
noncomputable def bridgeLaw (μ : Measure PlanarPath) (h : ℝ) (x z : ℂ) :
    Measure PlanarPath :=
  Measure.map (bridgePath h x z) μ

/-- Brownian motion at fixed duration, with time normalized to the unit interval. -/
noncomputable def motionPath (h : ℝ) (w : PlanarPath) : PlanarPath :=
  ⟨fun t => Real.sqrt h • w t, by fun_prop⟩

/-- The path trace. -/
def pathTrace (w : PlanarPath) : Set ℂ := range w

/-- The segment used to close an open path. -/
def closingChord (w : PlanarPath) : Set ℂ := segment ℝ (w 0) (w 1)

/-- A path translated by `-y` as a path in the punctured plane. -/
def puncturedPath (w : PlanarPath) (y : ℂ) (hy : y ∉ pathTrace w) :
    C(unitInterval, {z : ℂ // z ≠ 0}) :=
  ⟨fun t => ⟨w t - y, sub_ne_zero.mpr fun he => hy ⟨t, he⟩⟩,
    (w.continuous.sub continuous_const).subtype_mk _⟩

/-- Lift the translated path to the exponential covering, with initial
logarithm fixed to the principal logarithm. -/
noncomputable def logLift (w : PlanarPath) (y : ℂ) (hy : y ∉ pathTrace w) : PlanarPath :=
  Complex.isCoveringMap_exp.liftPath (puncturedPath w y hy) (Complex.log (w 0 - y))
    (Subtype.ext (Complex.exp_log (sub_ne_zero.mpr fun he => hy ⟨0, he⟩)).symm)

theorem exp_logLift (w : PlanarPath) (y : ℂ) (hy : y ∉ pathTrace w) (t : unitInterval) :
    Complex.exp (logLift w y hy t) = w t - y := by
  unfold logLift
  exact congrArg Subtype.val (congr_fun (Complex.isCoveringMap_exp.liftPath_lifts
    (puncturedPath w y hy) (Complex.log (w 0 - y)) _) t)

/-- The net change of the continuous lifted angle, defined off the trace.
The value on the trace is unused by all angular sectors. -/
noncomputable def angularIncrement (w : PlanarPath) (y : ℂ) : ℝ :=
  open Classical in
  if hy : y ∉ pathTrace w then ((logLift w y hy 1) - (logLift w y hy 0)).im else 0

/-- Chord-closed degree, with the return angle represented by the negative
principal argument of the forward chord. Off the path and chord, the
expression before rounding is an integer. -/
noncomputable def chordClosedIndex (w : PlanarPath) (y : ℂ) : ℤ :=
  ⌊(angularIncrement w y - Complex.arg ((w 1 - y) / (w 0 - y))) / (2 * Real.pi)
    + (1 / 2 : ℝ)⌋

/-- The winding index exactly recovers the integral turn term in the
lifted angular increment. In particular the floor in its definition has no
effect on the integral value. -/
theorem angularIncrement_eq_arg_add_index (w : PlanarPath) (y : ℂ)
    (hy : y ∉ pathTrace w) :
    angularIncrement w y = Complex.arg ((w 1 - y) / (w 0 - y)) +
      (chordClosedIndex w y : ℝ) * (2 * Real.pi) := by
  have hne (t : unitInterval) : w t - y ≠ 0 :=
    sub_ne_zero.mpr fun he => hy ⟨t, he⟩
  have hexp : Complex.exp (logLift w y hy 1 - logLift w y hy 0) =
      Complex.exp (Complex.log ((w 1 - y) / (w 0 - y))) := by
    rw [Complex.exp_sub, exp_logLift, exp_logLift, Complex.exp_log (div_ne_zero (hne 1) (hne 0))]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hangle : angularIncrement w y = Complex.arg ((w 1 - y) / (w 0 - y)) +
      (k : ℝ) * (2 * Real.pi) := by
    rw [angularIncrement, dif_pos hy]
    simpa [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.mul_re] using
      congrArg Complex.im hk
  have hindex : chordClosedIndex w y = k := by
    unfold chordClosedIndex
    have hquot : (angularIncrement w y - Complex.arg ((w 1 - y) / (w 0 - y))) /
        (2 * Real.pi) = (k : ℝ) := by
      rw [hangle]
      field_simp [Real.pi_ne_zero]
      <;> ring
    rw [hquot, Int.floor_intCast_add]
    norm_num
  simpa [hindex] using hangle

/-- Sector conventions in §1.2 and Remark 1.2. -/
inductive Convention
  | angle
  | chord
  | werner
  deriving DecidableEq

/-- Index sectors exclude the trace and, for the chord convention, the
closing segment. Angular sectors use the half-open angular interval. -/
noncomputable def sector (c : Convention) (w : PlanarPath) (n : ℤ) : Set ℂ :=
  match c with
  | .chord => {y | y ∉ pathTrace w ∧ y ∉ closingChord w ∧ chordClosedIndex w y = n}
  | .angle => {y | y ∉ pathTrace w ∧
      2 * Real.pi * n ≤ angularIncrement w y ∧
      angularIncrement w y < 2 * Real.pi * ((n : ℝ) + 1)}
  | .werner => {y | y ∉ pathTrace w ∧
      let φ := Complex.arg (w 0 - y)
      let a := angularIncrement w y + (if φ < 0 then φ + 2 * Real.pi else φ)
      2 * Real.pi * n ≤ a ∧ a < 2 * Real.pi * ((n : ℝ) + 1)}

noncomputable def sectorArea (c : Convention) (w : PlanarPath) (n : ℤ) : ℝ :=
  (volume (sector c w n)).toReal

noncomputable def cumulativeSector (w : PlanarPath) (N : ℕ) : Set ℂ :=
  {y | y ∉ pathTrace w ∧ y ∉ closingChord w ∧ (N : ℤ) ≤ chordClosedIndex w y}

noncomputable def cumulativeArea (w : PlanarPath) (N : ℕ) : ℝ :=
  (volume (cumulativeSector w N)).toReal

noncomputable def sectorMeasure (c : Convention) (w : PlanarPath) (n : ℤ) : Measure ℂ :=
  ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2) • volume.restrict (sector c w n)

/-- Occupation measure as the pushforward of Lebesgue measure on the time
interval. The unit interval carries ordinary length measure, of mass one. -/
noncomputable def occupationMeasure (h : ℝ) (w : PlanarPath) : Measure ℂ :=
  ENNReal.ofReal h • Measure.map w (Measure.comap Subtype.val (volume : Measure ℝ))

noncomputable def sectorRate (n : ℕ) : ℝ :=
  (Real.log n) ^ 13 / n

/-- Almost-sure two-sided eventual bound at a single level. -/
def IsAlmostSureSectorBound (μ : Measure PlanarPath) (X : ℤ → PlanarPath → ℝ) : Prop :=
  ∀ᵐ w ∂μ, ∃ C > 0, ∃ N ≥ 3, ∀ n : ℤ, N ≤ n.natAbs →
    |X n w| ≤ C * sectorRate n.natAbs

end BrownianWinding
