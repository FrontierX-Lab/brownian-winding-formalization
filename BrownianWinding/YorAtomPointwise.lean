import BrownianWinding.PolarBridgeAtom
import BrownianWinding.AtomContinuity
import BrownianWinding.AffineChord
import BrownianWinding.BridgePointAvoidance
import BrownianWinding.YorKernelContinuity
import Mathlib.MeasureTheory.Measure.OpenPos

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- A moving terminal endpoint stays off the observation chord locally. -/
theorem isOpen_offTerminalChord (x y : ℂ) : IsOpen {z : ℂ | y ∉ segment ℝ x z} := by
  let T : ℂ → PlanarPath × ℂ := fun z => (affineChordPath x z, y)
  have hPath : Continuous (fun z : ℂ => affineChordPath x z) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : ℂ × unitInterval => (1 - (q.2 : ℝ)) • x + (q.2 : ℝ) • q.1)
    fun_prop
  have hT : Continuous T := hPath.prodMk continuous_const
  have hEq : {z : ℂ | y ∉ segment ℝ x z} =
      T ⁻¹' {p : PlanarPath × ℂ | p.2 ∈ closingChord p.1}ᶜ := by
    ext z
    simp [T, closingChord]
  rw [hEq]
  exact isClosed_closingChord_joint.isOpen_compl.preimage hT

/-- The trace-avoiding bridge atom is a continuous function of its terminal
endpoint on the set of observation points off the joining chord. -/
theorem continuousOn_bridgeAtom_offTerminalChord {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) (x y : ℂ) (k : ℤ) :
    ContinuousOn
      (fun z : ℂ => (bridgeLaw μ h x z).real {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k})
      {z : ℂ | y ∉ segment ℝ x z} := by
  letI : IsProbabilityMeasure μ := hμ.probability
  intro z hz
  change y ∉ segment ℝ x z at hz
  have hx : x ≠ y := fun he => hz (by rw [← he]; exact left_mem_segment ℝ x z)
  have hz' : z ≠ y := fun he => hz (by rw [← he]; exact right_mem_segment ℝ x z)
  have hAvoid := bridgeLaw_ae_avoids_point hμ hh hx hz'
  have hTest : MeasurableSet {w : PlanarPath | y ∉ pathTrace w} := by
    let T : PlanarPath → PlanarPath × ℂ := fun w => (w, y)
    have hT : Measurable T := measurable_id.prodMk measurable_const
    change MeasurableSet (T ⁻¹' AdmissiblePoint)
    exact isOpen_admissiblePoint.measurableSet.preimage hT
  have hAvoid' : ∀ᵐ w ∂μ, y ∉ pathTrace (bridgePath h x z w) :=
    (ae_map_iff (measurable_bridgePath h x z).aemeasurable hTest).1 hAvoid
  exact (continuousAt_bridge_chordAtom_of_ae_avoid (k := k) hz hμ.startsAtZero hAvoid').continuousWithinAt

/-- Yor's signed noncentral expression is continuous on each off-chord
endpoint domain. Both signed resolvent arguments stay away from zero locally. -/
theorem continuousOn_yorAtom_offTerminalChord {h : ℝ} (hh : 0 < h) (x y : ℂ)
    {k : ℤ} (hk : k ≠ 0) :
    ContinuousOn (fun z : ℂ =>
      let u := bridgeU h x z y
      let φ := bridgePhi x z y
      let θ := 2 * Real.pi * (k : ℝ) + φ
      Real.exp (-u * Real.cos φ) *
        (External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi)))
      {z : ℂ | y ∉ segment ℝ x z} := by
  intro z hz
  change y ∉ segment ℝ x z at hz
  exact (continuousAt_yorBridgeExpression hh hz hk).continuousWithinAt

/-- The almost-everywhere analytic identification of the two winding
densities implies the original exact Yor atom at every off-chord endpoint. -/
theorem yorBridgeAtom_of_lifted_and_analytic {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x z y : ℂ} (hh : 0 < h) (hy : y ∉ segment ℝ x z) {k : ℤ} (hk : k ≠ 0)
    (hDensity : Measure.map (terminalLiftObservable h x y) μ =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p =>
        if 0 < p.1 then ENNReal.ofReal (p.1 * liftedEndpointDensity h ‖x - y‖ p.1 p.2) else 0))
    (hAnalytic : ∀ᵐ q ∂(volume : Measure ℂ).restrict {q | y ∉ segment ℝ x q},
      let u := bridgeU h x q y
      let φ := bridgePhi x q y
      let θ := 2 * Real.pi * (k : ℝ) + φ
      max (liftedEndpointDensity h ‖x - y‖ ‖q - y‖ θ) 0 / heatKernel h x q =
        Real.exp (-u * Real.cos φ) *
          (External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi))) :
    let u := bridgeU h x z y
    let φ := bridgePhi x z y
    let θ := 2 * Real.pi * (k : ℝ) + φ
    (bridgeLaw μ h x z).real {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k} =
      Real.exp (-u * Real.cos φ) * (External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi)) := by
  have hxy : x ≠ y := fun he => hy (by rw [← he]; exact left_mem_segment ℝ x z)
  have hhAE := ae_bridgeWindingAtom_real_of_liftedDensity hμ hh hxy k hDensity
  have hEq : (fun q : ℂ =>
      (bridgeLaw μ h x q).real {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k}) =ᵐ[
        (volume : Measure ℂ).restrict {q | y ∉ segment ℝ x q}]
      (fun q : ℂ =>
        let u := bridgeU h x q y
        let φ := bridgePhi x q y
        let θ := 2 * Real.pi * (k : ℝ) + φ
        Real.exp (-u * Real.cos φ) *
          (External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi))) := by
    filter_upwards [hhAE, hAnalytic] with q hBridge hYor
    exact hBridge.trans hYor
  exact Measure.eqOn_open_of_ae_eq hEq (isOpen_offTerminalChord x y)
    (continuousOn_bridgeAtom_offTerminalChord hμ hh x y k)
    (continuousOn_yorAtom_offTerminalChord hh x y hk) hy

end BrownianWinding
