import BrownianWinding.PolarBridgeAtom
import BrownianWinding.BridgeKernel
import BrownianWinding.PathContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

/-- Away from the path and its closing chord, the integer winding index is
locally constant jointly in the uniform path topology and the observation point. -/
theorem chordClosedIndex_eventually_eq (p : PlanarPath × ℂ)
    (hTrace : p.2 ∉ pathTrace p.1) (hChord : p.2 ∉ closingChord p.1) :
    ∀ᶠ q in 𝓝 p, chordClosedIndex q.1 q.2 = chordClosedIndex p.1 p.2 := by
  let phase (q : PlanarPath × ℂ) :=
    (q.1 1 - q.2) / (q.1 0 - q.2)
  let a (q : PlanarPath × ℂ) :=
    (angularIncrement q.1 q.2 - Complex.arg (phase q)) / (2 * Real.pi) + 1 / 2
  let k : ℤ := chordClosedIndex p.1 p.2
  have h₀ : p.1 0 - p.2 ≠ 0 :=
    sub_ne_zero.mpr fun h => hTrace ⟨0, h⟩
  have h₁ : p.1 1 - p.2 ≠ 0 :=
    sub_ne_zero.mpr fun h => hTrace ⟨1, h⟩
  have hφ : Complex.arg (phase p) < Real.pi :=
    (bridgePhi_mem_Ioo (show p.2 ∉ segment ℝ (p.1 0) (p.1 1) from hChord)).2
  have hSlit : phase p ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.mpr ⟨hφ.ne, div_ne_zero h₁ h₀⟩
  have hEval (t : unitInterval) : Continuous (fun q : PlanarPath × ℂ => q.1 t) :=
    (continuous_eval_const t).comp continuous_fst
  have hPhase : ContinuousAt phase p :=
    ((hEval 1).sub continuous_snd).continuousAt.div
      ((hEval 0).sub continuous_snd).continuousAt h₀
  have hArg : ContinuousAt (fun q => Complex.arg (phase q)) p :=
    (Complex.continuousAt_arg hSlit).comp hPhase
  have hAngle : ContinuousAt (fun q : PlanarPath × ℂ => angularIncrement q.1 q.2) p :=
    continuousOn_angularIncrement.continuousAt
      (isOpen_admissiblePoint.mem_nhds (show p ∈ AdmissiblePoint from hTrace))
  have hA : ContinuousAt a p :=
    ((hAngle.sub hArg).div_const (2 * Real.pi)).add continuousAt_const
  have ha : a p = (k : ℝ) + 1 / 2 := by
    dsimp only [a, phase, k]
    rw [angularIncrement_eq_arg_add_index p.1 p.2 hTrace]
    field_simp [Real.pi_ne_zero]
    <;> ring
  have haI : a p ∈ Ioo (k : ℝ) ((k : ℝ) + 1) := by
    rw [ha]
    constructor <;> linarith
  filter_upwards [hA.eventually (Ioo_mem_nhds haI.1 haI.2)] with q hq
  change ⌊a q⌋ = k
  exact Int.floor_eq_iff.mpr ⟨hq.1.le, hq.2⟩

/-- The endpoint parameterization of the actual bridge is continuous in
uniform path norm for each fixed driving sample. -/
theorem continuous_bridgePath_endpoint (h : ℝ) (x : ℂ) (w : PlanarPath) :
    Continuous (fun z : ℂ => bridgePath h x z w) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ℂ × unitInterval =>
    (1 - (p.2 : ℝ)) • x + (p.2 : ℝ) • p.1 +
      Real.sqrt h • (w p.2 - (p.2 : ℝ) • w 1))
  have hw : Continuous (fun p : ℂ × unitInterval => w p.2) := w.continuous.comp continuous_snd
  fun_prop

/-- The bridge atom mass is continuous at an endpoint off the joining
chord, assuming the actual bridge at that endpoint avoids the fixed point. -/
theorem continuousAt_bridge_chordAtom_of_ae_avoid {μ : Measure PlanarPath}
    [IsProbabilityMeasure μ] {h : ℝ} {x z y : ℂ} {k : ℤ}
    (hChord : y ∉ segment ℝ x z)
    (hStarts : ∀ᵐ w ∂μ, w 0 = 0)
    (hAvoid : ∀ᵐ w ∂μ, y ∉ pathTrace (bridgePath h x z w)) :
    ContinuousAt (fun z' : ℂ => (bridgeLaw μ h x z').real
      {w | y ∉ pathTrace w ∧ chordClosedIndex w y = k}) z := by
  classical
  let S : Set PlanarPath := {w | y ∉ pathTrace w ∧ chordClosedIndex w y = k}
  let F (z' : ℂ) (w : PlanarPath) : ℝ := S.indicator 1 (bridgePath h x z' w)
  have hS : MeasurableSet S := measurableSet_terminalWindingAtom y k
  have hF (z' : ℂ) : Measurable (F z') :=
    (measurable_const.indicator hS).comp (measurable_bridgePath h x z')
  have hEq (z' : ℂ) :
      (∫ w, F z' w ∂μ) = (bridgeLaw μ h x z').real S := by
    let G : PlanarPath → ℝ := S.indicator (fun _ => 1)
    have hG : Measurable G := measurable_const.indicator hS
    calc
      _ = ∫ w, G w ∂bridgeLaw μ h x z' :=
        (integral_map (measurable_bridgePath h x z').aemeasurable hG.aestronglyMeasurable).symm
      _ = _ := by
        change (∫ w, S.indicator (1 : PlanarPath → ℝ) w ∂bridgeLaw μ h x z') = _
        exact integral_indicator_one hS
  have hFpoint : ∀ᵐ w ∂μ, Tendsto (fun z' => F z' w) (𝓝 z) (𝓝 (F z w)) := by
    filter_upwards [hAvoid, hStarts] with w hw hw₀
    let p (z' : ℂ) : PlanarPath × ℂ := (bridgePath h x z' w, y)
    have hp : Continuous p :=
      (continuous_bridgePath_endpoint h x w).prodMk continuous_const
    have hpChord : (p z).2 ∉ closingChord (p z).1 := by
      change y ∉ segment ℝ (bridgePath h x z w 0) (bridgePath h x z w 1)
      rwa [bridgePath_zero h x z w hw₀, bridgePath_one]
    have hStable := hp.continuousAt.eventually
      (chordClosedIndex_eventually_eq (p z) hw hpChord)
    have hKeep := hp.continuousAt.eventually
      (isOpen_admissiblePoint.mem_nhds (show p z ∈ AdmissiblePoint from hw))
    have hLoc : (fun z' => F z' w) =ᶠ[𝓝 z] fun _ => F z w := by
      filter_upwards [hStable, hKeep] with z' hI hY
      have hmem : bridgePath h x z' w ∈ S ↔ bridgePath h x z w ∈ S := by
        change ((p z').2 ∉ pathTrace (p z').1 ∧ chordClosedIndex (p z').1 (p z').2 = k) ↔
          ((p z).2 ∉ pathTrace (p z).1 ∧ chordClosedIndex (p z).1 (p z).2 = k)
        simpa only [and_iff_right (show (p z').2 ∉ pathTrace (p z').1 from hY),
          and_iff_right (show (p z).2 ∉ pathTrace (p z).1 from hw), hI]
      by_cases hz' : bridgePath h x z' w ∈ S
      · simp [F, Set.indicator_of_mem hz', Set.indicator_of_mem (hmem.mp hz')]
      · simp [F, Set.indicator_of_notMem hz',
          Set.indicator_of_notMem (fun hz => hz' (hmem.mpr hz))]
    exact tendsto_const_nhds.congr' hLoc.symm
  have hBound : ∀ᶠ z' in 𝓝 z, ∀ᵐ w ∂μ, ‖F z' w‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun z' => ae_of_all μ fun w => by
      by_cases hz' : bridgePath h x z' w ∈ S <;> simp [F, hz']
  change Tendsto (fun z' : ℂ => (bridgeLaw μ h x z').real S) (𝓝 z) (𝓝 ((bridgeLaw μ h x z).real S))
  have hFuncs : (fun z' : ℂ => (bridgeLaw μ h x z').real S) =
      (fun z' : ℂ => ∫ w, F z' w ∂μ) := funext fun z' => (hEq z').symm
  rw [hFuncs, ← hEq z]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (Eventually.of_forall fun z' => (hF z').aestronglyMeasurable)
    hBound (integrable_const _) hFpoint

#print axioms chordClosedIndex_eventually_eq
#print axioms continuousAt_bridge_chordAtom_of_ae_avoid

end BrownianWinding
