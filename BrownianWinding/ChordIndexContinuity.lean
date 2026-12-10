import BrownianWinding.BridgeKernel
import BrownianWinding.PathContinuity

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

end BrownianWinding
