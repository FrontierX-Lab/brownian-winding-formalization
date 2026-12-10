import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped ENNReal

private theorem exp_le_one_add_self_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2
  linarith only [h]

/-- The local exponential inequality for a bounded martingale difference.
The conditional exponential moment is bounded by the exponential of its
conditional second moment, at any admissible real tilt. -/
theorem condExp_exp_le_exp_condExp_sq {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {P : @Measure Ω m₀} [IsFiniteMeasure P] {X : Ω → ℝ} (r : ℝ)
    (hX : Integrable X P) (hX2 : Integrable (fun ω => X ω ^ 2) P)
    (hExp : Integrable (fun ω => Real.exp (r * X ω)) P)
    (hCenter : P[X | m] =ᵐ[P] 0) (hRange : ∀ᵐ ω ∂P, |r * X ω| ≤ 1) :
    ∀ᵐ ω ∂P,
      (P[(fun z => Real.exp (r * X z)) | m]) ω ≤
        Real.exp (r ^ 2 * (P[(fun z => X z ^ 2) | m]) ω) := by
  let C : Ω → ℝ := fun _ => 1
  let L : Ω → ℝ := r • X
  let Q : Ω → ℝ := r ^ 2 • fun ω => X ω ^ 2
  have hL : Integrable L P := hX.smul r
  have hQ : Integrable Q P := hX2.smul (r ^ 2)
  have hC : Integrable C P := integrable_const 1
  have hPoint : (fun ω => Real.exp (r * X ω)) ≤ᵐ[P] (C + L) + Q := by
    filter_upwards [hRange] with ω hω
    have h := exp_le_one_add_self_add_sq hω
    change Real.exp (r * X ω) ≤ 1 + r * X ω + r ^ 2 * X ω ^ 2
    convert h using 1 <;> ring
  have hCon := condExp_mono (m := m) hExp ((hC.add hL).add hQ) hPoint
  have hCL := condExp_add hC hL m
  have hCLQ := condExp_add (hC.add hL) hQ m
  have hCondL := condExp_smul (μ := P) r X m
  have hCondQ := condExp_smul (μ := P) (r ^ 2) (fun ω => X ω ^ 2) m
  have hCondC : P[C | m] = C := condExp_const hm 1
  filter_upwards [hCon, hCL, hCLQ, hCondL, hCondQ, hCenter] with ω h₀ h₁ h₂ h₃ h₄ h₅
  have hLω : (P[L | m]) ω = r * (P[X | m]) ω := by
    simpa only [L, Pi.smul_apply, smul_eq_mul] using h₃
  have hQω : (P[Q | m]) ω = r ^ 2 * (P[(fun z => X z ^ 2) | m]) ω := by
    simpa only [Q, Pi.smul_apply, smul_eq_mul] using h₄
  have hLin : (P[L | m]) ω = 0 := by rw [hLω, h₅, Pi.zero_apply, mul_zero]
  calc
    _ ≤ (P[(C + L) + Q | m]) ω := h₀
    _ = 1 + r ^ 2 * (P[(fun z => X z ^ 2) | m]) ω := by
      rw [h₂, Pi.add_apply, h₁, Pi.add_apply, hCondC]
      change 1 + (P[L | m]) ω + (P[Q | m]) ω = _
      rw [hLin, add_zero, hQω]
    _ ≤ _ := by
      rw [add_comm (1 : ℝ)]
      exact Real.add_one_le_exp _

/-- Markov's inequality on the one-sided terminal event, given the integrated
exponential supermartingale bound at the optimal admissible tilt. -/
theorem measure_terminal_event_le_freedman {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (S V : Ω → ℝ) {x v : ℝ}
    (hx : 0 ≤ x) (hv : 0 < v)
    (hExp : Integrable (fun ω => Real.exp ((x / (2 * v)) * S ω -
      (x / (2 * v)) ^ 2 * V ω)) P)
    (hMass : (∫ ω, Real.exp ((x / (2 * v)) * S ω -
      (x / (2 * v)) ^ 2 * V ω) ∂P) ≤ 1) :
    P {ω | x ≤ S ω ∧ V ω ≤ v} ≤ ENNReal.ofReal (Real.exp (-(x ^ 2 / (4 * v)))) := by
  let r := x / (2 * v)
  let G : Ω → ℝ := fun ω => Real.exp (r * S ω - r ^ 2 * V ω)
  let a : ℝ := x ^ 2 / (4 * v)
  let E : Set Ω := {ω | x ≤ S ω ∧ V ω ≤ v}
  have hr : 0 ≤ r := by positivity
  have hEval : r * x - r ^ 2 * v = a := by
    dsimp [r, a]
    field_simp [hv.ne'] <;> ring
  have hSub : E ⊆ {ω | Real.exp a ≤ G ω} := by
    intro ω hω
    change x ≤ S ω ∧ V ω ≤ v at hω
    have h₁ := mul_le_mul_of_nonneg_left hω.1 hr
    have h₂ := mul_le_mul_of_nonneg_left hω.2 (sq_nonneg r)
    change Real.exp a ≤ Real.exp (r * S ω - r ^ 2 * V ω)
    rw [← hEval]
    exact Real.exp_le_exp.mpr (sub_le_sub h₁ h₂)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := G)
    (ae_of_all _ fun ω => (Real.exp_pos _).le) hExp (Real.exp a)
  have hControl : P.real {ω | Real.exp a ≤ G ω} ≤ Real.exp (-a) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]
    exact (by rw [mul_comm]; exact hMarkov.trans hMass)
  refine (measure_mono hSub).trans ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | Real.exp a ≤ G ω})]
  exact ENNReal.ofReal_le_ofReal hControl

end BrownianWinding
