import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- Exponential Markov estimate from the finite-horizon Kac moment bounds.
The factorial from the moments cancels the exponential-series coefficient. -/
theorem exponential_tail_of_kac_moments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Ω → ℝ) (hS : Measurable S) {T U : ℝ}
    (hT : 0 ≤ T) (hU : 0 < U) (hBound : ∀ w, 0 ≤ S w ∧ S w ≤ T)
    (hMom : ∀ k : ℕ, (∫ w, S w ^ k ∂P) ≤ (k.factorial : ℝ) * U ^ k)
    (a : ℝ) :
    P {w | 2 * U * a < S w} ≤ ENNReal.ofReal (2 * Real.exp (-a)) := by
  let F (k : ℕ) (w : Ω) := S w ^ k / ((2 * U) ^ k * (k.factorial : ℝ))
  have hden (k : ℕ) : 0 < (2 * U) ^ k * (k.factorial : ℝ) := by positivity
  have hFn (k : ℕ) (w : Ω) : 0 ≤ F k w :=
    div_nonneg (pow_nonneg (hBound w).1 _) (hden _).le
  have hmeas (k : ℕ) : Measurable (F k) := (hS.pow_const _).div_const _
  have hFi (k : ℕ) : Integrable (F k) P := by
    apply (integrable_const (T ^ k / ((2 * U) ^ k * (k.factorial : ℝ)))).mono'
      (hmeas k).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (hFn _ _)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hBound w).1 (hBound w).2 _) (hden _).le
  have hFmean (k : ℕ) : (∫ w, F k w ∂P) ≤ ((1 : ℝ) / 2) ^ k := by
    change (∫ w, S w ^ k / ((2 * U) ^ k * (k.factorial : ℝ)) ∂P) ≤ _
    rw [integral_div]
    refine (div_le_div_of_nonneg_right (hMom k) (hden _).le).trans_eq ?_
    rw [mul_pow, div_pow, one_pow]
    have hfact : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfact, hU.ne']
  have hseries : ∀ w, (∑' k : ℕ, F k w) = Real.exp (S w / (2 * U)) := by
    intro w
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    congr 1
    funext k
    simp only [F, div_pow, div_div]
  have hGeo : Summable (fun k : ℕ => ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hSum : Summable (fun k : ℕ => ∫ w, F k w ∂P) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg (hFn k)) hFmean hGeo
  have hNorms (k : ℕ) : (∫ w, ‖F k w‖ ∂P) = ∫ w, F k w ∂P := by
    simp only [fun w => Real.norm_of_nonneg (hFn k w)]
  have hIntSum := integral_tsum_of_summable_integral_norm hFi (by simpa only [hNorms] using hSum)
  have hExpMean : (∫ w, Real.exp (S w / (2 * U)) ∂P) ≤ 2 := by
    simp only [hseries] at hIntSum
    rw [← hIntSum, ← tsum_geometric_two]
    exact hSum.tsum_le_tsum hFmean hGeo
  let E := {w | 2 * U * a < S w}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hS
  have hExpMeas : Measurable (fun w => Real.exp (S w / (2 * U))) :=
    Real.continuous_exp.measurable.comp (hS.div_const _)
  have hExpInt : Integrable (fun w => Real.exp (S w / (2 * U))) P := by
    apply (integrable_const (Real.exp (T / (2 * U)))).mono' hExpMeas.aestronglyMeasurable
    exact ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hBound w).2 (by positivity))
  have hI : Integrable (E.indicator fun _ => Real.exp a) P := (integrable_const _).indicator hE
  have hIndicator (w : Ω) : E.indicator (fun _ => Real.exp a) w ≤ Real.exp (S w / (2 * U)) := by
    by_cases hw : w ∈ E
    · rw [indicator_of_mem hw]
      apply Real.exp_le_exp.mpr
      apply (le_div_iff₀ (show 0 < 2 * U by positivity)).mpr
      change 2 * U * a < S w at hw
      simpa only [mul_comm a] using hw.le
    · rw [indicator_of_notMem hw]
      exact (Real.exp_pos _).le
  have hReal : P.real E * Real.exp a ≤ 2 := by
    have hJ := (integral_mono hI hExpInt hIndicator).trans hExpMean
    rwa [integral_indicator_const _ hE, smul_eq_mul] at hJ
  have hP : P.real E ≤ 2 * Real.exp (-a) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hReal
  have hFin : P E ≠ ∞ := measure_ne_top _ _
  change P E ≤ _
  rw [← ENNReal.ofReal_toReal hFin]
  exact ENNReal.ofReal_le_ofReal hP

#print axioms exponential_tail_of_kac_moments

end BrownianWinding
