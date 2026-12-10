import BrownianWinding.GaussianWalkLaw
import BrownianWinding.GaussianPotentialOneTime
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

private theorem gaussianWalk_test_integrable {T : ℕ} (x : ℂ) (j : ℕ) {f : ℂ → ℝ}
    (hf : Measurable f) (h₁ : ∀ z, 0 ≤ f z) (h₂ : ∀ z, f z ≤ 1) :
    Integrable (fun v => f (gaussianWalkPosition (T := T) x v j)) (gaussianWalkLaw T) := by
  have := gaussianWalkLaw_isProbabilityMeasure T
  apply (integrable_const (1 : ℝ)).mono' (hf.comp (measurable_gaussianWalkPosition x j)).aestronglyMeasurable
  exact ae_of_all _ fun v => (Real.norm_of_nonneg (h₁ _)).le.trans (h₂ _)

private theorem gaussianWalk_test_mean_le_one {T : ℕ} (x : ℂ) (j : ℕ) {f : ℂ → ℝ}
    (hf : Measurable f) (h₁ : ∀ z, 0 ≤ f z) (h₂ : ∀ z, f z ≤ 1) :
    (∫ v, f (gaussianWalkPosition (T := T) x v j) ∂gaussianWalkLaw T) ≤ 1 := by
  have := gaussianWalkLaw_isProbabilityMeasure T
  calc
    _ ≤ ∫ _v : Fin T → ℂ, (1 : ℝ) ∂gaussianWalkLaw T :=
      integral_mono (gaussianWalk_test_integrable x j hf h₁ h₂) (integrable_const _)
        (fun v => h₂ _)
    _ = 1 := by simp

private theorem walkPotential_le_harmonic {T : ℕ} (x : ℂ) {f : ℂ → ℝ}
    (hf : Measurable f) (h₁ : ∀ z, 0 ≤ f z) (h₂ : ∀ z, f z ≤ 1) (A : ℝ)
    (h : ∀ j : Fin T,
      (∫ v, f (gaussianWalkPosition (T := T) x v j.val) ∂gaussianWalkLaw T) ≤
        A * ((j.val : ℝ) + 1)⁻¹) :
    walkPotential T f x ≤ A * (harmonic T : ℝ) := by
  unfold walkPotential
  rw [integral_finsetSum _ (fun j _ => gaussianWalk_test_integrable x j.val hf h₁ h₂)]
  calc
    _ ≤ ∑ j : Fin T, A * ((j.val : ℝ) + 1)⁻¹ := Finset.sum_le_sum (fun j _ => h j)
    _ = A * (harmonic T : ℝ) := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℝ) + 1)⁻¹)]
      simp only [harmonic, Rat.cast_sum, Rat.cast_inv]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Rat.cast_natCast, Nat.cast_add, Nat.cast_one]

private theorem harmonic_le_log_add_two (T : ℕ) :
    (harmonic T : ℝ) ≤ (1 + (Real.log 2)⁻¹) * Real.log ((T : ℝ) + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log ((T : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have hL₀ : 0 ≤ Real.log ((T : ℝ) + 2) := hlog2.le.trans hlog
  by_cases hT : T = 0
  · subst T
    simp only [harmonic_zero, Rat.cast_zero]
    positivity
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hT
  have hlogT : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) + 2) := Real.log_le_log hT₀ (by linarith)
  have h1 : 1 ≤ (Real.log 2)⁻¹ * Real.log ((T : ℝ) + 2) := by
    calc
      1 = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlog2.le)
  exact (harmonic_le_one_add_log T).trans (by linarith only [hlogT, h1])

private theorem walkPotential_disk_le (T : ℕ) (x y : ℂ) (b : ℝ) (hb : 1 ≤ b) :
    walkPotential T ((Metric.closedBall y b).indicator (fun _ => 1)) x ≤ b ^ 2 * (harmonic T : ℝ) := by
  let f : ℂ → ℝ := (Metric.closedBall y b).indicator (fun _ => 1)
  have hmeas : MeasurableSet (Metric.closedBall y b) := Metric.isClosed_closedBall.measurableSet
  have hf : Measurable f := measurable_const.indicator hmeas
  have hf₀ (z : ℂ) : 0 ≤ f z := indicator_nonneg (fun _ _ => zero_le_one) _
  have hf₁ (z : ℂ) : f z ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
  apply walkPotential_le_harmonic x hf hf₀ hf₁
  intro j
  by_cases hj : j.val = 0
  · have hB : 1 ≤ b ^ 2 := by nlinarith
    have hj0 : (j.val : ℝ) = 0 := by exact_mod_cast hj
    simpa only [hj0, zero_add, inv_one, mul_one] using
      (gaussianWalk_test_mean_le_one x j.val hf hf₀ hf₁).trans hB
  have hJ : 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hJpos : 0 < (j.val : ℝ) := by linarith
  let P := (gaussianWalkLaw T).map (fun v => gaussianWalkPosition x v j.val)
  have hP : P = volume.withDensity (fun z => ENNReal.ofReal (planarGaussianDensity j.val x z)) := by
    simpa only [NNReal.coe_natCast] using gaussianWalk_position_density j (Nat.pos_of_ne_zero hj) x
  change (∫ v, f (gaussianWalkPosition x v j.val) ∂gaussianWalkLaw T) ≤ _
  rw [← integral_map (measurable_gaussianWalkPosition x j.val).aemeasurable hf.aestronglyMeasurable]
  change (∫ z, f z ∂P) ≤ _
  rw [show (∫ z, f z ∂P) = P.real (Metric.closedBall y b) from integral_indicator_one hmeas]
  refine (planarGaussian_closedBall_real_le hJpos x y hP (by linarith)).trans ?_
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

private theorem walkPotential_inverseSquare_le (T : ℕ) (x y : ℂ) :
    walkPotential T (fun z => inverseSquareTest (z - y)) x ≤
      (1 + Real.log (2 * ((T : ℝ) + 2))) * (harmonic T : ℝ) := by
  let f (z : ℂ) := inverseSquareTest (z - y)
  let A := 1 + Real.log (2 * ((T : ℝ) + 2))
  have hf : Measurable f := measurable_inverseSquareTest.comp (measurable_id.sub measurable_const)
  have hf₀ (z : ℂ) : 0 ≤ f z := inverseSquareTest_nonneg _
  have hf₁ (z : ℂ) : f z ≤ 1 := inverseSquareTest_le_one _
  have hA : 1 ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) T]))
  apply walkPotential_le_harmonic x hf hf₀ hf₁
  intro j
  by_cases hj : j.val = 0
  · have hj0 : (j.val : ℝ) = 0 := by exact_mod_cast hj
    simpa only [hj0, zero_add, inv_one, mul_one] using
      (gaussianWalk_test_mean_le_one x j.val hf hf₀ hf₁).trans hA
  have hJ : 1 ≤ (j.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have hJpos : 0 < (j.val : ℝ) := by linarith
  have hJT : (j.val : ℝ) ≤ (T : ℝ) := by exact_mod_cast j.isLt.le
  let P := (gaussianWalkLaw T).map (fun v => gaussianWalkPosition x v j.val)
  have hP : P = volume.withDensity (fun z => ENNReal.ofReal (planarGaussianDensity j.val x z)) := by
    simpa only [NNReal.coe_natCast] using gaussianWalk_position_density j (Nat.pos_of_ne_zero hj) x
  have := gaussianWalkLaw_isProbabilityMeasure T
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_gaussianWalkPosition x j.val).aemeasurable).2
      inferInstance
  change (∫ v, f (gaussianWalkPosition x v j.val) ∂gaussianWalkLaw T) ≤ _
  rw [← integral_map (measurable_gaussianWalkPosition x j.val).aemeasurable hf.aestronglyMeasurable]
  change (∫ z, f z ∂P) ≤ _
  refine (planarGaussian_inverseSquare_integral_le hJ x y hP).trans ?_
  have hnum : 1 + Real.log (2 * (j.val : ℝ)) ≤ A := by
    dsimp [A]
    have hh : Real.log (2 * (j.val : ℝ)) ≤ Real.log (2 * ((T : ℝ) + 2)) :=
      Real.log_le_log (by positivity) (by linarith only [hJT])
    linarith only [hh]
  rw [← div_eq_mul_inv]
  calc
    _ ≤ A / (2 * (j.val : ℝ)) := div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith : 0 ≤ A) (by positivity) (by linarith)

/-- The two potentials in §5 grow at most as one and two logarithms, respectively. -/
theorem gaussianWalk_potential_bounds_verified :
    ∃ C > 0, ∀ (T : ℕ) (x y : ℂ) (b : ℝ), 1 ≤ b →
      walkPotential T ((Metric.closedBall y b).indicator (fun _ => 1)) x ≤
          C * b ^ 2 * Real.log ((T : ℝ) + 2) ∧
      walkPotential T (fun z => inverseSquareTest (z - y)) x ≤
          C * (Real.log ((T : ℝ) + 2)) ^ 2 := by
  let q := (Real.log 2)⁻¹
  have hq : 0 < q := inv_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨(2 + q) * (1 + q), by positivity, ?_⟩
  intro T x y b hb
  let L := Real.log ((T : ℝ) + 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ L :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) T])
  have hL : 0 ≤ L := hlog2.le.trans hlog
  have hqL : 1 ≤ q * L := by
    calc
      1 = q * Real.log 2 := (inv_mul_cancel₀ hlog2.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hq.le
  have hH : (harmonic T : ℝ) ≤ (1 + q) * L := harmonic_le_log_add_two T
  have hAl : 1 + Real.log (2 * ((T : ℝ) + 2)) ≤ (2 + q) * L := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    change 1 + (Real.log 2 + L) ≤ (2 + q) * L
    linarith only [hlog, hqL]
  have hHnn : 0 ≤ (harmonic T : ℝ) := by
    rw [harmonic, Rat.cast_sum]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  constructor
  · calc
      _ ≤ b ^ 2 * (harmonic T : ℝ) := walkPotential_disk_le T x y b hb
      _ ≤ b ^ 2 * ((1 + q) * L) := mul_le_mul_of_nonneg_left hH (sq_nonneg _)
      _ ≤ _ := by
        change b ^ 2 * ((1 + q) * L) ≤ (2 + q) * (1 + q) * b ^ 2 * L
        nlinarith only [mul_nonneg (show 0 ≤ 1 + q by linarith)
          (mul_nonneg (sq_nonneg b) (mul_nonneg (show 0 ≤ 1 + q by linarith) hL))]
  · calc
      _ ≤ (1 + Real.log (2 * ((T : ℝ) + 2))) * (harmonic T : ℝ) :=
        walkPotential_inverseSquare_le T x y
      _ ≤ ((2 + q) * L) * ((1 + q) * L) :=
        mul_le_mul hAl hH hHnn (mul_nonneg (by positivity) hL)
      _ = _ := by change _ = (2 + q) * (1 + q) * L ^ 2; ring

#print axioms gaussianWalk_potential_bounds_verified

end BrownianWinding
