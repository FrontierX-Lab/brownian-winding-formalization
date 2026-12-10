import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space

namespace BrownianWinding

open Set MeasureTheory
open scoped ENNReal

/-- The integrable-tail splitting step of Section 7. Apply it to
`f = |X|^p` to combine a coarse moment estimate with a small bad-event
probability. -/
theorem integral_le_threshold_add_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    (hf₀ : ∀ x, 0 ≤ f x) (h₂ : MemLp f 2 μ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, f x ∂μ) ≤ a +
      (∫ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ.real {x | a < f x}) ^ (1 / 2 : ℝ) := by
  let bad := {x | a < f x}
  have hb : MeasurableSet bad := measurableSet_lt measurable_const hf
  have hi : Integrable f μ := h₂.integrable (by norm_num)
  have hgood : (∫ x in badᶜ, f x ∂μ) ≤ a := calc
    _ ≤ ∫ _ in badᶜ, a ∂μ := by
      apply integral_mono_ae hi.integrableOn (integrable_const _)
      filter_upwards [ae_restrict_mem hb.compl] with x hx
      exact le_of_not_gt hx
    _ = μ.real badᶜ * a := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ a := by simpa using mul_le_mul_of_nonneg_right measureReal_le_one ha
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict bad)
    (f := f) (g := fun _ => (1 : ℝ))
    (Real.holderConjugate_iff.mpr (by norm_num) : (2 : ℝ).HolderConjugate 2)
    (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall fun _ => zero_le_one)
    (by simpa using h₂.mono_measure Measure.restrict_le_self) (memLp_const _)
  have hbad : (∫ x in bad, f x ∂μ) ≤
      (∫ x in bad, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ.real bad) ^ (1 / 2 : ℝ) := by
    simpa [Real.rpow_natCast, setIntegral_const, smul_eq_mul] using hHolder
  have hsq_le : (∫ x in bad, f x ^ 2 ∂μ) ≤ (∫ x, f x ^ 2 ∂μ) :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) h₂.integrable_sq
  have hroot := Real.rpow_le_rpow (integral_nonneg fun _ => sq_nonneg _) hsq_le
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← integral_add_compl hb hi]
  calc
    _ ≤ (∫ x in bad, f x ∂μ) + a := add_le_add le_rfl hgood
    _ ≤ (∫ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (μ.real bad) ^ (1 / 2 : ℝ) + a :=
      add_le_add (hbad.trans (mul_le_mul_of_nonneg_right hroot (by positivity))) le_rfl
    _ = _ := add_comm _ _


/-- The polynomial error left by the moment split is bounded by the `p`-th
power of the single-sector error rate uniformly for levels at least three. -/
theorem momentTailExponent_le_windingRate {n p β : ℝ}
    (hn : 3 ≤ n) (hp : 0 < p) (hβ : 6 * p < β) :
    n ^ (2 * p - β / 2) ≤ ((Real.log n)^13 / n)^p := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 1 ≤ n := by linarith
  have hexp : Real.exp 1 ≤ n := by
    calc
      Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
      _ ≤ 3 := by norm_num
      _ ≤ n := hn
  have hlog : 1 ≤ Real.log n := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hlogpow : 1 ≤ (Real.log n) ^ 13 := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog 13
  calc
    n ^ (2 * p - β / 2) ≤ n ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
    _ = (1 / n) ^ p := by
      rw [Real.rpow_neg hn₀.le, Real.div_rpow zero_le_one hn₀.le, Real.one_rpow, one_div]
    _ ≤ ((Real.log n)^13 / n)^p :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hlogpow hn₀.le) hp.le

/-- The Cauchy–Schwarz and exponent step in Section 7 for a real random
variable with a coarse `2p` moment and a polynomial bad-event bound. -/
theorem integral_abs_rpow_le_windingRate_of_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    {n p β K M J : ℝ} (hn : 3 ≤ n) (hp : 0 < p) (hβ : 6 * p < β)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hJ : 0 ≤ J)
    (h₂ : MemLp (fun x => |X x|^p) 2 μ)
    (hCoarse : (∫ x, |X x|^(2 * p) ∂μ) ^ (1 / 2 : ℝ) ≤ M * n^(2 * p))
    (hTail : μ.real {x | K * ((Real.log n)^13 / n) < |X x|} ≤ J * n^(-β)) :
    (∫ x, |X x|^p ∂μ) ≤ (K^p + M * J^(1 / 2 : ℝ)) * ((Real.log n)^13 / n)^p := by
  let b := (Real.log n)^13 / n
  let f (x : Ω) := |X x|^p
  let a := (K * b)^p
  let bad := {x | K * b < |X x|}
  have hn₀ : 0 < n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hf₀ (x : Ω) : 0 ≤ f x := Real.rpow_nonneg (abs_nonneg _) _
  have hf : Measurable f :=
    (((Real.continuous_rpow_const hp.le).comp continuous_abs).measurable).comp hX
  have hBad : {x | a < f x} = bad := by
    ext x
    exact Real.rpow_lt_rpow_iff (mul_nonneg hK hb) (abs_nonneg _) hp
  have hSquare (x : Ω) : f x ^ 2 = |X x|^(2 * p) := by
    dsimp [f]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num [mul_comm]
  have hC : (∫ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ M * n^(2 * p) := by
    simp_rw [hSquare]
    exact hCoarse
  have hEN : 0 ≤ μ.real bad := measureReal_nonneg
  have hProb : (μ.real bad) ^ (1 / 2 : ℝ) ≤ J ^ (1 / 2 : ℝ) * n ^ (-β / 2) := by
    calc
      _ ≤ (J * n ^ (-β)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hEN hTail (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow hJ (by positivity), ← Real.rpow_mul hn₀.le]
        congr 1 <;> ring
  have hSplit := integral_le_threshold_add_tail μ hf hf₀ h₂ ha
  rw [hBad] at hSplit
  calc
    (∫ x, f x ∂μ) ≤ a + (M * n ^ (2 * p)) * (J ^ (1 / 2 : ℝ) * n ^ (-β / 2)) :=
      hSplit.trans (add_le_add le_rfl (mul_le_mul hC hProb (by positivity) (by positivity)))
    _ = a + (M * J ^ (1 / 2 : ℝ)) * n ^ (2 * p - β / 2) := by
      rw [show 2 * p - β / 2 = 2 * p + (-β / 2) by ring, Real.rpow_add hn₀]
      ring
    _ ≤ a + (M * J ^ (1 / 2 : ℝ)) * b^p :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (momentTailExponent_le_windingRate hn hp hβ) (by positivity))
    _ = (K^p + M * J^(1 / 2 : ℝ)) * b^p := by
      dsimp [a]
      rw [Real.mul_rpow hK hb, add_mul]

end BrownianWinding

#print axioms BrownianWinding.integral_le_threshold_add_tail

#print axioms BrownianWinding.momentTailExponent_le_windingRate
#print axioms BrownianWinding.integral_abs_rpow_le_windingRate_of_tail
