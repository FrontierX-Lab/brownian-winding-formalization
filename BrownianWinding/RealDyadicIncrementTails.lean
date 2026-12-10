import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem exp_neg_le_two_div_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 2 / x ^ 2 := by
  have h := Real.quadratic_le_exp_of_nonneg hx.le
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hx)]
  nlinarith only [h, hx]

/-- A fourth-order tail bound for real centered Gaussian increments. -/
theorem realGaussian_abs_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} {v : ℝ≥0}
    (hY : HasLaw Y (gaussianReal 0 v) P) {d a : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hv : (v : ℝ) ≤ d) :
    P {ω | a < |Y ω|} ≤ ENNReal.ofReal (16 * d ^ 2 / a ^ 4) := by
  let u : ℝ := a / d
  have hu : 0 ≤ u := div_nonneg ha.le hd.le
  have hfactor : (v : ℝ) * u ^ 2 / 2 ≤ d * u ^ 2 / 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg u)) (by norm_num)
  have hpoly : -u * a + d * u ^ 2 / 2 = -(a ^ 2 / (2 * d)) := by
    dsimp [u]
    field_simp
    <;> ring
  have hpos : 0 < a ^ 2 / (2 * d) := by positivity
  have hExp : Real.exp (-(a ^ 2 / (2 * d))) ≤ 8 * d ^ 2 / a ^ 4 := by
    refine (exp_neg_le_two_div_sq hpos).trans_eq ?_
    field_simp
    <;> ring
  have hUpperReal : P.real {ω | a ≤ Y ω} ≤ 8 * d ^ 2 / a ^ 4 := by
    calc
      _ ≤ Real.exp (-u * a) * mgf Y P u :=
        measure_ge_le_exp_mul_mgf a hu (hY.integrable_comp (integrable_exp_mul_gaussianReal u))
      _ = Real.exp (-u * a + (v : ℝ) * u ^ 2 / 2) := by
        rw [mgf_gaussianReal hY]
        simp [← Real.exp_add]
      _ ≤ Real.exp (-(a ^ 2 / (2 * d))) := by
        rw [← hpoly]
        exact Real.exp_le_exp.mpr (by linarith only [hfactor])
      _ ≤ _ := hExp
  have hLowerReal : P.real {ω | Y ω ≤ -a} ≤ 8 * d ^ 2 / a ^ 4 := by
    calc
      _ ≤ Real.exp (-(-u) * (-a)) * mgf Y P (-u) :=
        measure_le_le_exp_mul_mgf (-a) (neg_nonpos.mpr hu)
          (hY.integrable_comp (integrable_exp_mul_gaussianReal (-u)))
      _ = Real.exp (-u * a + (v : ℝ) * u ^ 2 / 2) := by
        rw [mgf_gaussianReal hY]
        simp [← Real.exp_add]
      _ ≤ Real.exp (-(a ^ 2 / (2 * d))) := by
        rw [← hpoly]
        exact Real.exp_le_exp.mpr (by linarith only [hfactor])
      _ ≤ _ := hExp
  have hUpper : P {ω | a ≤ Y ω} ≤ ENNReal.ofReal (8 * d ^ 2 / a ^ 4) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | a ≤ Y ω})]
    exact ENNReal.ofReal_le_ofReal hUpperReal
  have hLower : P {ω | Y ω ≤ -a} ≤ ENNReal.ofReal (8 * d ^ 2 / a ^ 4) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P {ω | Y ω ≤ -a})]
    exact ENNReal.ofReal_le_ofReal hLowerReal
  calc
    _ ≤ P ({ω | a ≤ Y ω} ∪ {ω | Y ω ≤ -a}) := by
      apply measure_mono
      intro ω hω
      change a < |Y ω| at hω
      change a ≤ Y ω ∨ Y ω ≤ -a
      by_cases h : a ≤ Y ω
      · exact Or.inl h
      · refine Or.inr (le_of_not_gt fun h' => ?_)
        exact (not_le_of_gt hω) (abs_le.mpr ⟨h'.le, (lt_of_not_ge h).le⟩)
    _ ≤ P {ω | a ≤ Y ω} + P {ω | Y ω ≤ -a} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (8 * d ^ 2 / a ^ 4) + ENNReal.ofReal (8 * d ^ 2 / a ^ 4) :=
      add_le_add hUpper hLower
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- A time on the dyadic grid, indexed before restricting to the unit interval. -/
noncomputable def realDyadicTime (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) / 2 ^ n

theorem realDyadicTime_adjacent_dist (n i : ℕ) :
    (nndist (realDyadicTime n i.succ : ℝ) (realDyadicTime n i : ℝ) : ℝ) = (1 : ℝ) / 2 ^ n := by
  rw [← dist_nndist, Real.dist_eq]
  simp only [realDyadicTime, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_add, NNReal.coe_one, Nat.cast_succ]
  have hD : (0 : ℝ) < 2 ^ n := by positivity
  rw [show ((i : ℝ) + 1) / 2 ^ n - (i : ℝ) / 2 ^ n = 1 / 2 ^ n by ring,
    abs_of_nonneg (by positivity)]

private def dyadicLargeIncrement {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ i : Fin (2 ^ n),
    (7 / 8 : ℝ) ^ n < |X (realDyadicTime n i.val.succ) ω - X (realDyadicTime n i) ω|}

/-- The adjacent jumps across each dyadic mesh are eventually bounded
uniformly by a summable geometric sequence. -/
theorem ae_dyadicAdjacentIncrements_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ i : Fin (2 ^ n),
      |X (realDyadicTime n i.val.succ) ω - X (realDyadicTime n i) ω| ≤ (7 / 8 : ℝ) ^ n := by
  let q : ℝ := 7 / 8
  let θ : ℝ := (1 / 2) / q ^ 4
  have hθ₀ : 0 ≤ θ := by norm_num [θ, q]
  have hθ₁ : θ < 1 := by norm_num [θ, q]
  have hBound (n : ℕ) :
      P (dyadicLargeIncrement X n) ≤ ENNReal.ofReal (16 * θ ^ n) := by
    let A (i : Fin (2 ^ n)) : Set Ω := {ω |
      q ^ n < |X (realDyadicTime n i.val.succ) ω - X (realDyadicTime n i) ω|}
    change P {ω | ∃ i, ω ∈ A i} ≤ _
    rw [show {ω | ∃ i, ω ∈ A i} = ⋃ i, A i by ext ω; simp]
    refine (measure_iUnion_fintype_le P A).trans ?_
    have hTail (i : Fin (2 ^ n)) :
        P (A i) ≤ ENNReal.ofReal (16 * ((1 : ℝ) / 2 ^ n) ^ 2 / (q ^ n) ^ 4) := by
      exact realGaussian_abs_tail_bound (hX.hasLaw_sub _ _) (by positivity) (by positivity)
        (realDyadicTime_adjacent_dist n i).le
    calc
      _ ≤ ∑ _i : Fin (2 ^ n), ENNReal.ofReal (16 * ((1 : ℝ) / 2 ^ n) ^ 2 / (q ^ n) ^ 4) :=
        Finset.sum_le_sum fun i _ => hTail i
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
        congr 1
        have hPow : θ ^ n = (1 / (2 : ℝ) ^ n) / (q ^ n) ^ 4 := by
          unfold θ
          rw [div_pow, div_pow, one_pow, ← pow_mul, Nat.mul_comm 4 n, pow_mul]
        rw [hPow]
        field_simp
        <;> ring
  have hSum : (∑' n, P (dyadicLargeIncrement X n)) ≠ ∞ :=
    ne_top_of_le_ne_top ((summable_geometric_of_lt_one hθ₀ hθ₁).mul_left 16).tsum_ofReal_ne_top
      (ENNReal.tsum_le_tsum hBound)
  filter_upwards [ae_eventually_notMem hSum] with ω hω
  filter_upwards [hω] with n hn i
  exact le_of_not_gt (fun hi => hn ⟨i, hi⟩)

#print axioms ae_dyadicAdjacentIncrements_le

end BrownianWinding
