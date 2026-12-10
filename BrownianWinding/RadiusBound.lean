import BrownianWinding.GeometryCore
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

private theorem pathRadius_eq_norm (w : PlanarPath) : pathRadius w = ‖w‖ :=
  (ContinuousMap.norm_eq_iSup_norm w).symm

/-- Outside the sup-radius disk, the normalized path stays in the right
half-plane and its lifted argument spans strictly less than half a turn. -/
theorem abs_angularIncrement_lt_pi_of_norm_lt (w : PlanarPath) {y : ℂ}
    (hy : ‖w‖ < ‖y‖) : |angularIncrement w y| < Real.pi := by
  have hYn : 0 < ‖y‖ := (norm_nonneg w).trans_lt hy
  have hy0 := norm_pos_iff.mp hYn
  have ht : y ∉ pathTrace w := by
    rintro ⟨t, ht⟩
    exact (not_lt_of_ge (ht ▸ w.norm_coe_le_norm t)) hy
  have hne (t : unitInterval) : w t - y ≠ 0 :=
    sub_ne_zero.mpr fun he => ht ⟨t, he⟩
  let q (t : unitInterval) := (w t - y) / (-y)
  have hQ (t : unitInterval) : q t = 1 - w t / y := by
    dsimp [q]
    field_simp
    <;> ring
  have hRe (t : unitInterval) : 0 < (q t).re := by
    have hD : ‖w t / y‖ < 1 := by
      rw [norm_div]
      exact (div_lt_one hYn).2 ((w.norm_coe_le_norm t).trans_lt hy)
    have hq := (Complex.re_le_norm (w t / y)).trans_lt hD
    rw [hQ, Complex.sub_re, Complex.one_re]
    linarith
  have hq₀ (t : unitInterval) : q t ≠ 0 :=
    div_ne_zero (hne t) (neg_ne_zero.mpr hy0)
  have hqc : Continuous q := by
    dsimp [q]
    fun_prop
  have hLog : Continuous (fun t => Complex.log (q t)) :=
    hqc.clog (fun t => Complex.mem_slitPlane_iff.mpr (Or.inl (hRe t)))
  let L : PlanarPath :=
    ⟨fun t => Complex.log (q t) - Complex.log (q 0) + Complex.log (w 0 - y),
      (hLog.sub continuous_const).add continuous_const⟩
  have hL : L = logLift w y ht := by
    unfold logLift
    apply (Complex.isCoveringMap_exp.eq_liftPath_iff' _).2
    constructor
    · funext t
      apply Subtype.ext
      change Complex.exp (Complex.log (q t) - Complex.log (q 0) + Complex.log (w 0 - y)) =
        w t - y
      rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (hq₀ t), Complex.exp_log (hq₀ 0),
        Complex.exp_log (hne 0)]
      dsimp only [q]
      field_simp [hy0, hne 0]
    · change Complex.log (q 0) - Complex.log (q 0) + Complex.log (w 0 - y) = _
      simp
  have hAngle : angularIncrement w y = Complex.arg (q 1) - Complex.arg (q 0) := by
    rw [angularIncrement, dif_pos ht, ← hL]
    change ((Complex.log (q 1) - Complex.log (q 0) + Complex.log (w 0 - y)) -
      (Complex.log (q 0) - Complex.log (q 0) + Complex.log (w 0 - y))).im = _
    simp only [Complex.add_im, Complex.sub_im, Complex.log_im]
    ring
  have hqArg (t : unitInterval) : |Complex.arg (q t)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (hRe t))
  rw [hAngle]
  exact (abs_sub _ _).trans_lt (by linarith [hqArg 1, hqArg 0])

theorem chordClosedIndex_eq_zero_of_norm_lt (w : PlanarPath) {y : ℂ}
    (hy : ‖w‖ < ‖y‖) : chordClosedIndex w y = 0 := by
  have ht : y ∉ pathTrace w := by
    rintro ⟨t, ht⟩
    exact (not_lt_of_ge (ht ▸ w.norm_coe_le_norm t)) hy
  let φ := Complex.arg ((w 1 - y) / (w 0 - y))
  let j := chordClosedIndex w y
  have hs : angularIncrement w y - φ = (j : ℝ) * (2 * Real.pi) := by
    rw [angularIncrement_eq_arg_add_index w y ht]
    dsimp [φ, j]
    ring
  have hφ : |φ| ≤ Real.pi :=
    abs_le.2 ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have hbig : |(j : ℝ)| < 1 := by
    have hdiff := (abs_sub (angularIncrement w y) φ).trans_lt
      (by linarith [abs_angularIncrement_lt_pi_of_norm_lt w hy, hφ] :
        |angularIncrement w y| + |φ| < 2 * Real.pi)
    rw [hs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hdiff
    by_contra! hge
    have hle := mul_le_mul_of_nonneg_right hge (by positivity : 0 ≤ 2 * Real.pi)
    rw [one_mul] at hle
    exact (not_lt_of_ge hle) hdiff
  have hj : |j| < 1 := by exact_mod_cast hbig
  obtain ⟨hLower, hUpper⟩ := abs_lt.mp hj
  change j = 0
  omega

theorem highSector_subset_radiusBall (w : PlanarPath) (c : Convention) (n : ℤ)
    (hn : 2 ≤ n.natAbs) : sector c w n ⊆ Metric.closedBall (0 : ℂ) ‖w‖ := by
  intro y hy
  by_contra hnball
  have hOut : ‖w‖ < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnball
  have hsgn : n ≤ -2 ∨ 2 ≤ n := by omega
  have hθ := abs_lt.mp (abs_angularIncrement_lt_pi_of_norm_lt w hOut)
  have hπ := Real.pi_pos
  rcases c with _ | _ | _
  · change _ ∧ 2 * Real.pi * (n : ℝ) ≤ angularIncrement w y ∧
      angularIncrement w y < 2 * Real.pi * ((n : ℝ) + 1) at hy
    rcases hsgn with hs | hs
    · have hsR : (n : ℝ) ≤ -2 := by exact_mod_cast hs
      linarith [mul_le_mul_of_nonneg_left hsR (show 0 ≤ 2 * Real.pi by positivity), hθ.1, hy.2.2]
    · have hsR : (2 : ℝ) ≤ n := by exact_mod_cast hs
      linarith [mul_le_mul_of_nonneg_left hsR (show 0 ≤ 2 * Real.pi by positivity), hθ.2, hy.2.1]
  · change _ ∧ _ ∧ chordClosedIndex w y = n at hy
    have hz := chordClosedIndex_eq_zero_of_norm_lt w hOut
    omega
  · let φ := Complex.arg (w 0 - y)
    let θ₀ := if φ < 0 then φ + 2 * Real.pi else φ
    have hlo := Complex.neg_pi_lt_arg (w 0 - y)
    have hup := Complex.arg_le_pi (w 0 - y)
    have hθ₀ : 0 ≤ θ₀ ∧ θ₀ < 2 * Real.pi := by
      dsimp [θ₀, φ]
      split_ifs <;> constructor <;> linarith
    change _ ∧ 2 * Real.pi * (n : ℝ) ≤ angularIncrement w y + θ₀ ∧
      angularIncrement w y + θ₀ < 2 * Real.pi * ((n : ℝ) + 1) at hy
    rcases hsgn with hs | hs
    · have hsR : (n : ℝ) ≤ -2 := by exact_mod_cast hs
      linarith [mul_le_mul_of_nonneg_left hsR (show 0 ≤ 2 * Real.pi by positivity), hθ.1, hy.2.2, hθ₀.1]
    · have hsR : (2 : ℝ) ≤ n := by exact_mod_cast hs
      linarith [mul_le_mul_of_nonneg_left hsR (show 0 ≤ 2 * Real.pi by positivity), hθ.2, hy.2.1, hθ₀.2]

/-- Deterministic area bound (7.3). -/
theorem sectorArea_le_radius (w : PlanarPath) (c : Convention) (n : ℤ)
    (hn : 2 ≤ n.natAbs) :
    0 ≤ sectorArea c w n ∧ sectorArea c w n ≤ Real.pi * pathRadius w ^ 2 := by
  constructor
  · exact ENNReal.toReal_nonneg
  · rw [pathRadius_eq_norm]
    have hBall := Complex.volume_closedBall (0 : ℂ) ‖w‖
    unfold sectorArea
    calc
      _ ≤ (volume (Metric.closedBall (0 : ℂ) ‖w‖)).toReal :=
        ENNReal.toReal_mono (hBall ▸ by finiteness) (measure_mono (highSector_subset_radiusBall w c n hn))
      _ = _ := by
        rw [hBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (norm_nonneg w)]
        simp [mul_comm]

end BrownianWinding
