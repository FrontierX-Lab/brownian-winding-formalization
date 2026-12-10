import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open MeasureTheory Set

namespace BrownianWinding

/-- Planar heat kernel for the generator `Δ / 2`, with respect to Lebesgue area. -/
def heatKernel (t : ℝ) (a b : ℂ) : ℝ :=
  (2 * Real.pi * t)⁻¹ * Real.exp (-‖a - b‖ ^ 2 / (2 * t))

/-- Radial argument of the modified Bessel function in the bridge winding formula. -/
def bridgeU (h : ℝ) (x z y : ℂ) : ℝ := ‖x - y‖ * ‖z - y‖ / h

/-- Principal angle of the chord, with initial endpoint `x` and terminal endpoint `z`. -/
def bridgePhi (x z y : ℂ) : ℝ := Complex.arg ((z - y) / (x - y))

/-- The positive part of the natural logarithm. -/
def logPlus (r : ℝ) : ℝ := max 0 (Real.log r)

/-- The integral representation of the modified Bessel function `K₀`, DLMF 10.32.9. -/
def besselKZero (u : ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), Real.exp (-u * Real.cosh s)

/-- Winding coefficient (2.1), defined by the Bessel integral. Values on the
joining segment are immaterial for spatial integrals, since it has area zero. -/
def bridgeCoefficient (h : ℝ) (x z y : ℂ) : ℝ :=
  Real.exp (-bridgeU h x z y * Real.cos (bridgePhi x z y)) *
    besselKZero (bridgeU h x z y) / (2 * Real.pi ^ 2)

/-- The rational kernel in the bridge winding formula (2.2). -/
def windingKernel (θ s : ℝ) : ℝ :=
  (θ ^ 2 - Real.pi ^ 2 - s ^ 2) /
    ((s ^ 2 + (θ + Real.pi) ^ 2) * (s ^ 2 + (θ - Real.pi) ^ 2))

theorem heatKernel_pos {h : ℝ} (hh : 0 < h) (x z : ℂ) :
    0 < heatKernel h x z := by
  unfold heatKernel
  positivity

theorem bridgeU_pos {h : ℝ} {x z y : ℂ} (hh : 0 < h) (hy : y ∉ segment ℝ x z) :
    0 < bridgeU h x z y := by
  have hx : x ≠ y := by
    rintro rfl
    exact hy (left_mem_segment ℝ x z)
  have hz : z ≠ y := by
    rintro rfl
    exact hy (right_mem_segment ℝ x z)
  exact div_pos (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
    (norm_pos_iff.mpr (sub_ne_zero.mpr hz))) hh

theorem abs_bridgePhi_le_pi (x z y : ℂ) : |bridgePhi x z y| ≤ Real.pi :=
  Complex.abs_arg_le_pi _

/-- Avoidance of the chord excludes the endpoint `π` of the principal branch. -/
theorem bridgePhi_mem_Ioo {x z y : ℂ} (hy : y ∉ segment ℝ x z) :
    bridgePhi x z y ∈ Ioo (-Real.pi) Real.pi := by
  refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩
  let w := (z - y) / (x - y)
  change w.arg ≠ Real.pi
  intro harg
  obtain ⟨hneg, him⟩ := Complex.arg_eq_pi_iff.mp harg
  have hx : x ≠ y := by
    rintro rfl
    exact hy (left_mem_segment ℝ x z)
  have hw : w = (w.re : ℂ) := Complex.ext (by simp) (by simpa using him)
  have hz : z - y = w.re • (x - y) := by
    rw [Complex.real_smul, ← hw]
    exact (div_eq_iff (sub_ne_zero.mpr hx)).1 rfl
  have hb : 0 < -w.re + 1 := by linarith
  apply hy
  apply mem_segment_iff_div.2
  refine ⟨-w.re, 1, by linarith, zero_le_one, hb, ?_⟩
  have hR := congrArg Complex.re hz
  have hI := congrArg Complex.im hz
  simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul] at hR hI
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  · field_simp
    nlinarith
  · field_simp
    nlinarith

theorem besselKZero_nonneg (u : ℝ) : 0 ≤ besselKZero u :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem bridgeCoefficient_nonneg (h : ℝ) (x z y : ℂ) :
    0 ≤ bridgeCoefficient h x z y := by
  unfold bridgeCoefficient
  have hc := besselKZero_nonneg (bridgeU h x z y)
  positivity

private theorem chordSquareBounds {θ : ℝ} (hθ : 3 * Real.pi ≤ |θ|) :
    θ ^ 2 / 4 ≤ (θ + Real.pi) ^ 2 ∧ θ ^ 2 / 4 ≤ (θ - Real.pi) ^ 2 := by
  have hp := Real.pi_pos
  have hmk (a : ℝ) (ha : |θ| ≤ |a| + Real.pi) : θ ^ 2 / 4 ≤ a ^ 2 := by
    have : |θ| / 2 ≤ |a| := by linarith
    have hs : (|θ| / 2) ^ 2 ≤ |a| ^ 2 := by gcongr
    rw [div_pow, sq_abs, sq_abs] at hs
    norm_num at hs
    exact hs
  constructor
  · apply hmk
    have h := abs_sub (θ + Real.pi) Real.pi
    rwa [add_sub_cancel_right, abs_of_pos hp] at h
  · apply hmk
    have h : |θ| ≤ |θ - Real.pi| + |Real.pi| := by
      apply abs_le.2
      exact ⟨by linarith [neg_abs_le (θ - Real.pi), neg_abs_le Real.pi],
        by linarith [le_abs_self (θ - Real.pi), le_abs_self Real.pi]⟩
    rwa [abs_of_pos hp] at h

set_option maxHeartbeats 600000 in
/-- Both rational-kernel bounds in (2.8), with explicit universal constants. -/
theorem windingKernel_bounds {θ : ℝ} (hθ : 3 * Real.pi ≤ |θ|) (s : ℝ) :
    |windingKernel θ s| ≤ 32 / θ ^ 2 ∧
      |windingKernel θ s - 1 / θ ^ 2| ≤ 512 * (1 + s ^ 2) / θ ^ 4 := by
  let q := s ^ 2 + θ ^ 2
  let d := (s ^ 2 + (θ + Real.pi) ^ 2) * (s ^ 2 + (θ - Real.pi) ^ 2)
  let n := θ ^ 2 - Real.pi ^ 2 - s ^ 2
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_four
  have hθ0 : θ ≠ 0 := by
    intro he
    rw [he, abs_zero] at hθ
    linarith
  have hθsq : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ0
  have hq : 0 < q := by dsimp [q]; positivity
  have habs_sq : Real.pi ^ 2 ≤ θ ^ 2 := by
    calc
      Real.pi ^ 2 ≤ |θ| ^ 2 := by gcongr <;> linarith
      _ = θ ^ 2 := sq_abs θ
  obtain ⟨hplus, hminus⟩ := chordSquareBounds hθ
  have ha : q / 4 ≤ s ^ 2 + (θ + Real.pi) ^ 2 := by dsimp [q]; nlinarith [sq_nonneg s]
  have hb : q / 4 ≤ s ^ 2 + (θ - Real.pi) ^ 2 := by dsimp [q]; nlinarith [sq_nonneg s]
  have hd : q ^ 2 / 16 ≤ d := by
    calc
      q ^ 2 / 16 = q / 4 * (q / 4) := by ring
      _ ≤ d := mul_le_mul ha hb (by positivity) (by positivity)
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hn : |n| ≤ 2 * q := by
    rw [abs_le]
    dsimp [q, n]
    constructor <;> nlinarith [sq_nonneg s, sq_nonneg Real.pi]
  change |n / d| ≤ _ ∧ |n / d - _| ≤ _
  constructor
  · rw [abs_div, abs_of_pos hd0]
    apply (div_le_div_iff₀ hd0 hθsq).2
    calc
      |n| * θ ^ 2 ≤ (2 * q) * θ ^ 2 := mul_le_mul_of_nonneg_right hn (by positivity)
      _ ≤ (2 * q) * q := mul_le_mul_of_nonneg_left (by dsimp [q]; nlinarith [sq_nonneg s]) (by positivity)
      _ = 32 * (q ^ 2 / 16) := by ring
      _ ≤ 32 * d := by linarith
  · have hfrac : n / d - 1 / θ ^ 2 = (n * θ ^ 2 - d) / (d * θ ^ 2) := by
      field_simp
    rw [hfrac, abs_div, abs_of_pos (mul_pos hd0 hθsq)]
    apply (div_le_div_iff₀ (mul_pos hd0 hθsq) (by positivity)).2
    have hnum : n * θ ^ 2 - d =
        Real.pi ^ 2 * θ ^ 2 - 3 * s ^ 2 * θ ^ 2 - s ^ 4 -
          2 * Real.pi ^ 2 * s ^ 2 - Real.pi ^ 4 := by dsimp [n, d]; ring
    have hp_sq : Real.pi ^ 2 ≤ 16 := by nlinarith only [hp, hp4]
    have hp_four : Real.pi ^ 4 ≤ 16 * θ ^ 2 := by
      calc
        Real.pi ^ 4 = Real.pi ^ 2 * Real.pi ^ 2 := by ring
        _ ≤ 16 * θ ^ 2 := mul_le_mul hp_sq habs_sq (by positivity) (by norm_num)
    have hmiddle : 2 * Real.pi ^ 2 * s ^ 2 ≤ 2 * θ ^ 2 * s ^ 2 := by
      convert mul_le_mul_of_nonneg_right habs_sq (show 0 ≤ 2 * s ^ 2 by positivity)
        using 1 <;> ring
    have hs4 : 0 ≤ s ^ 4 := by nlinarith only [sq_nonneg (s ^ 2)]
    have hs6 : 0 ≤ s ^ 6 := by nlinarith only [sq_nonneg (s ^ 3)]
    have hθ4 : 0 ≤ θ ^ 4 := by nlinarith only [sq_nonneg (θ ^ 2)]
    have hnum_abs : |n * θ ^ 2 - d| ≤ (32 + 5 * s ^ 2) * θ ^ 2 + s ^ 4 := by
      rw [hnum, abs_le]
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_right hp_sq hθsq.le,
        mul_nonneg (sq_nonneg s) hθsq.le, mul_nonneg (sq_nonneg Real.pi) (sq_nonneg s),
        mul_nonneg (sq_nonneg Real.pi) hθsq.le, sq_nonneg (Real.pi ^ 2), hp_four, hmiddle, hs4]
    have hq_sq : θ ^ 4 ≤ q ^ 2 := by
      dsimp [q]
      nlinarith only [hs4, mul_nonneg (sq_nonneg s) hθsq.le]
    have hsθ : s ^ 4 * θ ^ 2 ≤ s ^ 2 * q ^ 2 := by
      dsimp [q]
      nlinarith only [hs6, mul_nonneg (sq_nonneg s) hθ4,
        mul_nonneg hs4 hθsq.le]
    have hh : |n * θ ^ 2 - d| * θ ^ 2 ≤ (32 + 6 * s ^ 2) * q ^ 2 := by
      calc
        _ ≤ ((32 + 5 * s ^ 2) * θ ^ 2 + s ^ 4) * θ ^ 2 :=
          mul_le_mul_of_nonneg_right hnum_abs hθsq.le
        _ = (32 + 5 * s ^ 2) * θ ^ 4 + s ^ 4 * θ ^ 2 := by ring
        _ ≤ (32 + 5 * s ^ 2) * q ^ 2 + s ^ 2 * q ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hq_sq (by positivity)) hsθ
        _ = _ := by ring
    have hC : (32 + 6 * s ^ 2) * q ^ 2 ≤ 512 * (1 + s ^ 2) * d := by
      calc
        _ ≤ (32 * (1 + s ^ 2)) * q ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg s]) (sq_nonneg q)
        _ = 512 * (1 + s ^ 2) * (q ^ 2 / 16) := by ring
        _ ≤ _ := by gcongr
    calc
      _ = (|n * θ ^ 2 - d| * θ ^ 2) * θ ^ 2 := by ring
      _ ≤ (512 * (1 + s ^ 2) * d) * θ ^ 2 := mul_le_mul_of_nonneg_right (hh.trans hC) hθsq.le
      _ = _ := by ring

end BrownianWinding
