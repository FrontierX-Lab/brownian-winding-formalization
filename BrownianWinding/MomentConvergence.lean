import BrownianWinding.SectorRateLimits
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Filter MeasureTheory
open scoped Topology ENNReal

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Recover a positive absolute moment from the finite (L^p) seminorm. -/
theorem integral_abs_rpow_eq_eLpNorm_real_rpow {f : Ω → ℝ} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∫ w, |f w| ^ p ∂μ) = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have h := hf.eLpNorm_eq_integral_rpow_norm hp₀ ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] at h
  have hI : 0 ≤ ∫ w, |f w| ^ p ∂μ := integral_nonneg fun w => Real.rpow_nonneg (abs_nonneg _) _
  rw [h, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_mul hI,
    inv_mul_cancel₀ hp.ne', Real.rpow_one]

variable [IsProbabilityMeasure μ]

private theorem memLp_of_centered_one {f : Ω → ℝ} {q : ℝ≥0∞}
    (h : MemLp (fun w => f w - 1) q μ) : MemLp f q μ := by
  have hEq : f = (fun w => f w - 1) + (fun _ => (1 : ℝ)) := by
    funext w
    exact (sub_add_cancel (f w) 1).symm
  rw [hEq]
  exact h.add (memLp_const (1 : ℝ))

private theorem abs_eLpNorm_toReal_sub_one_le {f : Ω → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hf : MemLp (fun w => f w - 1) (ENNReal.ofReal p) μ) :
    |(eLpNorm f (ENNReal.ofReal p) μ).toReal - 1| ≤
      (eLpNorm (fun w => f w - 1) (ENNReal.ofReal p) μ).toReal := by
  let x : Ω → ℝ := fun w => f w - 1
  let u : Ω → ℝ := fun _ => 1
  let q := ENNReal.ofReal p
  have hq₀ : q ≠ 0 := (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hp)).ne'
  have hq₁ : 1 ≤ q := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hu : eLpNorm u q μ = 1 := by
    change eLpNorm (fun _ : Ω => (1 : ℝ)) q μ = 1
    rw [eLpNorm_const' _ hq₀ ENNReal.ofReal_ne_top]
    simp
  have hEq₁ : x + u = f := funext fun w => sub_add_cancel (f w) 1
  have hEq₂ : f - x = u := funext fun w => sub_sub_cancel (f w) 1
  have hUpper := eLpNorm_add_le (f := x) (g := u) (μ := μ) hq₁
  rw [hEq₁, hu] at hUpper
  have hLower := eLpNorm_sub_le (f := f) (g := x) (μ := μ) hq₁
  rw [hEq₂, hu] at hLower
  have hxFinite : eLpNorm x q μ ≠ ∞ := hf.eLpNorm_ne_top
  have hfFinite : eLpNorm f q μ ≠ ∞ := (memLp_of_centered_one hf).eLpNorm_ne_top
  have hUpper' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hxFinite, ENNReal.one_ne_top⟩) hUpper
  have hLower' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfFinite, hxFinite⟩) hLower
  rw [ENNReal.toReal_add hxFinite ENNReal.one_ne_top, ENNReal.toReal_one] at hUpper'
  rw [ENNReal.toReal_add hfFinite hxFinite, ENNReal.toReal_one] at hLower'
  exact abs_le.mpr ⟨by linarith only [hLower'], by linarith only [hUpper']⟩

private theorem abs_integral_rpow_sub_one_le {f : Ω → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hx : MemLp (fun w => f w - 1) (ENNReal.ofReal p) μ) :
    |(∫ w, (f w) ^ p ∂μ) - 1| ≤ ∫ w, |f w - 1| ^ p ∂μ := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hIntX : Integrable (fun w => |f w - 1| ^ p) μ := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using
      hx.integrable_norm_rpow hp₀ ENNReal.ofReal_ne_top
  have hIntF : Integrable (fun w => (f w) ^ p) μ := by
    have h := (memLp_of_centered_one hx).integrable_norm_rpow hp₀ ENNReal.ofReal_ne_top
    have he : (fun w => ‖f w‖ ^ (ENNReal.ofReal p).toReal) = fun w => (f w) ^ p := by
      funext w
      rw [ENNReal.toReal_ofReal hp.le, Real.norm_of_nonneg (hf₀ w)]
    rwa [he] at h
  have hD : (∫ w, (f w) ^ p - 1 ∂μ) = (∫ w, (f w) ^ p ∂μ) - 1 := by
    rw [integral_sub hIntF (integrable_const (1 : ℝ))]
    simp
  rw [← hD]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((hIntF.sub (integrable_const (1 : ℝ))).abs) hIntX
  intro w
  change |f w ^ p - 1| ≤ |f w - 1| ^ p
  simpa only [Real.one_rpow] using
    abs_rpow_sub_rpow_le_rpow_abs_sub (hf₀ w) (by norm_num : 0 ≤ (1 : ℝ)) hp.le hp₁

/-- On a probability space, positive power moments of nonnegative functions
converge to one when the centered (L^p) error tends to zero. -/
theorem tendsto_integral_rpow_one_of_centered_eLpNorm {ι : Type*} (l : Filter ι)
    (f : ι → Ω → ℝ) (hf₀ : ∀ i w, 0 ≤ f i w) {p : ℝ} (hp : 0 < p)
    {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ i in l, MemLp (fun w => f i w - 1) (ENNReal.ofReal p) μ ∧
      0 ≤ r i ∧ eLpNorm (fun w => f i w - 1) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (r i)) :
    Tendsto (fun i => ∫ w, (f i w) ^ p ∂μ) l (𝓝 1) := by
  have hReal : ∀ᶠ i in l, MemLp (fun w => f i w - 1) (ENNReal.ofReal p) μ ∧
      (eLpNorm (fun w => f i w - 1) (ENNReal.ofReal p) μ).toReal ≤ r i := by
    filter_upwards [h] with i hi
    exact ⟨hi.1, by simpa only [ENNReal.toReal_ofReal hi.2.1] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hi.2.2⟩
  by_cases hp₁ : p ≤ 1
  · apply tendsto_iff_norm_sub_tendsto_zero.2
    apply squeeze_zero' (g := fun i => r i ^ p)
      (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (hr.rpow_const_nhds_zero hp)
    filter_upwards [hReal] with i hi
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ∫ w, |f i w - 1| ^ p ∂μ := abs_integral_rpow_sub_one_le (hf₀ i) hp hp₁ hi.1
      _ = (eLpNorm (fun w => f i w - 1) (ENNReal.ofReal p) μ).toReal ^ p :=
        integral_abs_rpow_eq_eLpNorm_real_rpow hp hi.1
      _ ≤ _ := Real.rpow_le_rpow ENNReal.toReal_nonneg hi.2 hp.le
  · have hp₁' : 1 ≤ p := (lt_of_not_ge hp₁).le
    have hN : Tendsto (fun i => (eLpNorm (f i) (ENNReal.ofReal p) μ).toReal) l (𝓝 1) := by
      apply tendsto_iff_norm_sub_tendsto_zero.2
      apply squeeze_zero' (g := r) (Eventually.of_forall (fun _ => norm_nonneg _)) _ hr
      filter_upwards [hReal] with i hi
      rw [Real.norm_eq_abs]
      exact (abs_eLpNorm_toReal_sub_one_le hp₁' hi.1).trans hi.2
    have hPow : Tendsto (fun i => (eLpNorm (f i) (ENNReal.ofReal p) μ).toReal ^ p) l (𝓝 1) := by
      simpa only [Real.one_rpow] using hN.rpow_const (Or.inr hp.le)
    apply hPow.congr'
    filter_upwards [hReal] with i hi
    rw [← integral_abs_rpow_eq_eLpNorm_real_rpow hp (memLp_of_centered_one hi.1)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      change |f i w| ^ p = (f i w) ^ p
      rw [abs_of_nonneg (hf₀ i w)])

/-- The centered second moment is the excess of the second moment above one
when the mean is exactly one. -/
theorem integral_sq_sub_one_of_integral_one {f : Ω → ℝ}
    (hf : MemLp f 2 μ) (hMean : (∫ w, f w ∂μ) = 1) :
    (∫ w, f w ^ 2 ∂μ) - 1 = ∫ w, (f w - 1) ^ 2 ∂μ := by
  have hInt := hf.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hSquare : Integrable (fun w => f w ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      hf.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
  have hLin := hInt.const_mul (2 : ℝ)
  have hSub : Integrable (fun w => f w ^ 2 - 2 * f w) μ :=
    hSquare.sub hLin
  symm
  calc
    _ = ∫ w, (f w ^ 2 - 2 * f w) + 1 ∂μ := integral_congr_ae
      (Eventually.of_forall (fun w => by ring))
    _ = _ := by
      rw [integral_add hSub (integrable_const (1 : ℝ)), integral_sub hSquare hLin,
        integral_const_mul, hMean]
      simp <;> ring

end

end BrownianWinding
