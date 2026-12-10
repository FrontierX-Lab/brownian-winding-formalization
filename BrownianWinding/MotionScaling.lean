import BrownianWinding.GluedAngular
import BrownianWinding.SectorRateCore
import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Abel

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal Pointwise

private theorem angularIncrement_motionPath (w : PlanarPath) {h : ℝ} (hh : 0 < h) (y : ℂ)
    (hy : y ∉ pathTrace w) :
    angularIncrement (motionPath h w) (Real.sqrt h • y) = angularIncrement w y := by
  let r := Real.sqrt h
  have hr := Real.sqrt_pos.mpr hh
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hy' : r • y ∉ pathTrace (motionPath h w) := by
    rintro ⟨t, ht⟩
    change r • w t = r • y at ht
    simp only [Complex.real_smul] at ht
    exact hy ⟨t, mul_left_cancel₀ hrC ht⟩
  let L := ContinuousMap.const unitInterval (Complex.log (r : ℂ)) + logLift w y hy
  have hL (t : unitInterval) : Complex.exp (L t) = motionPath h w t - r • y := by
    change Complex.exp (Complex.log (r : ℂ) + logLift w y hy t) = r • w t - r • y
    rw [Complex.exp_add, Complex.exp_log hrC, exp_logLift, ← smul_sub, Complex.real_smul]
  rw [angularIncrement_eq_of_log_lift (motionPath h w) (r • y) hy' L hL,
    angularIncrement_eq_of_log_lift w y hy (logLift w y hy) (exp_logLift w y hy)]
  change (Complex.log (r : ℂ) + logLift w y hy 1 -
    (Complex.log (r : ℂ) + logLift w y hy 0)).im =
      (logLift w y hy 1 - logLift w y hy 0).im
  congr 1
  abel

private theorem motionPath_mem_sector_iff (w : PlanarPath) {h : ℝ} (hh : 0 < h)
    (y : ℂ) (c : Convention) (k : ℤ) :
    Real.sqrt h • y ∈ sector c (motionPath h w) k ↔ y ∈ sector c w k := by
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hInject : Function.Injective (fun z : ℂ => r • z) := by
    intro a b hab
    simp only [Complex.real_smul] at hab
    exact mul_left_cancel₀ hrC hab
  have hTrace : r • y ∈ pathTrace (motionPath h w) ↔ y ∈ pathTrace w := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, hInject ht⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, rfl⟩
  by_cases hy : y ∈ pathTrace w
  · have hy' := hTrace.mpr hy
    change r • y ∈ _ ↔ _
    cases c <;> simp only [sector, mem_ofPred_eq, hy, hy', not_true_eq_false, false_and]
  have hy' : r • y ∉ pathTrace (motionPath h w) := fun h => hy (hTrace.mp h)
  let A : ℂ →ᵃ[ℝ] ℂ := (r • LinearMap.id : ℂ →ₗ[ℝ] ℂ).toAffineMap
  have hChord : r • y ∈ closingChord (motionPath h w) ↔ y ∈ closingChord w := by
    have himage : (fun z : ℂ => r • z) '' closingChord w = closingChord (motionPath h w) :=
      image_segment ℝ A (w 0) (w 1)
    rw [← himage]
    constructor
    · rintro ⟨x, hx, he⟩
      exact (hInject he) ▸ hx
    · exact fun hy => ⟨y, hy, rfl⟩
  have hSub (t : unitInterval) :
      motionPath h w t - r • y = (r : ℂ) * (w t - y) := by
    change r • w t - r • y = _
    rw [← smul_sub, Complex.real_smul]
  have hRatio : (motionPath h w 1 - r • y) / (motionPath h w 0 - r • y)
      = (w 1 - y) / (w 0 - y) := by
    rw [hSub, hSub, mul_div_mul_left _ _ hrC]
  have hInitial : Complex.arg (motionPath h w 0 - r • y) = Complex.arg (w 0 - y) := by
    rw [hSub, Complex.arg_real_mul _ hr]
  have hAngle := angularIncrement_motionPath w hh y hy
  change angularIncrement (motionPath h w) (r • y) = _ at hAngle
  have hIdx : chordClosedIndex (motionPath h w) (r • y) = chordClosedIndex w y := by
    unfold chordClosedIndex
    rw [hAngle, hRatio]
  change r • y ∈ sector c (motionPath h w) k ↔ _
  cases c <;> simp only [sector, mem_ofPred_eq, hy, hy', not_false_eq_true, true_and,
    hAngle, hChord, hIdx, hInitial]

/-- Brownian scaling transports the entire signed sector by spatial dilation. -/
theorem sector_motionPath_eq_smul (w : PlanarPath) {h : ℝ} (hh : 0 < h) (c : Convention) (k : ℤ) :
    sector c (motionPath h w) k = Real.sqrt h • sector c w k := by
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  ext x
  change x ∈ sector c (motionPath h w) k ↔ x ∈ (fun y => r • y) '' sector c w k
  constructor
  · intro hx
    have he : r • (r⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    exact ⟨r⁻¹ • x, (motionPath_mem_sector_iff w hh _ c k).mp (he.symm ▸ hx), he⟩
  · rintro ⟨y, hy, rfl⟩
    exact (motionPath_mem_sector_iff w hh _ c k).mpr hy

/-- Brownian scaling multiplies the area of each signed winding sector
by the time factor, for every convention. -/
theorem sectorArea_motionPath (w : PlanarPath) {h : ℝ} (hh : 0 < h) (c : Convention) (k : ℤ) :
    sectorArea c (motionPath h w) k = h * sectorArea c w k := by
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.mpr hh
  have hSet := sector_motionPath_eq_smul w hh c k
  unfold sectorArea
  rw [hSet, Measure.addHaar_smul_of_nonneg volume hr.le, Complex.finrank_real_complex,
    show r ^ 2 = h from Real.sq_sqrt hh.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le]

theorem areaError_motionPath (w : PlanarPath) {h : ℝ} (hh : 0 < h) (c : Convention) (k : ℤ) :
    areaError c h k (motionPath h w) = h * areaError c 1 k w := by
  unfold areaError
  rw [sectorArea_motionPath w hh]
  ring

#print axioms areaError_motionPath

end BrownianWinding
