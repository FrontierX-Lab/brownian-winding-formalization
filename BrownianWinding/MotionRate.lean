import BrownianWinding.MotionScaling
import BrownianWinding.PathContinuity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

theorem measurable_areaError (c : Convention) (h : ℝ) (n : ℤ) :
    Measurable (areaError c h n) := by
  unfold areaError
  exact ((measurable_const (a := 2 * Real.pi * (n : ℝ) ^ 2)).mul
    (measurable_sectorArea c n)).sub (measurable_const (a := h))

theorem measurable_motionPath (h : ℝ) : Measurable (motionPath h) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun w : PlanarPath => Real.sqrt h • w t)
  exact (ContinuousMap.measurable_eval (Y := ℂ) t).const_smul (Real.sqrt h)

private theorem measurableSet_sector_rate_event (X : ℤ → PlanarPath → ℝ)
    (hX : ∀ n, Measurable (X n)) :
    MeasurableSet {w | ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℤ, N ≤ n.natAbs →
      |X n w| ≤ C * sectorRate n.natAbs} := by
  let A (m N : ℕ) (n : ℤ) : Set PlanarPath := {w | 3 ≤ N ∧
    (N ≤ n.natAbs → |X n w| ≤ ((m : ℝ) + 1) * sectorRate n.natAbs)}
  have hA (m N n) : MeasurableSet (A m N n) := by
    by_cases hN : 3 ≤ N
    · by_cases hn : N ≤ n.natAbs
      · simpa only [A, hN, hn, true_and, true_implies, Real.norm_eq_abs] using
          measurableSet_le (hX n).norm
            (measurable_const (a := ((m : ℝ) + 1) * sectorRate n.natAbs))
      · simp [A, hN, hn]
    · simp [A, hN]
  suffices heq : {w | ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n : ℤ, N ≤ n.natAbs →
      |X n w| ≤ C * sectorRate n.natAbs} = ⋃ m : ℕ, ⋃ N : ℕ, ⋂ n : ℤ, A m N n by
    rw [heq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun N => MeasurableSet.iInter (hA m N)
  ext w
  constructor
  · rintro ⟨C, hC, N, hN, hw⟩
    obtain ⟨m, hm⟩ := exists_nat_gt C
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨N, mem_iInter.mpr fun n => ⟨hN, ?_⟩⟩⟩
    intro hn
    have hnR : 1 ≤ (n.natAbs : ℝ) := by exact_mod_cast (show 1 ≤ n.natAbs by omega)
    have hr : 0 ≤ sectorRate n.natAbs :=
      div_nonneg (pow_nonneg (Real.log_nonneg hnR) _) (by positivity)
    exact (hw n hn).trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  · intro hw
    obtain ⟨m, hm⟩ := mem_iUnion.mp hw
    obtain ⟨N, hx⟩ := mem_iUnion.mp hm
    have hN : 3 ≤ N := (mem_iInter.mp hx 0).1
    exact ⟨(m : ℝ) + 1, by positivity, N, hN, fun n => (mem_iInter.mp hx n).2⟩

/-- A measurable change of sample paths and positive rescaling of the error
preserve both the moment rate and the pathwise rate. -/
theorem hasSectorRate_map_scale {μ : Measure PlanarPath} (F : PlanarPath → PlanarPath)
    (hF : Measurable F) (X Y : ℤ → PlanarPath → ℝ)
    (hY : ∀ n, Measurable (Y n)) {a : ℝ} (ha : 0 < a)
    (hEq : ∀ n w, Y n (F w) = a * X n w) (hx : HasSectorRate μ X) :
    HasSectorRate (Measure.map F μ) Y := by
  constructor
  · intro p hp
    obtain ⟨C, hC, hRate⟩ := hx.1 p hp
    refine ⟨a * C, mul_pos ha hC, ?_⟩
    intro n hn
    obtain ⟨hLp, hNorm⟩ := hRate n hn
    have he : Y n ∘ F = fun w => a * X n w := funext (hEq n)
    constructor
    · apply (memLp_map_measure_iff (hY n).aestronglyMeasurable hF.aemeasurable).2
      rw [he]
      exact hLp.const_mul a
    · rw [eLpNorm_map_measure (hY n).aestronglyMeasurable hF.aemeasurable, he]
      calc
        _ ≤ ‖a‖ₑ * eLpNorm (X n) (ENNReal.ofReal p) μ := by
          change eLpNorm (a • X n) (ENNReal.ofReal p) μ ≤ _
          exact eLpNorm_const_smul_le
        _ ≤ ‖a‖ₑ * ENNReal.ofReal (C * sectorRate n.natAbs) :=
          mul_le_mul_of_nonneg_left hNorm bot_le
        _ = _ := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_pos ha, ← ENNReal.ofReal_mul ha.le, mul_assoc]
  · unfold IsAlmostSureSectorBound
    rw [ae_map_iff hF.aemeasurable (measurableSet_sector_rate_event Y hY)]
    filter_upwards [hx.2] with w hw
    obtain ⟨C, hC, N, hN, hw⟩ := hw
    refine ⟨a * C, mul_pos ha hC, N, hN, ?_⟩
    intro n hn
    rw [hEq, abs_mul, abs_of_pos ha, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw n hn) ha.le

/-- The unit-duration rate implies the rate at every fixed positive duration. -/
theorem hasSectorRate_motionPath {μ : Measure PlanarPath} (c : Convention)
    {h : ℝ} (hh : 0 < h) (hUnit : HasSectorRate μ (areaError c 1)) :
    HasSectorRate (Measure.map (motionPath h) μ) (areaError c h) :=
  hasSectorRate_map_scale (motionPath h) (measurable_motionPath h) (areaError c 1)
    (areaError c h) (measurable_areaError c h) hh (fun n w => areaError_motionPath w hh c n) hUnit

#print axioms hasSectorRate_motionPath

end BrownianWinding
