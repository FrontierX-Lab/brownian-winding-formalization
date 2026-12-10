import BrownianWinding.RadiusBound
import BrownianWinding.SectorRateCore
import BrownianWinding.BridgeExit
import BrownianWinding.PathContinuity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal

private theorem pinLoop_norm_le (w : PlanarPath) : ‖bridgePath 1 0 0 w‖ ≤ 2 * ‖w‖ := by
  apply (ContinuousMap.norm_le_of_nonempty (f := bridgePath 1 0 0 w)).2
  intro t
  simpa [dist_zero_right] using bridgePath_dist_le 1 0 0 w t

private theorem error_norm_le_radius_majorant (T : PlanarPath → PlanarPath)
    (hT : ∀ w, ‖T w‖ ≤ 2 * ‖w‖) (w : PlanarPath) (c : Convention) (k : ℤ)
    (hk : 2 ≤ k.natAbs) :
    ‖areaError c 1 k (T w)‖ ≤ (k : ℝ) ^ 2 * (8 * Real.pi ^ 2 * ‖w‖ ^ 2 + 1) := by
  have hkr : (2 : ℝ) ≤ |(k : ℝ)| := by
    have hcast : (2 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hcast
  have hk1 : 1 ≤ (k : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith only [hkr, mul_nonneg (sub_nonneg.mpr hkr) (abs_nonneg (k : ℝ))]
  obtain ⟨hA₀, hA₁⟩ := sectorArea_le_radius (T w) c k hk
  have hr : pathRadius (T w) = ‖T w‖ := (ContinuousMap.norm_eq_iSup_norm (T w)).symm
  rw [hr] at hA₁
  have hnorm : ‖T w‖ ^ 2 ≤ (2 * ‖w‖) ^ 2 := sq_le_sq.mpr (by
    simpa only [abs_of_nonneg (norm_nonneg (T w)), abs_of_nonneg (by positivity : 0 ≤ 2 * ‖w‖)]
      using hT w)
  have hA : sectorArea c (T w) k ≤ Real.pi * (2 * ‖w‖) ^ 2 :=
    hA₁.trans (mul_le_mul_of_nonneg_left hnorm Real.pi_pos.le)
  have hmono := mul_le_mul_of_nonneg_left hA
    (show 0 ≤ 2 * Real.pi * (k : ℝ) ^ 2 by positivity)
  change |2 * Real.pi * (k : ℝ) ^ 2 * sectorArea c (T w) k - 1| ≤ _
  let a := 2 * Real.pi * (k : ℝ) ^ 2 * sectorArea c (T w) k
  have ha : 0 ≤ a := mul_nonneg (by positivity) hA₀
  change |a - 1| ≤ _
  calc
    _ ≤ |a| + |(1 : ℝ)| := abs_sub _ _
    _ = a + 1 := by rw [abs_of_nonneg ha, abs_one]
    _ ≤ _ := by dsimp [a]; nlinarith only [hmono, hk1]

set_option maxHeartbeats 800000 in
/-- The deterministic radius bound of (7.3) transfers Wiener sup-norm
moments to the area error for unconditioned motion and the pinned loop. -/
theorem sectorArea_moment_bound_of_wiener_radius (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hRadius : ∀ p : ℝ, 0 < p →
      MemLp (fun w : PlanarPath => ‖w‖ ^ 2) (ENNReal.ofReal (2 * p)) μ) :
    ∀ p > 0, ∃ C > 0, ∀ (loop : Bool) (c : Convention) (k : ℤ), 2 ≤ k.natAbs →
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      MemLp (areaError c 1 k) (ENNReal.ofReal (2 * p)) P ∧
        eLpNorm (areaError c 1 k) (ENNReal.ofReal (2 * p)) P ≤
          ENNReal.ofReal (C * (k : ℝ) ^ 2) := by
  have : IsProbabilityMeasure μ := hμ.probability
  intro p hp
  let q := ENNReal.ofReal (2 * p)
  let g (w : PlanarPath) := 8 * Real.pi ^ 2 * ‖w‖ ^ 2 + 1
  have hg : MemLp g q μ :=
    ((hRadius p hp).const_mul (8 * Real.pi ^ 2)).add (memLp_const 1)
  let C := (eLpNorm g q μ).toReal + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro loop c k hk
  have hMain (T : PlanarPath → PlanarPath) (hM : Measurable T)
      (hT : ∀ w, ‖T w‖ ≤ 2 * ‖w‖) :
      MemLp (areaError c 1 k) q (Measure.map T μ) ∧
        eLpNorm (areaError c 1 k) q (Measure.map T μ) ≤
          ENNReal.ofReal (C * (k : ℝ) ^ 2) := by
    have hMeas : Measurable (areaError c 1 k) := by
      unfold areaError
      exact (measurable_const.mul (measurable_sectorArea c k)).sub measurable_const
    have hcomp := (hMeas.comp hM).aestronglyMeasurable (μ := μ)
    have hPointwise : ∀ᵐ w ∂μ,
        ‖(areaError c 1 k ∘ T) w‖ ≤ (k : ℝ) ^ 2 * g w :=
      ae_of_all _ (fun w => error_norm_le_radius_majorant T hT w c k hk)
    constructor
    · apply (memLp_map_measure_iff hMeas.aestronglyMeasurable hM.aemeasurable).2
      exact (hg.const_mul ((k : ℝ) ^ 2)).mono' hcomp hPointwise
    · rw [eLpNorm_map_measure hMeas.aestronglyMeasurable hM.aemeasurable]
      calc
        _ ≤ eLpNorm (fun w => (k : ℝ) ^ 2 * g w) q μ :=
          eLpNorm_mono_ae_real hcomp hPointwise
        _ ≤ ‖(k : ℝ) ^ 2‖ₑ * eLpNorm g q μ := by
          change eLpNorm (((k : ℝ) ^ 2) • g) q μ ≤ _
          exact eLpNorm_const_smul_le
        _ ≤ _ := by
          have hne := hg.eLpNorm_ne_top
          have hgt : eLpNorm g q μ ≤ ENNReal.ofReal C := by
            calc
              _ = ENNReal.ofReal (eLpNorm g q μ).toReal := (ENNReal.ofReal_toReal hne).symm
              _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), mul_comm C,
            ENNReal.ofReal_mul (sq_nonneg _)]
          exact mul_le_mul_of_nonneg_left hgt bot_le
  cases loop
  · simpa only [Bool.false_eq_true, ite_false, Measure.map_id] using
      hMain id measurable_id (fun w => by dsimp; linarith [norm_nonneg w])
  · simpa only [ite_true, bridgeLaw] using
      hMain (bridgePath 1 0 0) (measurable_bridgePath 1 0 0) pinLoop_norm_le

#print axioms sectorArea_moment_bound_of_wiener_radius

end BrownianWinding
