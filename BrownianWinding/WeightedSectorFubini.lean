import BrownianWinding.ConfinedAreaFubini
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.Normed

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Set
open scoped ENNReal

/-- Signed Fubini for a measurable relation whose sections are almost surely
supported on a single set of finite measure. -/
theorem integral_setIntegral_eq_integral_real_sections
    {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P] (Q : Measure Y) [SFinite Q]
    (S : Set (Ω × Y)) (hS : MeasurableSet S) (D : Set Y) (hD : MeasurableSet D) (hDf : Q D ≠ ∞)
    (hSupp : ∀ᵐ w ∂P, ∀ y, (w, y) ∈ S → y ∈ D)
    (f : Y → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ y, ‖f y‖ ≤ M) :
    (∫ w, (∫ y in {y | (w, y) ∈ S}, f y ∂Q) ∂P) =
      ∫ y, f y * P.real {w | (w, y) ∈ S} ∂Q := by
  let T : Set (Ω × Y) := (univ : Set Ω) ×ˢ D
  have hT : MeasurableSet T := MeasurableSet.univ.prod hD
  have hTf : (P.prod Q) T ≠ ∞ := by
    dsimp only [T]
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top P _) hDf
  let G : Ω × Y → ℝ := S.indicator (fun q => f q.2)
  let H : Ω × Y → ℝ := T.indicator (fun _ => M)
  have hG : Measurable G := (hf.comp measurable_snd).indicator hS
  have hH : Measurable H := measurable_const.indicator hT
  have hHInt : Integrable H (P.prod Q) := (integrableOn_const hTf).integrable_indicator hT
  have hGInt : Integrable G (P.prod Q) := by
    refine hHInt.mono' hG.aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_le hG.norm hH)).2 ?_
    filter_upwards [hSupp] with w hw
    refine ae_of_all _ fun y => ?_
    by_cases hy : (w, y) ∈ S
    · have hInside : (w, y) ∈ T := ⟨mem_univ w, hw y hy⟩
      dsimp only [G, H]
      rw [indicator_of_mem hy, indicator_of_mem hInside]
      exact hBound y
    · dsimp only [G, H]
      rw [indicator_of_notMem hy, norm_zero]
      by_cases hInside : (w, y) ∈ T
      · rw [indicator_of_mem hInside]
        exact hM
      · rw [indicator_of_notMem hInside]
  have hFirst (w : Ω) : (∫ y in {y | (w, y) ∈ S}, f y ∂Q) = ∫ y, G (w, y) ∂Q := by
    have hSet : MeasurableSet {y | (w, y) ∈ S} :=
      hS.preimage (measurable_const.prodMk measurable_id)
    rw [← integral_indicator hSet]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    dsimp only [G]
    by_cases hy : (w, y) ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ {y | (w, y) ∈ S} from hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (show y ∉ {y | (w, y) ∈ S} from hy)]
  have hSecond (y : Y) : (∫ w, G (w, y) ∂P) = f y * P.real {w | (w, y) ∈ S} := by
    let Sy : Set Ω := {w | (w, y) ∈ S}
    have hSy : MeasurableSet Sy := hS.preimage (measurable_id.prodMk measurable_const)
    have hSection : (fun w => G (w, y)) = Sy.indicator (fun _ => f y) := by
      funext w
      dsimp only [G]
      by_cases hw : w ∈ Sy
      · rw [indicator_of_mem (show (w, y) ∈ S from hw), indicator_of_mem hw]
      · rw [indicator_of_notMem (show (w, y) ∉ S from hw), indicator_of_notMem hw]
    rw [hSection, integral_indicator_const (f y) hSy, smul_eq_mul, mul_comm]
  simp_rw [hFirst]
  rw [integral_integral_swap (f := fun w y => G (w, y))
    (show Integrable (Function.uncurry fun w y => G (w, y)) (P.prod Q) from hGInt)]
  simp_rw [hSecond]

/-- Signed spatial Fubini for a bounded continuous test and a family of paths
whose high sectors are almost surely contained in a deterministic ball. -/
theorem integral_sectorMeasure_eq_integral_real_mem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (W : Ω → PlanarPath) (hW : Measurable W)
    (c : Convention) {k : ℤ} (hk : 2 ≤ k.natAbs) {R : ℝ}
    (hRad : ∀ᵐ w ∂P, pathRadius (W w) ≤ R) (f : ℂ →ᵇ ℝ) :
    (∫ w, (∫ y, f y ∂sectorMeasure c (W w) k) ∂P) =
      (2 * Real.pi * (k : ℝ) ^ 2) * ∫ y : ℂ, f y * P.real {w | y ∈ sector c (W w) k} := by
  let S : Set (Ω × ℂ) := {q | q.2 ∈ sector c (W q.1) k}
  have hS : MeasurableSet S := (measurableSet_sector_joint c k).preimage
    ((hW.comp measurable_fst).prodMk measurable_snd)
  let D := Metric.closedBall (0 : ℂ) R
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hDf : (volume : Measure ℂ) D ≠ ∞ := (isCompact_closedBall _ _).measure_ne_top
  have hSupp : ∀ᵐ w ∂P, ∀ y, (w, y) ∈ S → y ∈ D := by
    filter_upwards [hRad] with w hw
    intro y hy
    have hBall := highSector_subset_radiusBall (W w) c k hk (show y ∈ sector c (W w) k from hy)
    have hNorm : pathRadius (W w) = ‖W w‖ := (ContinuousMap.norm_eq_iSup_norm _).symm
    rw [← hNorm] at hBall
    exact Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hBall).trans hw)
  have hSector (w : Ω) :
      (∫ y, f y ∂sectorMeasure c (W w) k) =
        (2 * Real.pi * (k : ℝ) ^ 2) * ∫ y in {y | (w, y) ∈ S}, f y := by
    rw [sectorMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] <;> rfl
  simp_rw [hSector]
  rw [integral_const_mul]
  rw [integral_setIntegral_eq_integral_real_sections P volume S hS D hD hDf hSupp f
    f.continuous.measurable (norm_nonneg f) f.norm_coe_le_norm] <;> rfl

end BrownianWinding
