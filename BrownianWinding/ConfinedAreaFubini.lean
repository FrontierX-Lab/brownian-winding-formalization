import BrownianWinding.PathContinuity
import BrownianWinding.RadiusBound
import BrownianWinding.GluedPathSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- At a genuine high level the sector area is finite. -/
theorem volume_sector_ne_top (w : PlanarPath) (c : Convention) (k : ℤ) (hk : 2 ≤ k.natAbs) :
    (volume : Measure ℂ) (sector c w k) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (measure_mono (highSector_subset_radiusBall w c k hk))
  rw [Complex.volume_closedBall]
  finiteness

private theorem integral_sectorArea_eq_integral_real_mem_of_finite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (W : Ω → PlanarPath) (hW : Measurable W)
    (c : Convention) (k : ℤ) (hFin : ∀ w, (volume : Measure ℂ) (sector c w k) ≠ ∞) :
    (∫ w, sectorArea c (W w) k ∂P) =
      ∫ y : ℂ, P.real {w | y ∈ sector c (W w) k} := by
  let S := {p : Ω × ℂ | p.2 ∈ sector c (W p.1) k}
  have hS : MeasurableSet S :=
    (measurableSet_sector_joint c k).preimage ((hW.comp measurable_fst).prodMk measurable_snd)
  have hA : Measurable (fun w => sectorArea c (W w) k) :=
    (measurable_sectorArea c k).comp hW
  have hAS : MeasurableSet {p : ℂ × Ω | p.1 ∈ sector c (W p.2) k} :=
    hS.preimage (measurable_snd.prodMk measurable_fst)
  have hp : Measurable (fun y : ℂ => P.real {w | y ∈ sector c (W w) k}) :=
    (measurable_measure_prodMk_left (ν := P) hAS).ennreal_toReal
  have hAreaNonneg : 0 ≤ᵐ[P] fun w => sectorArea c (W w) k :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hProbNonneg : 0 ≤ᵐ[volume] fun y : ℂ => P.real {w | y ∈ sector c (W w) k} :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae hAreaNonneg hA.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hProbNonneg hp.aestronglyMeasurable]
  apply congrArg ENNReal.toReal
  have hLeft (w : Ω) : Prod.mk w ⁻¹' S = sector c (W w) k := rfl
  have hRight (y : ℂ) : (fun w => (w, y)) ⁻¹' S = {w | y ∈ sector c (W w) k} := rfl
  have hSections := (Measure.prod_apply (μ := P) (ν := (volume : Measure ℂ)) hS).symm.trans
    (Measure.prod_apply_symm (μ := P) (ν := (volume : Measure ℂ)) hS)
  simp_rw [hLeft, hRight] at hSections
  simpa only [sectorArea, Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _),
    ENNReal.ofReal_toReal (hFin _)] using hSections

/-- Fubini converts a mean sector area to the spatial integral of the probabilities. -/
theorem integral_sectorArea_eq_integral_real_mem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (W : Ω → PlanarPath) (hW : Measurable W)
    (c : Convention) (k : ℤ) (hk : 2 ≤ k.natAbs) :
    (∫ w, sectorArea c (W w) k ∂P) =
      ∫ y : ℂ, P.real {w | y ∈ sector c (W w) k} :=
  integral_sectorArea_eq_integral_real_mem_of_finite P W hW c k
    (fun w => volume_sector_ne_top w c k hk)

/-- Every nonzero chord-closed sector is confined by the path radius. -/
theorem integral_chordSectorArea_eq_integral_real_mem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (W : Ω → PlanarPath) (hW : Measurable W)
    (k : ℤ) (hk : k ≠ 0) :
    (∫ w, sectorArea .chord (W w) k ∂P) =
      ∫ y : ℂ, P.real {w | y ∈ sector .chord (W w) k} := by
  refine integral_sectorArea_eq_integral_real_mem_of_finite P W hW .chord k (fun w => ?_)
  have hSubset : sector .chord w k ⊆ Metric.closedBall (0 : ℂ) ‖w‖ := by
    intro y hy
    by_contra hOut
    have hNorm : ‖w‖ < ‖y‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hOut
    have hIndex : chordClosedIndex w y = k := hy.2.2
    exact hk (hIndex.symm.trans (chordClosedIndex_eq_zero_of_norm_lt w hNorm))
  apply ne_top_of_le_ne_top _ (measure_mono hSubset)
  rw [Complex.volume_closedBall]
  finiteness

theorem confinedAreaMean_eq_integral_real_mem
    (μ : Measure PlanarPath) {n : ℕ} (κ : ℝ) (z : Vertices n)
    [IsFiniteMeasure (confinedProductLaw μ κ z)] (c : Convention) (k : ℤ) (hk : 2 ≤ k.natAbs) :
    confinedAreaMean μ κ z c k =
      ∫ y : ℂ, (confinedProductLaw μ κ z).real {w | y ∈ sector c (glueMesh z w) k} :=
  integral_sectorArea_eq_integral_real_mem _ _ (measurable_glueMesh z) c k hk

end BrownianWinding
