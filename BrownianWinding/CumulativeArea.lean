import BrownianWinding.Paths
import BrownianWinding.MeanEstimates
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

theorem cumulativeSector_eq_iUnion_chord (w : PlanarPath) (N : ℕ) :
    cumulativeSector w N = ⋃ m : ℕ, sector .chord w ((m + N : ℕ) : ℤ) := by
  ext y
  change (y ∉ pathTrace w ∧ y ∉ closingChord w ∧ (N : ℤ) ≤ chordClosedIndex w y)
    ↔ y ∈ ⋃ m : ℕ, sector .chord w ((m + N : ℕ) : ℤ)
  rw [mem_iUnion]
  constructor
  · rintro ⟨ht, hc, hN⟩
    refine ⟨(chordClosedIndex w y - (N : ℤ)).toNat, ht, hc, ?_⟩
    push_cast
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hN), sub_add_cancel]
  · rintro ⟨m, ht, hc, hi⟩
    refine ⟨ht, hc, ?_⟩
    rw [hi]
    exact_mod_cast (show N ≤ m + N by omega)

theorem chordSector_pairwise_disjoint (w : PlanarPath) (N : ℕ) :
    Pairwise (fun i j : ℕ => Disjoint
      (sector .chord w ((i + N : ℕ) : ℤ)) (sector .chord w ((j + N : ℕ) : ℤ))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hyi hyj
  have hi : chordClosedIndex w y = ((i + N : ℕ) : ℤ) := hyi.2.2
  have hj : chordClosedIndex w y = ((j + N : ℕ) : ℤ) := hyj.2.2
  exact hij (by omega)

theorem cumulativeArea_eq_tsum_sectorArea {w : PlanarPath} (N : ℕ)
    (hMeas : ∀ m : ℕ, MeasurableSet (sector .chord w ((m + N : ℕ) : ℤ)))
    (hFinite : (volume : Measure ℂ) (cumulativeSector w N) ≠ ∞) :
    cumulativeArea w N = ∑' m : ℕ, sectorArea .chord w ((m + N : ℕ) : ℤ) := by
  have hEq := cumulativeSector_eq_iUnion_chord w N
  unfold cumulativeArea sectorArea
  rw [hEq, measure_iUnion (chordSector_pairwise_disjoint w N) hMeas]
  apply ENNReal.tsum_toReal_eq
  intro m
  apply ne_top_of_le_ne_top hFinite
  apply measure_mono
  rw [hEq]
  exact subset_iUnion (fun m : ℕ => sector .chord w ((m + N : ℕ) : ℤ)) m

/-- Corollary 1.5's mean estimate after identifying the level and cumulative sectors.
The analytic hypotheses concern expected single-level areas and the finite areas on the
actual Brownian path. They apply to either of the unit-duration laws. -/
theorem cumulativeArea_mean_estimate_of_level_means
    (μ : Measure PlanarPath) (N : ℕ) (hN : 1 ≤ N) (C : ℝ) (hC : 0 ≤ C)
    (hAreas : ∀ᵐ w ∂μ,
      (∀ m : ℕ, MeasurableSet (sector .chord w ((m + N : ℕ) : ℤ))) ∧
        (volume : Measure ℂ) (cumulativeSector w N) ≠ ∞)
    (hInt : ∀ m : ℕ, Integrable (fun w => sectorArea .chord w ((m + N : ℕ) : ℤ)) μ)
    (hSum : Summable (fun m : ℕ =>
      ∫ w, sectorArea .chord w ((m + N : ℕ) : ℤ) ∂μ))
    (hMean : ∀ k : ℕ, N ≤ k →
      |2 * Real.pi * (∫ w, sectorArea .chord w (k : ℤ) ∂μ) - 1 / (k : ℝ) ^ 2| ≤
        C / (k : ℝ) ^ 4) :
    |2 * Real.pi * (N : ℝ) * (∫ w, cumulativeArea w N ∂μ) -
        1 - 1 / (2 * (N : ℝ))| ≤ (2 * C + 1) / (N : ℝ) ^ 2 := by
  let a : ℕ → PlanarPath → ℝ := fun m w => sectorArea .chord w ((m + N : ℕ) : ℤ)
  have hSumNorm : Summable (fun m : ℕ => ∫ w, ‖a m w‖ ∂μ) := by
    refine hSum.congr fun m => integral_congr_ae (.of_forall fun w => ?_)
    exact (Real.norm_of_nonneg ENNReal.toReal_nonneg).symm
  have hInterchange := (hasSum_integral_of_summable_integral_norm hInt hSumNorm).tsum_eq
  have hCumulative : (∫ w, cumulativeArea w N ∂μ) = ∑' m : ℕ, ∫ w, a m w ∂μ := by
    rw [hInterchange]
    apply integral_congr_ae
    filter_upwards [hAreas] with w hw
    exact cumulativeArea_eq_tsum_sectorArea N hw.1 hw.2
  have hEst := cumulative_mean_error_of_level_mean_error
    (fun k => 2 * Real.pi * (∫ w, sectorArea .chord w (k : ℤ) ∂μ)) N hN C hC hMean
  rw [hCumulative]
  have hNorm :
      (∑' m : ℕ, (2 * Real.pi) * (∫ w, a m w ∂μ)) =
        (2 * Real.pi) * ∑' m : ℕ, ∫ w, a m w ∂μ := hSum.tsum_mul_left _
  change |(N : ℝ) * (∑' m : ℕ, (2 * Real.pi) * (∫ w, a m w ∂μ)) -
      1 - 1 / (2 * (N : ℝ))| ≤ _ at hEst
  rw [hNorm] at hEst
  convert hEst using 1 <;> ring

#print axioms cumulativeSector_eq_iUnion_chord
#print axioms cumulativeArea_eq_tsum_sectorArea
#print axioms cumulativeArea_mean_estimate_of_level_means

end BrownianWinding
