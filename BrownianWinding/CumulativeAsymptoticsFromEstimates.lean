import BrownianWinding.CumulativeSeriesRate
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

private theorem positiveChordArea_integrable_of_rate {P : Measure PlanarPath}
    [IsProbabilityMeasure P] (hRate : HasSectorRate P (areaError .chord 1))
    (k : ℕ) (hk : 3 ≤ k) : Integrable (fun w => sectorArea .chord w (k : ℤ)) P := by
  obtain ⟨C, hC, hBound⟩ := hRate.1 1 zero_lt_one
  have hErr : MemLp (areaError .chord 1 (k : ℤ)) 1 P := by
    simpa only [ENNReal.ofReal_one] using (hBound (k : ℤ) (by simpa using hk)).1
  let M := 2 * Real.pi * (k : ℝ) ^ 2
  have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hM : M ≠ 0 := mul_ne_zero (by positivity) (pow_ne_zero _ hk₀)
  have hInt : Integrable (fun w => M⁻¹ * (areaError .chord 1 (k : ℤ) w + 1)) P :=
    ((memLp_one_iff_integrable.mp hErr).add (integrable_const (1 : ℝ))).const_mul M⁻¹
  refine hInt.congr (ae_of_all _ fun w => ?_)
  change M⁻¹ * (areaError .chord 1 (k : ℤ) w + 1) = _
  simp only [areaError, Int.cast_natCast, sub_add_cancel]
  change M⁻¹ * (M * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ hM, one_mul]

set_option maxHeartbeats 600000 in
private theorem expectedPositiveChordArea_summable {P : Measure PlanarPath} {N : ℕ}
    {C : ℝ} (hMean : ∀ k : ℕ, N ≤ k →
      |2 * Real.pi * (∫ w, sectorArea .chord w (k : ℤ) ∂P) - 1 / (k : ℝ) ^ 2| ≤
        C / (k : ℝ) ^ 4) :
    Summable (fun m : ℕ => ∫ w, sectorArea .chord w ((m + N : ℕ) : ℤ) ∂P) := by
  have h₂ : Summable (fun m : ℕ => 1 / ((m + N : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff N).2 (Real.summable_one_div_nat_pow.2 (by decide))
  have h₄ : Summable (fun m : ℕ => 1 / ((m + N : ℕ) : ℝ) ^ 4) :=
    (summable_nat_add_iff N).2 (Real.summable_one_div_nat_pow.2 (by decide))
  have hUpper : Summable (fun m : ℕ =>
      (1 / ((m + N : ℕ) : ℝ) ^ 2 + C / ((m + N : ℕ) : ℝ) ^ 4) / (2 * Real.pi)) := by
    simpa only [mul_one_div] using (h₂.add (h₄.mul_left C)).div_const (2 * Real.pi)
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ =>
    ENNReal.toReal_nonneg) ?_ hUpper
  intro m
  rw [le_div_iff₀ (by positivity : 0 < 2 * Real.pi), mul_comm _ (2 * Real.pi)]
  have h := sub_le_iff_le_add.mp (abs_le.mp (hMean (m + N) (by omega))).2
  simpa only [add_comm (C / ((m + N : ℕ) : ℝ) ^ 4) (1 / ((m + N : ℕ) : ℝ) ^ 2)] using h

/-- The cumulative mean and (L^p) lower bound obtained from the level means. -/
theorem cumulativeMeanLower_of_rate_and_level_means {P : Measure PlanarPath} [IsProbabilityMeasure P]
    (hRate : HasSectorRate P (areaError .chord 1))
    (hL1 : ∀ N : ℕ, 3 ≤ N → Integrable (cumulativeError N) P)
    (C : ℝ) (hC : 0 ≤ C)
    (hMean : ∀ k : ℕ, 3 ≤ k →
      |2 * Real.pi * (∫ w, sectorArea .chord w (k : ℤ) ∂P) - 1 / (k : ℝ) ^ 2| ≤
        C / (k : ℝ) ^ 4) :
    (∃ D > 0, ∀ N : ℕ, 3 ≤ N →
      |(∫ w, 2 * Real.pi * N * cumulativeArea w N ∂P) -
        (1 + 1 / (2 * (N : ℝ)))| ≤ D / (N : ℝ) ^ 2) ∧
    (∀ p : ℝ, 1 ≤ p → ∃ D > 0, ∀ N : ℕ, 3 ≤ N →
      ENNReal.ofReal (1 / (2 * (N : ℝ)) - D / (N : ℝ) ^ 2) ≤
        eLpNorm (cumulativeError N) (ENNReal.ofReal p) P) := by
  let D := 2 * C + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hData (N : ℕ) (hN : 3 ≤ N) :
      |(∫ w, 2 * Real.pi * N * cumulativeArea w N ∂P) -
        (1 + 1 / (2 * (N : ℝ)))| ≤ D / (N : ℝ) ^ 2 := by
    have hInt (m : ℕ) := positiveChordArea_integrable_of_rate hRate (m + N) (by omega)
    have hMean' (k : ℕ) (hk : N ≤ k) := hMean k (hN.trans hk)
    have hSum := expectedPositiveChordArea_summable hMean'
    have hBase := cumulativeArea_mean_estimate_of_level_means P N (by omega) C hC
      (ae_of_all _ fun w => ⟨fun m => measurableSet_chordSector w ((m + N : ℕ) : ℤ),
        cumulativeSector_ne_top N (by omega) w⟩) hInt hSum hMean'
    simpa only [integral_const_mul, sub_add_eq_sub_sub, D] using hBase
  refine ⟨⟨D, hD, hData⟩, ?_⟩
  intro p hp
  refine ⟨D, hD, fun N hN => ?_⟩
  have hError := hL1 N hN
  have hScale : Integrable (fun w => 2 * Real.pi * N * cumulativeArea w N) P := by
    have hInt := hError.add (integrable_const (1 : ℝ))
    change Integrable (fun w => cumulativeError N w + 1) P at hInt
    simpa only [cumulativeError, sub_add_cancel] using hInt
  have hBias : (∫ w, cumulativeError N w ∂P) =
      (∫ w, 2 * Real.pi * N * cumulativeArea w N ∂P) - 1 := by
    unfold cumulativeError
    rw [integral_sub hScale (integrable_const _)]
    simp
  have hE : 1 / (2 * (N : ℝ)) - D / (N : ℝ) ^ 2 ≤ (∫ w, cumulativeError N w ∂P) := by
    rw [hBias]
    linarith only [(abs_le.mp (hData N hN)).1]
  calc
    _ ≤ ENNReal.ofReal |∫ w, cumulativeError N w ∂P| :=
      ENNReal.ofReal_le_ofReal (hE.trans (le_abs_self _))
    _ = ‖∫ w, cumulativeError N w ∂P‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
    _ ≤ eLpNorm (cumulativeError N) 1 P := by
      rw [eLpNorm_one_eq_lintegral_enorm hError.aestronglyMeasurable]
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ eLpNorm (cumulativeError N) (ENNReal.ofReal p) P :=
      eLpNorm_le_eLpNorm_of_exponent_le (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp)

/-- Corollary 1.5 for the chord-closed motion and loop, using their actual level means. -/
theorem cumulativeAsymptotics_of_rates_and_means (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hLoopRate : HasSectorRate (bridgeLaw μ 1 0 0) (areaError .chord 1))
    (hMotionRate : HasSectorRate μ (areaError .chord 1))
    (hMotionMean : ∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      |(∫ w, 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .chord w n ∂μ) - 1|
        ≤ C / (n : ℝ) ^ 2)
    (hLoopMean : ∀ n : ℤ, 3 ≤ n.natAbs →
      (∫ w, sectorArea .chord w n ∂bridgeLaw μ 1 0 0) =
        1 / (2 * Real.pi * (n : ℝ) ^ 2)) :
    ∀ (loop : Bool), let P := if loop then bridgeLaw μ 1 0 0 else μ
    (∀ p : ℝ, 0 < p → ∃ C > 0, ∀ N : ℕ, 3 ≤ N →
      MemLp (cumulativeError N) (ENNReal.ofReal p) P ∧
      eLpNorm (cumulativeError N) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * sectorRate N)) ∧
    (∀ᵐ w ∂P, ∃ C > 0, ∃ M ≥ 3, ∀ N : ℕ, M ≤ N →
      |cumulativeError N w| ≤ C * sectorRate N) ∧
    (∃ C > 0, ∀ N : ℕ, 3 ≤ N →
      |(∫ w, 2 * Real.pi * N * cumulativeArea w N ∂P) -
        (1 + 1 / (2 * (N : ℝ)))| ≤ C / (N : ℝ) ^ 2) ∧
    (∀ p : ℝ, 1 ≤ p → ∃ C > 0, ∀ N : ℕ, 3 ≤ N →
      ENNReal.ofReal (1 / (2 * (N : ℝ)) - C / (N : ℝ) ^ 2) ≤
        eLpNorm (cumulativeError N) (ENNReal.ofReal p) P) := by
  intro loop P
  letI : IsProbabilityMeasure μ := hμ.probability
  letI : IsProbabilityMeasure P := by
    cases loop
    · exact hμ.probability
    · change IsProbabilityMeasure (Measure.map (bridgePath 1 0 0) μ)
      exact (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2
        inferInstance
  have hRate : HasSectorRate P (areaError .chord 1) := by
    cases loop
    · exact hMotionRate
    · exact hLoopRate
  have hUpper := cumulativeRate_of_singleLevel hRate
  have hL1 (N : ℕ) (hN : 3 ≤ N) : Integrable (cumulativeError N) P := by
    obtain ⟨K, hK, hBound⟩ := hUpper.1 1 zero_lt_one
    apply memLp_one_iff_integrable.mp
    simpa only [ENNReal.ofReal_one] using (hBound N hN).1
  obtain ⟨C, hC, hMotion⟩ := hMotionMean
  have hMean (k : ℕ) (hk : 3 ≤ k) :
      |2 * Real.pi * (∫ w, sectorArea .chord w (k : ℤ) ∂P) - 1 / (k : ℝ) ^ 2| ≤
        C / (k : ℝ) ^ 4 := by
    have hk₀ : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hkZ : 3 ≤ (k : ℤ).natAbs := by simpa using hk
    cases loop
    · change |2 * Real.pi * (∫ w, sectorArea .chord w (k : ℤ) ∂μ) - 1 / (k : ℝ) ^ 2|
        ≤ C / (k : ℝ) ^ 4
      have h := hMotion (k : ℤ) hkZ
      simp only [integral_const_mul, Int.cast_natCast] at h
      rw [show 2 * Real.pi * (∫ w, sectorArea .chord w (k : ℤ) ∂μ) - 1 / (k : ℝ) ^ 2 =
          ((2 * Real.pi * (k : ℝ) ^ 2) * (∫ w, sectorArea .chord w (k : ℤ) ∂μ) - 1) /
            (k : ℝ) ^ 2 by field_simp [hk₀] <;> ring,
        abs_div, abs_of_nonneg (sq_nonneg (k : ℝ))]
      calc
        _ ≤ (C / (k : ℝ) ^ 2) / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right h (sq_nonneg _)
        _ = _ := by field_simp [hk₀] <;> ring
    · change |2 * Real.pi * (∫ w, sectorArea .chord w (k : ℤ) ∂bridgeLaw μ 1 0 0) -
        1 / (k : ℝ) ^ 2| ≤ C / (k : ℝ) ^ 4
      rw [hLoopMean (k : ℤ) hkZ, Int.cast_natCast,
        show 2 * Real.pi * (1 / (2 * Real.pi * (k : ℝ) ^ 2)) - 1 / (k : ℝ) ^ 2 = 0 by
          field_simp [Real.pi_ne_zero, hk₀] <;> ring, abs_zero]
      positivity
  exact ⟨hUpper.1, hUpper.2, cumulativeMeanLower_of_rate_and_level_means hRate hL1 C hC.le hMean⟩

#print axioms cumulativeMeanLower_of_rate_and_level_means
#print axioms cumulativeAsymptotics_of_rates_and_means

end BrownianWinding
