import BrownianWinding.MomentConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open Filter MeasureTheory
open scoped Topology ENNReal

private noncomputable def normalizedChordArea (n : ℤ) (w : PlanarPath) : ℝ :=
  2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .chord w n

private theorem normalizedChordArea_nonneg (n : ℤ) (w : PlanarPath) :
    0 ≤ normalizedChordArea n w :=
  mul_nonneg (by positivity) ENNReal.toReal_nonneg

private theorem normalizedChordArea_rpow (p : ℝ) (n : ℤ) (w : PlanarPath) :
    normalizedChordArea n w ^ p =
      (2 * Real.pi) ^ p * ((n.natAbs : ℝ) ^ (2 * p) * sectorArea .chord w n ^ p) := by
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by simp only [Nat.cast_natAbs, Int.cast_abs]
  have hSq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by rw [hn, sq_abs]
  have hA : 0 ≤ sectorArea .chord w n := ENNReal.toReal_nonneg
  have hK : 0 ≤ 2 * Real.pi := by positivity
  unfold normalizedChordArea
  rw [hSq, Real.mul_rpow (mul_nonneg hK (sq_nonneg _)) hA,
    Real.mul_rpow hK (sq_nonneg _), ← Real.rpow_two (n.natAbs : ℝ),
    ← Real.rpow_mul (Nat.cast_nonneg n.natAbs), mul_assoc]

private theorem eventual_highLevels_ge_three : ∀ᶠ n : ℤ in highLevels, 3 ≤ n.natAbs :=
  (tendsto_comap : Tendsto Int.natAbs highLevels atTop).eventually (eventually_ge_atTop 3)

private theorem sectorRate_nonneg_high {n : ℕ} (hn : 3 ≤ n) : 0 ≤ sectorRate n := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  unfold sectorRate
  exact div_nonneg (pow_nonneg (Real.log_nonneg hn') _) (Nat.cast_nonneg n)

/-- The moment convergence part of Corollary 1.3 only uses the centered rate,
positivity of the sector areas, and the probability mass of the law. -/
theorem chordSectorMomentLimit_of_rate (P : Measure PlanarPath) [IsProbabilityMeasure P]
    (hRate : HasSectorRate P (areaError .chord 1)) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℤ => (n.natAbs : ℝ) ^ (2 * p) *
      ∫ w, (sectorArea .chord w n) ^ p ∂P) highLevels (𝓝 ((2 * Real.pi) ^ (-p))) := by
  obtain ⟨C, hC, hBound⟩ := hRate.1 p hp
  have hR : Tendsto (fun n : ℤ => C * sectorRate n.natAbs) highLevels (𝓝 0) := by
    simpa only [mul_zero] using tendsto_sectorRate_natAbs_zero.const_mul C
  have hEvent : ∀ᶠ n : ℤ in highLevels,
      MemLp (fun w => normalizedChordArea n w - 1) (ENNReal.ofReal p) P ∧
        0 ≤ C * sectorRate n.natAbs ∧
        eLpNorm (fun w => normalizedChordArea n w - 1) (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * sectorRate n.natAbs) := by
    filter_upwards [eventual_highLevels_ge_three] with n hn
    obtain ⟨hMem, hNorm⟩ := hBound n hn
    exact ⟨hMem, mul_nonneg hC.le (sectorRate_nonneg_high hn), hNorm⟩
  have hMoment := tendsto_integral_rpow_one_of_centered_eLpNorm (μ := P) highLevels
    normalizedChordArea normalizedChordArea_nonneg hp hR hEvent
  have hK : 0 < 2 * Real.pi := by positivity
  have hScale (n : ℤ) :
      (∫ w, normalizedChordArea n w ^ p ∂P) =
        (2 * Real.pi) ^ p * ((n.natAbs : ℝ) ^ (2 * p) * ∫ w, sectorArea .chord w n ^ p ∂P) := by
    calc
      _ = ∫ w, (2 * Real.pi) ^ p *
          ((n.natAbs : ℝ) ^ (2 * p) * sectorArea .chord w n ^ p) ∂P :=
        integral_congr_ae <| Eventually.of_forall (normalizedChordArea_rpow p n)
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  have hScaled := hMoment.const_mul ((2 * Real.pi) ^ (-p))
  simp only [mul_one] at hScaled
  apply hScaled.congr
  intro n
  rw [hScale n, Real.rpow_neg hK.le, ← mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hK p).ne', one_mul]

/-- The nonnegative second-moment error equals the centered second moment
times (1/(4π²)), provided the exact loop mean is supplied. -/
theorem chordSectorSecondMoment_of_rate_and_mean (P : Measure PlanarPath) [IsProbabilityMeasure P]
    (hRate : HasSectorRate P (areaError .chord 1))
    (hMean : ∀ n : ℤ, 3 ≤ n.natAbs →
      (∫ w, sectorArea .chord w n ∂P) = 1 / (2 * Real.pi * (n : ℝ) ^ 2)) :
    ∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      let r := (n : ℝ) ^ 4 * (∫ w, (sectorArea .chord w n) ^ 2 ∂P) -
        1 / (4 * Real.pi ^ 2)
      0 ≤ r ∧ r ≤ C * sectorRate n.natAbs ^ 2 := by
  obtain ⟨C, hC, hBound⟩ := hRate.1 2 (by norm_num)
  refine ⟨C ^ 2 / (4 * Real.pi ^ 2), by positivity, ?_⟩
  intro n hn
  obtain ⟨hXofReal, hNorm⟩ := hBound n hn
  have hX : MemLp (areaError .chord 1 n) 2 P := by
    simpa only [ENNReal.ofReal_ofNat] using hXofReal
  have hF : MemLp (normalizedChordArea n) 2 P := by
    have hEq : normalizedChordArea n = areaError .chord 1 n + (fun _ => (1 : ℝ)) := by
      funext w
      exact (sub_add_cancel (normalizedChordArea n w) 1).symm
    rw [hEq]
    exact hX.add (memLp_const (1 : ℝ))
  have hnInt : n ≠ 0 := by
    intro h
    subst n
    norm_num at hn
  have hnReal : (n : ℝ) ≠ 0 := by exact_mod_cast hnInt
  have hPosFactor : 0 < 2 * Real.pi * (n : ℝ) ^ 2 :=
    mul_pos (mul_pos (by norm_num) Real.pi_pos) (sq_pos_of_ne_zero hnReal)
  have hFMean : (∫ w, normalizedChordArea n w ∂P) = 1 := by
    simp only [normalizedChordArea, integral_const_mul, hMean n hn, one_div,
      mul_inv_cancel₀ hPosFactor.ne']
  have hVar :
      (∫ w, normalizedChordArea n w ^ 2 ∂P) - 1 = ∫ w, (areaError .chord 1 n w) ^ 2 ∂P :=
    integral_sq_sub_one_of_integral_one hF hFMean
  have hSquare : (∫ w, normalizedChordArea n w ^ 2 ∂P) =
      4 * Real.pi ^ 2 * (n : ℝ) ^ 4 * (∫ w, sectorArea .chord w n ^ 2 ∂P) := by
    calc
      _ = ∫ w, (4 * Real.pi ^ 2 * (n : ℝ) ^ 4) * sectorArea .chord w n ^ 2 ∂P :=
        integral_congr_ae <| Eventually.of_forall fun w => by unfold normalizedChordArea; ring
      _ = _ := integral_const_mul _ _
  have hRemainder :
      (n : ℝ) ^ 4 * (∫ w, sectorArea .chord w n ^ 2 ∂P) - 1 / (4 * Real.pi ^ 2) =
      (∫ w, (areaError .chord 1 n w) ^ 2 ∂P) / (4 * Real.pi ^ 2) := by
    rw [← hVar, hSquare]
    field_simp [Real.pi_pos.ne'] <;> ring
  have hB : 0 ≤ C * sectorRate n.natAbs :=
    mul_nonneg hC.le (sectorRate_nonneg_high hn)
  have hNorm' : (eLpNorm (areaError .chord 1 n) 2 P).toReal ≤ C * sectorRate n.natAbs := by
    simpa only [ENNReal.ofReal_ofNat, ENNReal.toReal_ofReal hB] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
  have hPow := integral_abs_rpow_eq_eLpNorm_real_rpow (p := 2) (by norm_num) hXofReal
  simp only [Real.rpow_two, sq_abs, ENNReal.ofReal_ofNat] at hPow
  have hMoment : (∫ w, (areaError .chord 1 n w) ^ 2 ∂P) ≤ (C * sectorRate n.natAbs) ^ 2 := by
    rw [hPow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hNorm' 2
  dsimp only
  rw [hRemainder]
  constructor
  · exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · calc
      _ ≤ (C * sectorRate n.natAbs) ^ 2 / (4 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_right hMoment (by positivity)
      _ = _ := by ring

/-- Assemble Corollary 1.3 from Theorem 1.1 for the loop and its exact mean. -/
theorem loopSectorMoments_of_rate_and_mean (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hRate : HasSectorRate (bridgeLaw μ 1 0 0) (areaError .chord 1))
    (hMean : ∀ n : ℤ, 3 ≤ n.natAbs →
      (∫ w, sectorArea .chord w n ∂bridgeLaw μ 1 0 0) =
        1 / (2 * Real.pi * (n : ℝ) ^ 2)) :
    let P := bridgeLaw μ 1 0 0
    (∀ p : ℝ, 0 < p → Tendsto (fun n : ℤ => (n.natAbs : ℝ) ^ (2 * p) *
      ∫ w, (sectorArea .chord w n) ^ p ∂P) highLevels (𝓝 ((2 * Real.pi) ^ (-p)))) ∧
    (∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      let r := (n : ℝ) ^ 4 * (∫ w, (sectorArea .chord w n) ^ 2 ∂P) -
        1 / (4 * Real.pi ^ 2)
      0 ≤ r ∧ r ≤ C * sectorRate n.natAbs ^ 2) := by
  letI : IsProbabilityMeasure μ := hμ.probability
  letI : IsProbabilityMeasure (bridgeLaw μ 1 0 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2 inferInstance
  exact ⟨fun _ hp => chordSectorMomentLimit_of_rate _ hRate hp,
    chordSectorSecondMoment_of_rate_and_mean _ hRate hMean⟩

end BrownianWinding
