import BrownianWinding.SectorRateCore
import BrownianWinding.MomentSplit

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal

/-- The analytic and almost-sure conclusions of Sections 7 and 8 follow
from arbitrary polynomial tails at rate b and the coarse moment control.
The hypotheses are the two stochastic estimates to be proved for the
actual sector errors. -/
theorem hasSectorRate_of_tail_and_moment (μ : Measure PlanarPath) [IsProbabilityMeasure μ]
    (X : ℤ → PlanarPath → ℝ) (hX : ∀ n, Measurable (X n))
    (hTail : ∀ β : ℝ, 0 < β → ∃ K > 0, ∃ J > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      μ {w | K * sectorRate n.natAbs < |X n w|} ≤
        ENNReal.ofReal (J * (n.natAbs : ℝ) ^ (-β)))
    (hMoment : ∀ p : ℝ, 0 < p → ∃ M > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      MemLp (fun w => |X n w| ^ p) 2 μ ∧
        (∫ w, |X n w| ^ (2 * p) ∂μ) ^ (1 / 2 : ℝ) ≤ M * (n.natAbs : ℝ) ^ (2 * p)) :
    HasSectorRate μ X := by
  constructor
  · intro p hp
    let β := 6 * p + 1
    have hβ : 0 < β := by dsimp [β]; positivity
    obtain ⟨K, hK, J, hJ, hPoly⟩ := hTail β hβ
    obtain ⟨M, hM, hCoarse⟩ := hMoment p hp
    let A := K ^ p + M * J ^ (1 / 2 : ℝ)
    have hA : 0 < A := by dsimp [A]; positivity
    refine ⟨A ^ p⁻¹, by positivity, ?_⟩
    intro n hn
    have hnr : 3 ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
    obtain ⟨hTwo, hBound⟩ := hCoarse n hn
    have hbad : μ.real {w | K * sectorRate n.natAbs < |X n w|} ≤
        J * (n.natAbs : ℝ) ^ (-β) := by
      have h := ENNReal.toReal_mono (by simp : ENNReal.ofReal (J *
        (n.natAbs : ℝ) ^ (-β)) ≠ ∞) (hPoly n hn)
      rw [ENNReal.toReal_ofReal (by positivity :
        0 ≤ J * (n.natAbs : ℝ) ^ (-β))] at h
      exact h
    have hMoment_p :
        (∫ w, |X n w| ^ p ∂μ) ≤ A * sectorRate n.natAbs ^ p :=
      integral_abs_rpow_le_windingRate_of_tail μ (hX n) hnr hp (by dsimp [β]; linarith)
        hK.le hM.le hJ.le hTwo hBound hbad
    have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
    have hpT : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
    have hMp : MemLp (X n) (ENNReal.ofReal p) μ := by
      apply (integrable_norm_rpow_iff (hX n).aestronglyMeasurable hp0 hpT).mp
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using hTwo.integrable (by norm_num)
    refine ⟨hMp, ?_⟩
    rw [hMp.eLpNorm_eq_integral_rpow_norm hp0 hpT, ENNReal.toReal_ofReal hp.le]
    simp only [Real.norm_eq_abs]
    apply ENNReal.ofReal_le_ofReal
    have hb : 0 ≤ sectorRate n.natAbs :=
      div_nonneg (pow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
    have hP := Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hMoment_p
      (inv_nonneg.2 hp.le)
    refine hP.trans_eq ?_
    rw [Real.mul_rpow hA.le (Real.rpow_nonneg hb _), ← Real.rpow_mul hb,
      mul_inv_cancel₀ hp.ne', Real.rpow_one]
  · obtain ⟨K, hK, J, _, hPoly⟩ := hTail 2 (by norm_num)
    apply almostSureSectorBound_of_inverseSquareTail μ X hK (K := J)
    intro n hn
    have h := hPoly n hn
    simpa [Real.rpow_neg (Nat.cast_nonneg n.natAbs), Real.rpow_two, div_eq_mul_inv] using h

end BrownianWinding
