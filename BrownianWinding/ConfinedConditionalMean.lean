import BrownianWinding.ConfinedMeanMassDefect
import BrownianWinding.ConfinedAreaBounds
import BrownianWinding.ConfinedMeanIntegrated
import Mathlib.Tactic.FieldSimp

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- An exit probability strictly below one gives positive conditioning mass. -/
theorem confinement_mass_ne_zero (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (κ : ℝ) (z : Vertices n) (i : Fin (meshSize n)) {η : ℝ} (hη : η < 1)
    (hExit : meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) :
    meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0 := by
  let L := meshBridgeLaw μ z i
  let D := staysIn (confinementDisk κ z i)
  letI : IsProbabilityMeasure L := probability_meshBridgeLaw μ hμ z i
  have hD : MeasurableSet D := measurableSet_staysIn_ball _ _
  intro hNull
  have hCompl := measure_add_measure_compl (μ := L) hD
  change L D = 0 at hNull
  rw [hNull, zero_add, measure_univ] at hCompl
  have hSmall : ENNReal.ofReal η < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).2 hη
  change L Dᶜ ≤ ENNReal.ofReal η at hExit
  rw [hCompl] at hExit
  exact (not_le_of_gt hSmall) hExit

/-- Proposition 6.1 with a fixed lower bound on the range parameter, independent of `B`. -/
theorem confinedConditionalMean_uniformRange (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (B : ℝ) (hB : 0 < B) (κ : ℝ) (hκ : 2048 ≤ κ) :
    ∃ C > 0, ∀ (k : ℤ), 3 ≤ k.natAbs → ∀ z : Vertices k.natAbs,
      GoodMesh κ B z → ∀ c : Convention,
        |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k - 1| ≤
          C * sectorRate k.natAbs := by
  have hκ₀ : 0 < κ := by linarith
  obtain ⟨C, hC, N, hN, hMass⟩ := confinedCoefficientMassEstimates μ hμ κ B hκ₀ hB
  obtain ⟨D, hD, hDefect⟩ := confinedCoefficient_normalized_mass_defect
  let U := 4 * Real.pi * κ * Real.log (N : ℝ)
  let J := 2 * Real.pi * (N : ℝ) ^ 2 * U + 1
  let Csmall := (N : ℝ) * J
  let Clarge := C * (1 + 128 * κ + C) + 128 + 2 * Real.pi * D * C
  have hLogN : 0 < Real.log (N : ℝ) := by linarith only [log_three_le_nat_log hN]
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hSmall : 0 < Csmall := by dsimp [Csmall]; positivity
  have hLarge : 0 < Clarge := by dsimp [Clarge]; positivity
  refine ⟨max Csmall Clarge, hSmall.trans_le (le_max_left _ _), ?_⟩
  intro k hk z hz c
  let n := k.natAbs
  let b := sectorRate n
  let η := 128 * Real.exp (-(meshRange κ n) ^ 2 / 128)
  have hb : 0 ≤ b := (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ)).trans (one_div_le_sectorRate hk)
  have hsquare : (k : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    rw [show (n : ℝ) = |(k : ℝ)| by simp only [n, Nat.cast_natAbs, Int.cast_abs], sq_abs]
  have ⟨hη₀, hη₁, hηRate, hηWeighted⟩ := confinedMean_exit_scale hκ hk
  have hExit (i : Fin (meshSize n)) :
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η :=
    meshBridgeExit_le_128 μ hμ hz i
  have hPos (i : Fin (meshSize n)) : meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0 :=
    confinement_mass_ne_zero μ hμ κ z i hη₁ (hExit i)
  by_cases hn : N ≤ n
  · let α := (volume (polygonTube z)).toReal
    let A := 2 * Real.pi * (∫ y in (polygonTube z)ᶜ, activeCoefficient κ z y)
    have hEst := hMass k hn z hz η hη₀ hExit hPos
    have hTubeRate := confinedTubeRates_le_sectorRate hk
    have hα : (k : ℝ) ^ 2 * α ≤ C * b :=
      hEst.2.2.1.trans (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hTubeRate.1 hC.le)
    have hTube : (meshSize n : ℝ) * α * (1 + logPlus (Real.pi * meshStep n / α)) ≤ C * b :=
      hEst.2.2.2.trans (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hTubeRate.2 hC.le)
    have hηWeighted' : (k : ℝ) ^ 2 * meshRange κ n ^ 2 * η ≤ (128 * κ) * b := by
      rw [hsquare]
      exact hηWeighted
    have hApprox : |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k - A| ≤
        (C * (1 + 128 * κ + C)) * b := by
      refine (hEst.1 c).trans ?_
      calc
        _ ≤ C * (b + (128 * κ) * b + C * b) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hηWeighted') hα) hC.le
        _ = _ := by ring
    have hMissing : |A - 1| ≤ (128 + 2 * Real.pi * D * C) * b := by
      refine (hDefect hμ hk κ z hη₀ hExit).trans ?_
      calc
        _ ≤ 128 * b + 2 * Real.pi * D * (C * b) :=
          add_le_add hηRate (mul_le_mul_of_nonneg_left hTube (by positivity))
        _ = _ := by ring
    have hRate : |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k - 1| ≤ Clarge * b := by
      refine (abs_sub_le _ A 1).trans ((add_le_add hApprox hMissing).trans_eq ?_)
      dsimp [Clarge]
      ring
    exact hRate.trans (mul_le_mul_of_nonneg_right (le_max_right Csmall Clarge) hb)
  · have hnN : n < N := lt_of_not_ge hn
    have hcast : (n : ℝ) ≤ N := by exact_mod_cast hnN.le
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hLog : Real.log (n : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hn₀ hcast
    have hArea := confinedAreaMean_le_range_ball μ hμ hk hκ₀.le hz hPos c
    have hAreaU : confinedAreaMean μ κ z c k ≤ U := hArea.2.trans (by
      dsimp [U]
      exact mul_le_mul_of_nonneg_left hLog (by positivity))
    have hSq : (k : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [hsquare]
      exact pow_le_pow_left₀ hn₀.le hcast 2
    have hMeanBound : 2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k ≤
        2 * Real.pi * (N : ℝ) ^ 2 * U :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSq (by positivity)) hAreaU hArea.1 (by positivity)
    have hAbs : |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k - 1| ≤ J := by
      rw [abs_le]
      dsimp [J]
      have hTerm : 0 ≤ 2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k :=
        mul_nonneg (by positivity) hArea.1
      have hJ₀ : 0 ≤ 2 * Real.pi * (N : ℝ) ^ 2 * U := by positivity
      constructor <;> linarith only [hMeanBound, hTerm, hJ₀]
    have hRate : 1 / (N : ℝ) ≤ b :=
      (one_div_le_one_div_of_le hn₀ hcast).trans (one_div_le_sectorRate hk)
    have hJRate : J ≤ Csmall * b := by
      calc
        J = Csmall * (1 / (N : ℝ)) := by dsimp [Csmall]; field_simp [hN₀.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hRate hSmall.le
    exact hAbs.trans (hJRate.trans (mul_le_mul_of_nonneg_right (le_max_left Csmall Clarge) hb))

end BrownianWinding
