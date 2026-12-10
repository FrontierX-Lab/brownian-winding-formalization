import BrownianWinding.SectorRateCore
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalitiesPow

namespace BrownianWinding

open Filter MeasureTheory
open scoped Topology

/-- The explicit paper rate tends to zero. -/
theorem sectorRate_tendsto_zero : Tendsto sectorRate atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (13 : ℝ)
    (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => Real.log x ^ (13 : ℕ) / x) atTop (𝓝 0) := by
    simpa only [Real.rpow_one, ← Real.rpow_natCast, Nat.cast_ofNat] using h
  exact h'.comp (tendsto_natCast_atTop_atTop (R := ℝ))

theorem tendsto_sectorRate_natAbs_zero :
    Tendsto (fun n : ℤ => sectorRate n.natAbs) highLevels (𝓝 0) :=
  sectorRate_tendsto_zero.comp tendsto_comap

/-- Eventual bounds by the paper rate imply convergence along signed levels. -/
theorem ae_tendsto_zero_of_hasSectorRate {μ : Measure PlanarPath} (X : ℤ → PlanarPath → ℝ)
    (hX : HasSectorRate μ X) : ∀ᵐ w ∂μ, Tendsto (fun n => X n w) highLevels (𝓝 0) := by
  filter_upwards [hX.2] with w hw
  obtain ⟨C, _, N, _, hRate⟩ := hw
  have hAbs : Tendsto (fun n => |X n w|) highLevels (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      (by simpa using tendsto_sectorRate_natAbs_zero.const_mul C)
    have hN : ∀ᶠ n : ℤ in highLevels, N ≤ n.natAbs :=
      (tendsto_comap : Tendsto Int.natAbs highLevels atTop).eventually (eventually_ge_atTop N)
    exact hN.mono hRate
  exact (tendsto_zero_iff_norm_tendsto_zero).2 (by simpa only [Real.norm_eq_abs] using hAbs)

/-- The power map has its expected Hölder modulus for exponents in [0,1]. -/
theorem abs_rpow_sub_rpow_le_rpow_abs_sub {x y p : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    |x ^ p - y ^ p| ≤ |x - y| ^ p := by
  rcases le_total y x with h | h
  · have hxy : y ^ p ≤ x ^ p := Real.rpow_le_rpow hy h hp
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr h)]
    have hSum := Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hy hp hp₁
    rw [sub_add_cancel] at hSum
    linarith
  · have hxy : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx h hp
    rw [abs_sub_comm (x ^ p) (y ^ p), abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr h)]
    have hSum := Real.rpow_add_le_add_rpow (sub_nonneg.mpr h) hx hp hp₁
    rw [sub_add_cancel] at hSum
    linarith

#print axioms sectorRate_tendsto_zero
#print axioms ae_tendsto_zero_of_hasSectorRate
#print axioms abs_rpow_sub_rpow_le_rpow_abs_sub

end BrownianWinding
