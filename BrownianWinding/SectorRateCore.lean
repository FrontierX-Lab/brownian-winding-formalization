import BrownianWinding.Paths
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.NormNum

namespace BrownianWinding

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

/-- Theorem 1.1's normalized area error, also at fixed duration `h`. -/
noncomputable def areaError (c : Convention) (h : ℝ) (n : ℤ) (w : PlanarPath) : ℝ :=
  2 * Real.pi * (n : ℝ) ^ 2 * sectorArea c w n - h

/-- Both conclusions of the single-level estimate. -/
def HasSectorRate (μ : Measure PlanarPath) (X : ℤ → PlanarPath → ℝ) : Prop :=
  (∀ p : ℝ, 0 < p → ∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
    MemLp (X n) (ENNReal.ofReal p) μ ∧
      eLpNorm (X n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (C * sectorRate n.natAbs)) ∧
  IsAlmostSureSectorBound μ X

/-- First Borel–Cantelli applied directly to the family of bad events indexed
by signed levels. This reduces the almost-sure part to summability. -/
theorem almostSureSectorBound_of_summable (μ : Measure PlanarPath)
    (X : ℤ → PlanarPath → ℝ) {C : ℝ} (hC : 0 < C)
    (h : (∑' n : ℤ, μ {w | 3 ≤ n.natAbs ∧ C * sectorRate n.natAbs < |X n w|}) ≠ ∞) :
    IsAlmostSureSectorBound μ X := by
  have hFinite := ae_finite_setOfPred_mem (μ := μ)
    (s := fun n : ℤ => {w | 3 ≤ n.natAbs ∧ C * sectorRate n.natAbs < |X n w|}) h
  filter_upwards [hFinite] with w hw
  obtain ⟨B, hB⟩ := (hw.image Int.natAbs).bddAbove
  refine ⟨C, hC, B + 3, by omega, fun n hn => le_of_not_gt fun hnBad => ?_⟩
  have hmem : n.natAbs ∈ Int.natAbs '' {i : ℤ | w ∈
      {v : PlanarPath | 3 ≤ i.natAbs ∧ C * sectorRate i.natAbs < |X i v|}} :=
    ⟨n, ⟨by omega, hnBad⟩, rfl⟩
  have hle := hB hmem
  omega

/-- A summable polynomial tail suffices for the almost-sure bound in
Theorems 1.1 and 1.6. -/
theorem almostSureSectorBound_of_inverseSquareTail (μ : Measure PlanarPath)
    (X : ℤ → PlanarPath → ℝ) {C K : ℝ} (hC : 0 < C)
    (h : ∀ n : ℤ, 3 ≤ n.natAbs →
      μ {w | C * sectorRate n.natAbs < |X n w|} ≤
        ENNReal.ofReal (K / (n.natAbs : ℝ) ^ 2)) :
    IsAlmostSureSectorBound μ X := by
  apply almostSureSectorBound_of_summable μ X hC
  have hnat : Summable (fun n : ℕ => K / (n : ℝ) ^ 2) := by
    simp only [div_eq_mul_inv]
    exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left K
  have hint : Summable (fun n : ℤ => K / (n.natAbs : ℝ) ^ 2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    simpa using And.intro hnat hnat
  apply ne_top_of_le_ne_top hint.tsum_ofReal_ne_top
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : 3 ≤ n.natAbs
  · simpa [hn] using h n hn
  · simp [hn]

/-- The filter of integer sectors whose absolute level tends to infinity. -/
def highLevels : Filter ℤ := comap Int.natAbs atTop

end BrownianWinding
