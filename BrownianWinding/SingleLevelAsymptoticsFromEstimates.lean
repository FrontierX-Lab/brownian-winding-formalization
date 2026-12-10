import BrownianWinding.MeshTailBounds
import BrownianWinding.MotionRate
import BrownianWinding.RateReduction

namespace BrownianWinding

open MeasureTheory
open scoped ENNReal

/-- The original-process tail (7.2) and moment (7.3) imply the three laws
and all positive moments in Theorem 1.1. -/
theorem singleLevelAsymptotics_of_estimates (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hTail : ∀ (c : Convention) (loop : Bool) (β : ℝ), 0 < β → ∃ C > 0, ∀ n : ℤ,
      3 ≤ n.natAbs →
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | C * sectorRate n.natAbs < |areaError c 1 n w|} ≤
        ENNReal.ofReal (C * (n.natAbs : ℝ) ^ (-β) +
          2 * Real.exp (-(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C)))
    (hMoment : ∀ p > 0, ∃ C > 0, ∀ (loop : Bool) (c : Convention) (k : ℤ), 2 ≤ k.natAbs →
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      MemLp (areaError c 1 k) (ENNReal.ofReal (2 * p)) P ∧
        eLpNorm (areaError c 1 k) (ENNReal.ofReal (2 * p)) P ≤
          ENNReal.ofReal (C * (k : ℝ) ^ 2)) :
    (∀ c : Convention, HasSectorRate (bridgeLaw μ 1 0 0) (areaError c 1)) ∧
    (∀ c : Convention, HasSectorRate μ (areaError c 1)) ∧
    (∀ (c : Convention) (h : ℝ), 0 < h →
      HasSectorRate (Measure.map (motionPath h) μ) (areaError c h)) := by
  have hPoly (c : Convention) (loop : Bool) :
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      ∀ β : ℝ, 0 < β → ∃ K > 0, ∃ J > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
        P {w | K * sectorRate n.natAbs < |areaError c 1 n w|} ≤
          ENNReal.ofReal (J * (n.natAbs : ℝ) ^ (-β)) := by
    intro P β hβ
    obtain ⟨C, hC, hLevel⟩ := hTail c loop β hβ
    obtain ⟨D, hD, hExp⟩ := meshExponentialTail_le_rpow hC β
    refine ⟨C, hC, C + 2 * D, by positivity, ?_⟩
    intro n hn
    refine (hLevel n hn).trans (ENNReal.ofReal_le_ofReal ?_)
    have hnr : (3 : ℝ) ≤ n.natAbs := by exact_mod_cast hn
    have he := hExp (n.natAbs : ℝ) hnr
    rw [show -((n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C) =
      -(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C by ring] at he
    nlinarith only [he]
  have hCoarse (c : Convention) (loop : Bool) :
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      ∀ p : ℝ, 0 < p → ∃ M > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
        MemLp (fun w => |areaError c 1 n w| ^ p) 2 P ∧
          (∫ w, |areaError c 1 n w| ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) ≤
            M * (n.natAbs : ℝ) ^ (2 * p) := by
    intro P p hp
    obtain ⟨C, hC, hBound⟩ := hMoment p hp
    refine ⟨C ^ p, by positivity, ?_⟩
    intro n hn
    obtain ⟨hLp, hNorm⟩ := hBound loop c n (by omega)
    have hp2 : 0 < 2 * p := by positivity
    constructor
    · have hPow := hLp.norm_rpow_div (ENNReal.ofReal p)
      rw [← ENNReal.ofReal_div_of_pos hp, show (2 * p) / p = 2 by field_simp [hp.ne']] at hPow
      simpa only [ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hPow
    · let L := ∫ w, |areaError c 1 n w| ^ (2 * p) ∂P
      have hL : 0 ≤ L := integral_nonneg fun w => Real.rpow_nonneg (abs_nonneg _) _
      have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
      rw [hLp.eLpNorm_eq_integral_rpow_norm
        (ENNReal.ofReal_pos.2 hp2).ne' ENNReal.ofReal_ne_top] at hReal
      simp only [ENNReal.toReal_ofReal hp2.le, Real.norm_eq_abs] at hReal
      change (ENNReal.ofReal (L ^ (2 * p)⁻¹)).toReal ≤
        (ENNReal.ofReal (C * (n : ℝ) ^ 2)).toReal at hReal
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hL _),
        ENNReal.toReal_ofReal (mul_nonneg hC.le (sq_nonneg _))] at hReal
      have hSq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by
        simp only [Nat.cast_natAbs, Int.cast_abs, sq_abs]
      have hExp : (2 * p)⁻¹ * p = (1 / 2 : ℝ) := by
        field_simp [hp.ne'] <;> ring
      calc
        L ^ (1 / 2 : ℝ) = (L ^ (2 * p)⁻¹) ^ p := by rw [← Real.rpow_mul hL, hExp]
        _ ≤ (C * (n : ℝ) ^ 2) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hL _) hReal hp.le
        _ = _ := by
          rw [Real.mul_rpow hC.le (sq_nonneg _), hSq, ← Real.rpow_natCast,
            ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
  letI : IsProbabilityMeasure μ := hμ.probability
  have hBridge : IsProbabilityMeasure (bridgeLaw μ 1 0 0) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2 inferInstance
  have hUnit (c : Convention) (loop : Bool) :
      HasSectorRate (if loop then bridgeLaw μ 1 0 0 else μ) (areaError c 1) := by
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    letI : IsProbabilityMeasure P := by
      cases loop
      · exact hμ.probability
      · exact hBridge
    exact hasSectorRate_of_tail_and_moment P (areaError c 1) (measurable_areaError c 1)
      (hPoly c loop) (hCoarse c loop)
  exact ⟨fun c => hUnit c true, fun c => hUnit c false,
    fun c h hh => hasSectorRate_motionPath c hh (hUnit c false)⟩

#print axioms singleLevelAsymptotics_of_estimates

end BrownianWinding
