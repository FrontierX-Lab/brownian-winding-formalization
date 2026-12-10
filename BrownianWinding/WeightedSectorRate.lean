import BrownianWinding.WeightedSectorError
import BrownianWinding.WeightedSectorMeasureFacts
import BrownianWinding.MeshTailBounds
import BrownianWinding.RateReduction
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Set
open scoped ENNReal NNReal

/-- The exact coarse moment bound (7.3) used for the weighted moment split. -/
def WeightedCoarseAreaMomentInput (μ : Measure PlanarPath) : Prop :=
  ∀ p > 0, ∃ C > 0, ∀ (loop : Bool) (c : Convention) (k : ℤ), 2 ≤ k.natAbs →
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    MemLp (areaError c 1 k) (ENNReal.ofReal (2 * p)) P ∧
      eLpNorm (areaError c 1 k) (ENNReal.ofReal (2 * p)) P ≤
        ENNReal.ofReal (C * (k : ℝ) ^ 2)

private theorem weightedSectorError_abs_le {c : Convention} {w : PlanarPath}
    (f : ℂ →ᵇ ℝ) {n : ℤ} (hn : 2 ≤ n.natAbs) :
    |weightedSectorError c 1 f n w| ≤ ‖f‖ * (|areaError c 1 n w| + 2) := by
  obtain ⟨hS, hMass⟩ := sectorMeasure_mass c w n hn
  letI : IsFiniteMeasure (sectorMeasure c w n) := hS
  letI : IsFiniteMeasure (occupationMeasure 1 w) := by
    constructor
    simp [occupationMeasure_mass]
  have boundM (ν : Measure ℂ) [IsFiniteMeasure ν] :
      |(∫ x, f x ∂ν)| ≤ ‖f‖ * ν.real univ := by
    simpa only [Real.norm_eq_abs, mul_comm] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := (f : ℂ → ℝ)) (C := ‖f‖) (ae_of_all _ fun x => f.norm_coe_le_norm x)
  have hT : (occupationMeasure 1 w).real univ = 1 := by simp [measureReal_def, occupationMeasure_mass]
  unfold weightedSectorError
  calc
    _ ≤ |(∫ x, f x ∂sectorMeasure c w n)| + |(∫ x, f x ∂occupationMeasure 1 w)| := abs_sub _ _
    _ ≤ ‖f‖ * ((sectorMeasure c w n).real univ + 1) := by
      simpa only [hT, mul_add] using add_le_add (boundM (sectorMeasure c w n)) (boundM (occupationMeasure 1 w))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [hMass]
      have hLe := le_abs_self (areaError c 1 n w)
      unfold areaError at hLe ⊢
      linarith only [hLe]

private theorem weightedSector_coarseLp (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hMoment : WeightedCoarseAreaMomentInput μ)
    (c : Convention) (loop : Bool) (f : ℂ →ᵇ ℝ) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    ∀ (p : ℝ), 0 < p → ∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      MemLp (weightedSectorError c 1 f n) (ENNReal.ofReal (2 * p)) P ∧
      eLpNorm (weightedSectorError c 1 f n) (ENNReal.ofReal (2 * p)) P ≤
        ENNReal.ofReal (C * (n : ℝ) ^ 2) := by
  letI := hμ.probability
  let P := if loop then bridgeLaw μ 1 0 0 else μ
  haveI : IsProbabilityMeasure P := by
    cases loop
    · exact hμ.probability
    · exact (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2 inferInstance
  dsimp only
  intro p hp
  let q := max p 1
  have hq : 0 < q := by dsimp [q]; exact zero_lt_one.trans_le (le_max_right _ _)
  have hq' : 1 ≤ ENNReal.ofReal (2 * q) := by
    have : (1 : ℝ) ≤ 2 * q := by linarith [show 1 ≤ q from le_max_right _ _]
    simpa using ENNReal.ofReal_le_ofReal this
  have hpq : ENNReal.ofReal (2 * p) ≤ ENNReal.ofReal (2 * q) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  obtain ⟨C, hC, hArea⟩ := hMoment q hq
  refine ⟨(‖f‖ + 1) * (C + 2), by positivity, ?_⟩
  intro n hn
  obtain ⟨hA, hAN⟩ := hArea loop c n (by omega)
  let g (w : PlanarPath) := ‖f‖ * (|areaError c 1 n w| + 2)
  have hMeas := (measurable_weightedSectorError c 1 f n).aestronglyMeasurable (μ := P)
  have hg : MemLp g (ENNReal.ofReal (2 * q)) P := by
    have hN := hA.norm.add (memLp_const (2 : ℝ))
    simpa only [Real.norm_eq_abs, Pi.add_apply, g] using hN.const_mul ‖f‖
  have hPoint : ∀ᵐ w ∂P, ‖weightedSectorError c 1 f n w‖ ≤ g w :=
    ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs] using weightedSectorError_abs_le f (by omega : 2 ≤ n.natAbs))
  have hNG : eLpNorm (weightedSectorError c 1 f n) (ENNReal.ofReal (2 * q)) P ≤
      eLpNorm g (ENNReal.ofReal (2 * q)) P := eLpNorm_mono_ae_real hMeas hPoint
  refine ⟨(hg.mono' hMeas hPoint).mono_exponent hpq,
    (eLpNorm_le_eLpNorm_of_exponent_le hpq).trans (hNG.trans ?_)⟩
  have h₂ : eLpNorm (fun _ : PlanarPath => (2 : ℝ)) (ENNReal.ofReal (2 * q)) P = ENNReal.ofReal 2 := by
    rw [eLpNorm_const' 2 (ENNReal.ofReal_pos.2 (show 0 < 2 * q by positivity)).ne' ENNReal.ofReal_ne_top,
      measure_univ, ENNReal.one_rpow, mul_one, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num)]
  have hN : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hN' : (3 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
    rw [← sq_abs]
    simp only [Nat.cast_natAbs, Int.cast_abs] at hN'
    nlinarith only [hN', mul_nonneg (abs_nonneg (n : ℝ)) (sub_nonneg.mpr hN')]
  calc
    _ ≤ ‖(‖f‖ : ℝ)‖ₑ * eLpNorm ((fun w => |areaError c 1 n w|) + fun _ => 2) (ENNReal.ofReal (2 * q)) P :=
      eLpNorm_const_smul_le
    _ ≤ ‖(‖f‖ : ℝ)‖ₑ * (ENNReal.ofReal (C * (n : ℝ) ^ 2) + ENNReal.ofReal 2) := by
      gcongr
      refine (eLpNorm_add_le hq').trans ?_
      rw [h₂]
      have hAbs : eLpNorm (fun w => |areaError c 1 n w|) (ENNReal.ofReal (2 * q)) P ≤
          ENNReal.ofReal (C * (n : ℝ) ^ 2) := by
        have hNormEq := eLpNorm_norm (p := ENNReal.ofReal (2 * q)) (μ := P)
          (areaError c 1 n) hA.aestronglyMeasurable
        simpa only [Real.norm_eq_abs] using hNormEq.le.trans hAN
      exact add_le_add hAbs le_rfl
    _ ≤ _ := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_mul (norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ‖f‖ * ((C + 2) * (n : ℝ) ^ 2) := by gcongr; nlinarith only [hN]
        _ ≤ (‖f‖ + 1) * ((C + 2) * (n : ℝ) ^ 2) := by gcongr; linarith
        _ = _ := by ring

/-- The normalized weighted moment required for the standard tail reduction. -/
private theorem weightedSector_coarseMoment (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hMoment : WeightedCoarseAreaMomentInput μ)
    (c : Convention) (loop : Bool) (f : ℂ →ᵇ ℝ) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    ∀ (p : ℝ), 0 < p → ∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      MemLp (fun w => |weightedSectorError c 1 f n w| ^ p) 2 P ∧
      (∫ w, |weightedSectorError c 1 f n w| ^ (2 * p) ∂P) ^ (1 / 2 : ℝ) ≤
        C * (n.natAbs : ℝ) ^ (2 * p) := by
  intro P p hp
  obtain ⟨C, hC, h⟩ := weightedSector_coarseLp μ hμ hMoment c loop f p hp
  refine ⟨C ^ p, by positivity, ?_⟩
  intro n hn
  obtain ⟨hLp, hNorm⟩ := h n hn
  have hp2 : 0 < 2 * p := by positivity
  constructor
  · have hPow := hLp.norm_rpow_div (ENNReal.ofReal p)
    rw [← ENNReal.ofReal_div_of_pos hp, show (2 * p) / p = 2 by field_simp] at hPow
    simpa only [ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hPow
  · let A := ∫ w, |weightedSectorError c 1 f n w| ^ (2 * p) ∂P
    have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
    have hN := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
    rw [hLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp2).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp2.le, ENNReal.toReal_ofReal (mul_nonneg hC.le (sq_nonneg (n : ℝ)))] at hN
    simp only [Real.norm_eq_abs] at hN
    change (ENNReal.ofReal (A ^ (2 * p)⁻¹)).toReal ≤ C * (n : ℝ) ^ 2 at hN
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hA _)] at hN
    have hSq : (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := by simp [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    calc
      _ = (A ^ (2 * p)⁻¹) ^ p := by
        change A ^ (1 / 2 : ℝ) = _
        rw [← Real.rpow_mul hA]
        congr 1
        field_simp [hp.ne']
      _ ≤ (C * (n : ℝ) ^ 2) ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hN hp.le
      _ = _ := by rw [Real.mul_rpow hC.le (sq_nonneg _), hSq, ← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

def WeightedSectorTailInput (μ : Measure PlanarPath) : Prop :=
    ∀ (c : Convention) (loop : Bool) (f : BoundedContinuousFunction ℂ ℝ)
      (L : ℝ≥0), LipschitzWith L f → ∀ β : ℝ, 0 < β → ∃ C > 0, ∀ n : ℤ,
        3 ≤ n.natAbs →
        let P := if loop then bridgeLaw μ 1 0 0 else μ
        P {w | C * sectorRate n.natAbs < |weightedSectorError c 1 f n w|} ≤
          ENNReal.ofReal (C * (n.natAbs : ℝ) ^ (-β) +
            2 * Real.exp (-(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C))

theorem weightedSectorRate_of_originalInputs (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (hTail : WeightedSectorTailInput μ) (hMoment : WeightedCoarseAreaMomentInput μ)
    (c : Convention) (loop : Bool) (f : ℂ →ᵇ ℝ) (L : ℝ≥0) (hf : LipschitzWith L f) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    HasSectorRate P (weightedSectorError c 1 f) := by
  letI := hμ.probability
  let P := if loop then bridgeLaw μ 1 0 0 else μ
  haveI : IsProbabilityMeasure P := by
    cases loop
    · exact hμ.probability
    · exact (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2 inferInstance
  apply hasSectorRate_of_tail_and_moment P (weightedSectorError c 1 f)
    (measurable_weightedSectorError c 1 f) ?_ (weightedSector_coarseMoment μ hμ hMoment c loop f)
  intro β hβ
  obtain ⟨C, hC, hPoly⟩ := hTail c loop f L hf β hβ
  obtain ⟨D, hD, hExp⟩ := meshExponentialTail_le_rpow hC β
  refine ⟨C, hC, C + 2 * D, by positivity, ?_⟩
  intro n hn
  have hnR : 3 ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
  refine (hPoly n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  have hA := hExp (n.natAbs : ℝ) hnR
  rw [show -((n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C) =
      -(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C by ring] at hA
  nlinarith only [hA]

#print axioms weightedSectorRate_of_originalInputs

end BrownianWinding
