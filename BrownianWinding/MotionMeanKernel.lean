import BrownianWinding.BridgeLaw
import BrownianWinding.BridgeReflection
import BrownianWinding.MeanEstimates
import BrownianWinding.PathContinuity
import BrownianWinding.TerminalBridgeIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

noncomputable section

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

/-- Terminal disintegration for a nonnegative measurable path functional. -/
private theorem lintegral_wiener_disintegrate_terminal {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {F : PlanarPath → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ w, F w ∂μ) = ∫⁻ z, (∫⁻ v, F v ∂bridgeLaw μ 1 0 z) ∂gaussianIncrement 1 := by
  haveI := hμ.probability
  let endpt : PlanarPath → ℂ := fun w => w 1
  let residual : PlanarPath → PlanarPath := bridgePath 1 0 0
  let ν : Measure ℂ := gaussianIncrement 1
  let ρ : Measure PlanarPath := Measure.map residual μ
  have he : Measurable endpt := ContinuousMap.measurable_eval _
  have hr : Measurable residual := measurable_pinnedResidual
  haveI : IsProbabilityMeasure ν := by
    rw [show ν = Measure.map endpt μ from (wiener_terminal_law hμ).symm]
    exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2
    inferInstance
  have hjoint : Measure.map (fun w => (endpt w, residual w)) μ = ν.prod ρ := by
    simpa only [endpt, residual, ν, ρ, wiener_terminal_law hμ] using
      (wiener_terminal_indep_pinnedResidual hμ).map_prod_eq_prod_map_map he.aemeasurable hr.aemeasurable
  have hPush : Measure.map reattachTerminal (ν.prod ρ) = μ := by
    rw [← hjoint, Measure.map_map measurable_reattachTerminal (he.prodMk hr)]
    have hid : reattachTerminal ∘ (fun w => (endpt w, residual w)) = id := by
      funext w
      simp only [Function.comp_apply, endpt, residual, id_eq, reattachTerminal_apply_pinnedResidual,
        bridgePath_at_own_terminal]
    rw [hid, Measure.map_id]
  have hmap (z : ℂ) : Measure.map (fun v => reattachTerminal (z, v)) ρ = bridgeLaw μ 1 0 z := by
    have hm : Measurable (fun v : PlanarPath => reattachTerminal (z, v)) :=
      measurable_reattachTerminal.comp (measurable_const.prodMk measurable_id)
    unfold bridgeLaw ρ
    rw [Measure.map_map hm hr]
    congr 1
    funext w
    exact reattachTerminal_apply_pinnedResidual z w
  change (∫⁻ w, F w ∂μ) = ∫⁻ z, (∫⁻ v, F v ∂bridgeLaw μ 1 0 z) ∂ν
  calc
    _ = ∫⁻ p, F (reattachTerminal p) ∂ν.prod ρ := by
      rw [← lintegral_map hF measurable_reattachTerminal, hPush]
    _ = ∫⁻ z, (∫⁻ v, F (reattachTerminal (z, v)) ∂ρ) ∂ν :=
      lintegral_prod _ (hF.comp measurable_reattachTerminal).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      have hm : Measurable (fun v : PlanarPath => reattachTerminal (z, v)) :=
        measurable_reattachTerminal.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_map hF hm, hmap z]

private def meanConvention (angular : Bool) : Convention := if angular then .angle else .chord

private def meanIndex (angular : Bool) (n : ℤ) (z y : ℂ) : ℤ :=
  if angular then n + (if 0 ≤ normalizedEndpointAngle z y then 0 else 1) else n

private def meanShift (angular : Bool) (z y : ℂ) : ℝ :=
  if angular then normalizedIncrementShift (normalizedEndpointAngle z y)
  else normalizedEndpointAngle z y

private theorem meanShift_abs_le (angular : Bool) (z y : ℂ) : |meanShift angular z y| ≤ 1 := by
  have ha := normalizedEndpointAngle_mem z y
  cases angular
  · simp only [meanShift, Bool.false_eq_true, ite_false]
    exact abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  · simp only [meanShift, ite_true]
    have hb := normalizedIncrementShift_mem ha
    rw [abs_of_nonneg hb.1]
    exact hb.2.le

private theorem meanIndex_shift_eq (angular : Bool) (n : ℤ) (z y : ℂ) :
    (meanIndex angular n z y : ℝ) + bridgePhi 0 z y / (2 * Real.pi) =
      (n : ℝ) + meanShift angular z y := by
  have hφ : bridgePhi 0 z y / (2 * Real.pi) = normalizedEndpointAngle z y := by
    simp only [bridgePhi, normalizedEndpointAngle, zero_sub]
  rw [hφ]
  cases angular
  · simp [meanIndex, meanShift]
  · by_cases h : 0 ≤ normalizedEndpointAngle z y
    · simp [meanIndex, meanShift, normalizedIncrementShift, h]
    · simp [meanIndex, meanShift, normalizedIncrementShift, h] <;> ring

private theorem meanIndex_abs {n : ℤ} (hn : 3 ≤ n.natAbs) (angular : Bool) (z y : ℂ) :
    2 ≤ (meanIndex angular n z y).natAbs ∧ |(n : ℝ)| ≤ 2 * |(meanIndex angular n z y : ℝ)| := by
  have hnZ : (3 : ℤ) ≤ |n| := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hn
  have hkZ : (2 : ℤ) ≤ |meanIndex angular n z y| := by
    cases angular
    · simp [meanIndex]
      exact le_trans (by decide : (2 : ℤ) ≤ 3) hnZ
    · simpa [meanIndex] using increment_sector_index_abs_ge_two hnZ (normalizedEndpointAngle z y)
  have hdist : |n - meanIndex angular n z y| ≤ 1 := by
    cases angular
    · simp [meanIndex]
    · by_cases h : 0 ≤ normalizedEndpointAngle z y
      · simp [meanIndex, h]
      · have hd : n - (n + 1) = (-1 : ℤ) := by omega
        simp [meanIndex, h, hd]
  have htri : |n| ≤ |n - meanIndex angular n z y| + |meanIndex angular n z y| := by
    simpa only [sub_add_cancel] using abs_add_le (n - meanIndex angular n z y) (meanIndex angular n z y)
  have hb : |n| ≤ 2 * |meanIndex angular n z y| := by omega
  constructor
  · rw [Int.abs_eq_natAbs] at hkZ
    exact_mod_cast hkZ
  · have hR : ((|n| : ℤ) : ℝ) ≤ 2 * ((|meanIndex angular n z y| : ℤ) : ℝ) := by exact_mod_cast hb
    simpa only [Int.cast_abs] using hR

private theorem meanConvention_sector_iff {w : PlanarPath} {z y : ℂ} (h0 : w 0 = 0)
    (h1 : w 1 = z) (hy : y ∉ segment ℝ 0 z) (angular : Bool) (n : ℤ) :
    y ∈ sector (meanConvention angular) w n ↔
      y ∉ pathTrace w ∧ chordClosedIndex w y = meanIndex angular n z y := by
  cases angular
  · simp [meanConvention, meanIndex, sector, closingChord, h0, h1, hy]
  · change (y ∉ pathTrace w ∧ 2 * Real.pi * (n : ℝ) ≤ angularIncrement w y ∧
      angularIncrement w y < 2 * Real.pi * ((n : ℝ) + 1)) ↔ _
    have hpi : 0 < 2 * Real.pi := by positivity
    have hquot (ht : y ∉ pathTrace w) : angularIncrement w y / (2 * Real.pi) =
        (chordClosedIndex w y : ℝ) + normalizedEndpointAngle z y := by
      rw [angularIncrement_eq_arg_add_index _ _ ht, h0, h1]
      simp only [normalizedEndpointAngle, zero_sub]
      rw [add_div, mul_div_cancel_right₀ _ hpi.ne', add_comm]
    have hselect := increment_sector_iff_index (n := n) (k := chordClosedIndex w y)
      (normalizedEndpointAngle_mem z y)
    constructor
    · rintro ⟨ht, hl, hh⟩
      have hl' : (n : ℝ) ≤ angularIncrement w y / (2 * Real.pi) :=
        (le_div_iff₀ hpi).2 (by simpa only [mul_comm] using hl)
      have hh' : angularIncrement w y / (2 * Real.pi) < (n : ℝ) + 1 :=
        (div_lt_iff₀ hpi).2 (by simpa only [mul_comm] using hh)
      rw [hquot ht] at hl' hh'
      exact ⟨ht, by simpa [meanIndex] using hselect.1 ⟨hl', hh'⟩⟩
    · rintro ⟨ht, hk⟩
      have hr := hselect.2 (by simpa [meanIndex] using hk)
      rw [← hquot ht] at hr
      exact ⟨ht, by simpa only [mul_comm] using (le_div_iff₀ hpi).1 hr.1,
        by simpa only [mul_comm] using (div_lt_iff₀ hpi).1 hr.2⟩

private def bridgeSectorAtom (μ : Measure PlanarPath) (angular : Bool) (n : ℤ) (z y : ℂ) : ℝ :=
  (bridgeLaw μ 1 0 z).real {w | y ∈ sector (meanConvention angular) w n}

private theorem bridgeSectorAtom_eq {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {z y : ℂ} (hy : y ∉ segment ℝ 0 z) (angular : Bool) (n : ℤ) :
    bridgeSectorAtom μ angular n z y = bridgeWindingMass μ 1 0 z y (meanIndex angular n z y) := by
  let k := meanIndex angular n z y
  have hp : Measurable (fun w : PlanarPath => (w, y)) := measurable_id.prodMk measurable_const
  have hS : MeasurableSet {w | y ∈ sector (meanConvention angular) w n} :=
    (measurableSet_sector_joint (meanConvention angular) n).preimage hp
  have hT : MeasurableSet {w : PlanarPath | y ∉ pathTrace w ∧ chordClosedIndex w y = k} :=
    (isClosed_pathTrace_joint.measurableSet.compl.inter
      (measurableSet_eq_fun measurable_chordClosedIndex_joint measurable_const)).preimage hp
  change ((bridgeLaw μ 1 0 z) {w | y ∈ sector (meanConvention angular) w n}).toReal =
    ((bridgeLaw μ 1 0 z) {w | y ∉ pathTrace w ∧ chordClosedIndex w y = k}).toReal
  apply congrArg ENNReal.toReal
  rw [bridgeLaw, Measure.map_apply (measurable_bridgePath _ _ _) hS,
    Measure.map_apply (measurable_bridgePath _ _ _) hT]
  apply measure_congr
  filter_upwards [hμ.startsAtZero] with w hw
  exact propext (meanConvention_sector_iff (bridgePath_zero 1 0 z w hw)
    (bridgePath_one 1 0 z w) hy angular n)

private theorem meanAtom_measurable {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (z : ℂ) (angular : Bool) (n : ℤ) :
    Measurable (bridgeSectorAtom μ angular n z) := by
  haveI := hμ.probability
  let P := bridgeLaw μ 1 0 z
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 z).aemeasurable).2 inferInstance
  have hm : MeasurableSet {p : ℂ × PlanarPath | p.1 ∈ sector (meanConvention angular) p.2 n} :=
    (measurableSet_sector_joint _ _).preimage (measurable_snd.prodMk measurable_fst)
  exact (measurable_measure_prodMk_left (ν := P) hm).ennreal_toReal

private theorem sectorVolume_measurable (angular : Bool) (n : ℤ) :
    Measurable (fun w : PlanarPath => volume (sector (meanConvention angular) w n)) :=
  measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) (measurableSet_sector_joint _ _)

private theorem lintegral_sectorVolume_eq {P : Measure PlanarPath} [SFinite P]
    (angular : Bool) (n : ℤ) :
    (∫⁻ w, volume (sector (meanConvention angular) w n) ∂P) =
      ∫⁻ y : ℂ, P {w | y ∈ sector (meanConvention angular) w n} := by
  have hm := measurableSet_sector_joint (meanConvention angular) n
  calc
    _ = (P.prod (volume : Measure ℂ)) {p | p.2 ∈ sector (meanConvention angular) p.1 n} :=
      (Measure.prod_apply hm).symm
    _ = _ := Measure.prod_apply_symm hm

private def meanWeight (z y : ℂ) : ℝ :=
  bridgeCoefficient 1 0 z y * (1 + (logPlus (1 / bridgeU 1 0 z y)) ^ 2)

private def meanPrediction (angular : Bool) (n : ℤ) (z y : ℂ) : ℝ :=
  bridgeCoefficient 1 0 z y * (1 / (n : ℝ) ^ 2 - 2 * meanShift angular z y / (n : ℝ) ^ 3)

private def meanLeading (angular : Bool) (n : ℤ) : ℝ :=
  if angular then 1 - 1 / (n : ℝ) else 1

private def meanBias (angular : Bool) (n : ℤ) : ℝ :=
  meanLeading angular n / (2 * Real.pi * (n : ℝ) ^ 2)

private theorem meanLevelAbs {n : ℤ} (hn : 3 ≤ n.natAbs) : (3 : ℝ) ≤ |(n : ℝ)| := by
  have h : (3 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
  simpa only [Nat.cast_natAbs, Int.cast_abs] using h

private theorem abs_pow_four (r : ℝ) : |r| ^ 4 = r ^ 4 := by
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ r ^ 4)]

/-- Taylor expansion of the actual conditional spatial atom at both sector conventions. -/
private theorem bridgeSectorAtom_pointwise_error :
    ∃ D : ℝ, 0 < D ∧ ∀ (μ : Measure PlanarPath), IsPlanarWienerLaw μ →
      ∀ (angular : Bool) (n : ℤ), 3 ≤ n.natAbs → ∀ (z y : ℂ), y ∉ segment ℝ 0 z →
      |bridgeSectorAtom μ angular n z y - meanPrediction angular n z y| ≤
        (D / (n : ℝ) ^ 4) * meanWeight z y := by
  obtain ⟨C, hC, hEst⟩ := bridgeWindingMass_uniform_expansion
  refine ⟨16 * C + 9, by positivity, ?_⟩
  intro μ hμ angular n hn z y hy
  let k := meanIndex angular n z y
  let r : ℝ := n
  let s := meanShift angular z y
  let c := bridgeCoefficient 1 0 z y
  let W := meanWeight z y
  have hr : 3 ≤ |r| := meanLevelAbs hn
  have hrPos : 0 < |r| := by linarith only [hr]
  have hr4 : 0 < r ^ 4 := by
    rw [← abs_pow_four r]
    exact pow_pos hrPos _
  have hs : |s| ≤ 1 := meanShift_abs_le angular z y
  have hc : 0 ≤ c := bridgeCoefficient_nonneg 1 0 z y
  have hcW : c ≤ W := by
    change c ≤ c * (1 + (logPlus (1 / bridgeU 1 0 z y)) ^ 2)
    nlinarith only [mul_nonneg hc (sq_nonneg (logPlus (1 / bridgeU 1 0 z y)))]
  have hW : 0 ≤ W := hc.trans hcW
  obtain ⟨hk, hcomp⟩ := meanIndex_abs hn angular z y
  change 2 ≤ k.natAbs at hk
  change |r| ≤ 2 * |(k : ℝ)| at hcomp
  have hk4 : 0 < (k : ℝ) ^ 4 := by
    have hkabs : 0 < |(k : ℝ)| := by linarith only [hr, hcomp]
    rw [← abs_pow_four (k : ℝ)]
    positivity
  have hpow : r ^ 4 ≤ 16 * (k : ℝ) ^ 4 := by
    calc
      _ = |r| ^ 4 := (abs_pow_four r).symm
      _ ≤ (2 * |(k : ℝ)|) ^ 4 := by gcongr
      _ = _ := by rw [mul_pow, abs_pow_four]; norm_num
  have hraw : |bridgeWindingMass μ 1 0 z y k - c / ((k : ℝ) + bridgePhi 0 z y / (2 * Real.pi)) ^ 2| ≤
      C * W / (k : ℝ) ^ 4 := by
    simpa only [W, meanWeight, c, mul_assoc] using (hEst μ hμ 1 0 z y k (by norm_num) hy hk).1
  have hkshift : (k : ℝ) + bridgePhi 0 z y / (2 * Real.pi) = r + s :=
    meanIndex_shift_eq angular n z y
  rw [← bridgeSectorAtom_eq hμ hy angular n, hkshift] at hraw
  have hatom : |bridgeSectorAtom μ angular n z y - c / (r + s) ^ 2| ≤ 16 * C * W / r ^ 4 := by
    refine hraw.trans ((div_le_div_iff₀ hk4 hr4).2 ?_)
    calc
      _ ≤ (C * W) * (16 * (k : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le hW)
      _ = _ := by ring
  have hTaylor := reciprocalSquare_shift_error hr hs
  have hTaylor' : |c / (r + s) ^ 2 - meanPrediction angular n z y| ≤ 9 * W / r ^ 4 := by
    have hcomb : c / (r + s) ^ 2 - meanPrediction angular n z y =
        c * (1 / (r + s) ^ 2 - 1 / r ^ 2 + 2 * s / r ^ 3) := by
      dsimp [meanPrediction, c, r, s]
      ring
    rw [hcomb, abs_mul, abs_of_nonneg hc]
    rw [abs_pow_four] at hTaylor
    calc
      _ ≤ c * (9 / r ^ 4) := mul_le_mul_of_nonneg_left hTaylor hc
      _ ≤ W * (9 / r ^ 4) := mul_le_mul_of_nonneg_right hcW (by positivity)
      _ = _ := by ring
  change |bridgeSectorAtom μ angular n z y - meanPrediction angular n z y| ≤
    ((16 * C + 9) / r ^ 4) * W
  calc
    _ ≤ |bridgeSectorAtom μ angular n z y - c / (r + s) ^ 2| +
        |c / (r + s) ^ 2 - meanPrediction angular n z y| := abs_sub_le _ _ _
    _ ≤ 16 * C * W / r ^ 4 + 9 * W / r ^ 4 := add_le_add hatom hTaylor'
    _ = _ := by ring

private theorem meanShift_measurable (angular : Bool) (z : ℂ) : Measurable (meanShift angular z) := by
  have hq : Measurable (normalizedEndpointAngle z) := by
    unfold normalizedEndpointAngle
    exact (Complex.measurable_arg.comp
      ((measurable_const.sub measurable_id).div measurable_id.neg)).div measurable_const
  cases angular
  · exact hq
  · unfold meanShift
    simp only [ite_true]
    unfold normalizedIncrementShift
    exact Measurable.ite (measurableSet_le measurable_const hq) hq (measurable_const.add hq)

private theorem meanPrediction_integral {z : ℂ} (hz : z ≠ 0) (angular : Bool) {n : ℤ}
    (hn : 3 ≤ n.natAbs) : Integrable (meanPrediction angular n z) ∧
      (∫ y : ℂ, meanPrediction angular n z y) = meanBias angular n := by
  let c := bridgeCoefficient 1 0 z
  let s := meanShift angular z
  let r : ℝ := n
  have hr0 : r ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) (meanLevelAbs hn))
  have hc : Integrable c := integrable_bridgeCoefficient (by norm_num) 0 z
  have hs : Integrable (fun y : ℂ => c y * s y) := by
    apply hc.mono' (hc.aestronglyMeasurable.mul (meanShift_measurable angular z).aestronglyMeasurable)
    filter_upwards with y
    have hcy : 0 ≤ c y := bridgeCoefficient_nonneg 1 0 z y
    change ‖c y * s y‖ ≤ c y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcy]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (meanShift_abs_le angular z y) hcy
  have hEq : meanPrediction angular n z =
      fun y => (1 / r ^ 2) * c y - (2 / r ^ 3) * (c y * s y) := by
    funext y
    dsimp [meanPrediction, c, s, r]
    ring
  have hcInt : (∫ y : ℂ, c y) = 1 / (2 * Real.pi) :=
    integral_bridgeCoefficient (by norm_num : 0 < (1 : ℝ)) 0 z
  have hsInt : (∫ y : ℂ, c y * s y) = if angular then 1 / (4 * Real.pi) else 0 := by
    cases angular
    · simpa [s, meanShift, c] using integral_coefficient_mul_endpointAngle_zero 1 hz
    · simpa [s, meanShift, c] using integral_coefficient_mul_incrementShift (h := 1) (by norm_num) hz
  rw [hEq]
  refine ⟨(hc.const_mul _).sub (hs.const_mul _), ?_⟩
  rw [integral_sub (hc.const_mul _) (hs.const_mul _), integral_const_mul, integral_const_mul, hcInt, hsInt]
  cases angular
  · change 1 / r ^ 2 * (1 / (2 * Real.pi)) - 2 / r ^ 3 * 0 =
      1 / (2 * Real.pi * r ^ 2)
    field_simp [hr0, Real.pi_ne_zero] <;> ring
  · change 1 / r ^ 2 * (1 / (2 * Real.pi)) - 2 / r ^ 3 * (1 / (4 * Real.pi)) =
      (1 - 1 / r) / (2 * Real.pi * r ^ 2)
    field_simp [hr0, Real.pi_ne_zero] <;> ring

private theorem bridgeSectorAtom_integral_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure PlanarPath), IsPlanarWienerLaw μ →
      ∀ (angular : Bool) (n : ℤ), 3 ≤ n.natAbs → ∀ (z : ℂ), z ≠ 0 →
      Integrable (bridgeSectorAtom μ angular n z) ∧
      |(∫ y : ℂ, bridgeSectorAtom μ angular n z y) - meanBias angular n| ≤ C / (n : ℝ) ^ 4 := by
  obtain ⟨D, hD, hApprox⟩ := bridgeSectorAtom_pointwise_error
  obtain ⟨W, hW, hWeight⟩ := bridgeCoefficient_log_weighted_integrable_bound
  refine ⟨D * W, mul_pos hD hW, ?_⟩
  intro μ hμ angular n hn z hz
  let b := meanPrediction angular n z
  let f := bridgeSectorAtom μ angular n z
  let r : ℝ := n
  let K := D / r ^ 4
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ⟨hb, hbMean⟩ := meanPrediction_integral hz angular hn
  have ⟨hw, hwMean⟩ := hWeight 1 0 z (by norm_num)
  change Integrable (meanWeight z) at hw
  change (∫ y : ℂ, meanWeight z y) ≤ W * 1 at hwMean
  have hLocal : ∀ᵐ y : ℂ, |f y - b y| ≤ K * meanWeight z y :=
    (ae_off_bridge_segment 0 z).mono fun y hy => hApprox μ hμ angular n hn z y hy
  have hf : Integrable f := by
    apply (hb.abs.add (hw.const_mul K)).mono' (meanAtom_measurable hμ z angular n).aestronglyMeasurable
    filter_upwards [hLocal] with y hy
    change ‖f y‖ ≤ |b y| + K * meanWeight z y
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |f y - b y| + |b y| := by simpa using abs_sub_le (f y) (b y) 0
      _ ≤ K * meanWeight z y + |b y| := add_le_add hy le_rfl
      _ = _ := add_comm _ _
  refine ⟨hf, ?_⟩
  change |(∫ y : ℂ, f y) - meanBias angular n| ≤ D * W / r ^ 4
  rw [← hbMean, ← integral_sub hf hb]
  calc
    _ ≤ ∫ y : ℂ, |f y - b y| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℂ, K * meanWeight z y := integral_mono_ae (hf.sub hb).abs (hw.const_mul _) hLocal
    _ = K * ∫ y : ℂ, meanWeight z y := integral_const_mul _ _
    _ ≤ K * (W * 1) := mul_le_mul_of_nonneg_left hwMean hK
    _ = _ := by dsimp [K]; ring

private theorem meanAtom_lintegral_eq {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {angular : Bool} {n : ℤ} {z : ℂ} (h : Integrable (bridgeSectorAtom μ angular n z)) :
    (∫⁻ w, volume (sector (meanConvention angular) w n) ∂bridgeLaw μ 1 0 z) =
      ENNReal.ofReal (∫ y : ℂ, bridgeSectorAtom μ angular n z y) := by
  haveI := hμ.probability
  haveI : IsProbabilityMeasure (bridgeLaw μ 1 0 z) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 z).aemeasurable).2 inferInstance
  rw [lintegral_sectorVolume_eq, ofReal_integral_eq_lintegral_ofReal h
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  apply lintegral_congr
  intro y
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- The spatial integral of the conditional atom yields an integrable sector area and its mean. -/
private theorem motionSectorArea_integral_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure PlanarPath), IsPlanarWienerLaw μ →
      ∀ (angular : Bool) (n : ℤ), 3 ≤ n.natAbs →
      Integrable (fun w => sectorArea (meanConvention angular) w n) μ ∧
      |(∫ w, sectorArea (meanConvention angular) w n ∂μ) - meanBias angular n| ≤ C / (n : ℝ) ^ 4 := by
  obtain ⟨C, hC, hLocal⟩ := bridgeSectorAtom_integral_error
  refine ⟨C, hC, ?_⟩
  intro μ hμ angular n hn
  haveI := hμ.probability
  let F : PlanarPath → ℝ≥0∞ := fun w => volume (sector (meanConvention angular) w n)
  let ν : Measure ℂ := gaussianIncrement 1
  let G : ℂ → ℝ≥0∞ := fun z => ∫⁻ v, F v ∂bridgeLaw μ 1 0 z
  let δ : ℝ := C / (n : ℝ) ^ 4
  let b := meanBias angular n
  have hF : Measurable F := sectorVolume_measurable angular n
  haveI : IsProbabilityMeasure ν := by
    rw [show ν = Measure.map (fun w : PlanarPath => w 1) μ from (wiener_terminal_law hμ).symm]
    have he : Measurable (fun w : PlanarPath => w 1) := ContinuousMap.measurable_eval _
    exact (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 inferInstance
  have hν : ∀ᵐ z : ℂ ∂ν, z ≠ 0 := by
    rw [ae_iff]
    simpa [ν] using gaussianIncrement_one_origin_zero
  have hG : ∀ᵐ z ∂ν, ENNReal.ofReal (b - δ) ≤ G z ∧ G z ≤ ENNReal.ofReal (b + δ) := by
    filter_upwards [hν] with z hz
    obtain ⟨hi, he⟩ := hLocal μ hμ angular n hn z hz
    have he' := abs_le.1 he
    change -δ ≤ (∫ y : ℂ, bridgeSectorAtom μ angular n z y) - b ∧
      (∫ y : ℂ, bridgeSectorAtom μ angular n z y) - b ≤ δ at he'
    change ENNReal.ofReal (b - δ) ≤ (∫⁻ v, F v ∂bridgeLaw μ 1 0 z) ∧
      (∫⁻ v, F v ∂bridgeLaw μ 1 0 z) ≤ ENNReal.ofReal (b + δ)
    rw [meanAtom_lintegral_eq hμ hi]
    exact ⟨ENNReal.ofReal_le_ofReal (by linarith [he'.1]), ENNReal.ofReal_le_ofReal (by linarith [he'.2])⟩
  have hPush : (∫⁻ w, F w ∂μ) = ∫⁻ z, G z ∂ν := lintegral_wiener_disintegrate_terminal hμ hF
  have hLo : ENNReal.ofReal (b - δ) ≤ ∫⁻ w, F w ∂μ := by
    rw [hPush]
    simpa using lintegral_mono_ae (hG.mono fun _ h => h.1)
  have hHi : (∫⁻ w, F w ∂μ) ≤ ENNReal.ofReal (b + δ) := by
    rw [hPush]
    simpa using lintegral_mono_ae (hG.mono fun _ h => h.2)
  have hFin : (∫⁻ w, F w ∂μ) ≠ ∞ :=
    ne_of_lt (lt_of_le_of_lt hHi ENNReal.ofReal_lt_top)
  have hUpper_nonneg : 0 ≤ b + δ := by
    have he := (hLocal μ hμ angular n hn 1 one_ne_zero).2
    have he' : (∫ y : ℂ, bridgeSectorAtom μ angular n 1 y) - b ≤ δ := (abs_le.1 he).2
    have hnn : 0 ≤ ∫ y : ℂ, bridgeSectorAtom μ angular n 1 y :=
      integral_nonneg fun _ => ENNReal.toReal_nonneg
    linarith
  have hIntegral : (∫ w, sectorArea (meanConvention angular) w n ∂μ) =
      (∫⁻ w, F w ∂μ).toReal := integral_toReal hF.aemeasurable (ae_lt_top hF hFin)
  refine ⟨integrable_toReal_of_lintegral_ne_top hF.aemeasurable hFin, ?_⟩
  change |(∫ w, sectorArea (meanConvention angular) w n ∂μ) - b| ≤ δ
  rw [hIntegral, abs_le]
  have hl := ENNReal.toReal_mono hFin hLo
  rw [ENNReal.toReal_ofReal'] at hl
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hHi
  rw [ENNReal.toReal_ofReal hUpper_nonneg] at hh
  exact ⟨by linarith [le_trans (le_max_left (b - δ) 0) hl], by linarith⟩

/-- Proposition 1.4, using the conditional bridge sector expansion and the endpoint law. -/
theorem motionSectorMeans_core (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    (∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      |(∫ w, 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .angle w n ∂μ) -
        (1 - 1 / (n : ℝ))| ≤ C / (n : ℝ) ^ 2 ∧
      |(∫ w, 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .chord w n ∂μ) - 1|
        ≤ C / (n : ℝ) ^ 2) ∧
    (∀ p : ℝ, 1 ≤ p → ∃ C > 0, ∀ n : ℤ, 3 ≤ n.natAbs →
      ENNReal.ofReal (1 / |(n : ℝ)| - C / (n : ℝ) ^ 2) ≤
        eLpNorm (fun w => 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea .angle w n - 1)
          (ENNReal.ofReal p) μ) := by
  haveI := hμ.probability
  obtain ⟨C, hC, hApprox⟩ := motionSectorArea_integral_error
  let D := 2 * Real.pi * C
  have hD : 0 < D := by dsimp [D]; positivity
  have hScaled (angular : Bool) (n : ℤ) (hn : 3 ≤ n.natAbs) :
      |(∫ w, 2 * Real.pi * (n : ℝ) ^ 2 * sectorArea (meanConvention angular) w n ∂μ) -
        meanLeading angular n| ≤ D / (n : ℝ) ^ 2 := by
    let r : ℝ := n
    let S := 2 * Real.pi * r ^ 2
    have hr : r ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by norm_num) (meanLevelAbs hn))
    have hS : 0 < S := by dsimp [S]; positivity
    have hb : S * meanBias angular n = meanLeading angular n := by
      change S * (meanLeading angular n / S) = meanLeading angular n
      field_simp [hS.ne']
    change |(∫ w, S * sectorArea (meanConvention angular) w n ∂μ) -
      meanLeading angular n| ≤ D / r ^ 2
    rw [integral_const_mul, ← hb, ← mul_sub, abs_mul, abs_of_nonneg hS.le]
    calc
      _ ≤ S * (C / r ^ 4) := mul_le_mul_of_nonneg_left (hApprox μ hμ angular n hn).2 hS.le
      _ = _ := by dsimp [S, D]; field_simp [hr] <;> ring
  constructor
  · refine ⟨D, hD, ?_⟩
    intro n hn
    exact ⟨by simpa [meanConvention, meanLeading] using hScaled true n hn,
      by simpa [meanConvention, meanLeading] using hScaled false n hn⟩
  · intro p hp
    refine ⟨D, hD, ?_⟩
    intro n hn
    let r : ℝ := n
    let A : PlanarPath → ℝ := fun w => 2 * Real.pi * r ^ 2 * sectorArea .angle w n
    let X : PlanarPath → ℝ := fun w => A w - 1
    have hA : Integrable A μ := (hApprox μ hμ true n hn).1.const_mul _
    have hXmeas : AEStronglyMeasurable X μ := (hA.sub (integrable_const _)).aestronglyMeasurable
    have hX : (∫ w, X w ∂μ) = (∫ w, A w ∂μ) - 1 := by
      change (∫ w, A w - 1 ∂μ) = (∫ w, A w ∂μ) - 1
      rw [integral_sub hA (integrable_const _)]
      simp
    have hM : |(∫ w, A w ∂μ) - (1 - 1 / r)| ≤ D / r ^ 2 := hScaled true n hn
    have hTri := abs_sub_le (1 - 1 / r) (∫ w, A w ∂μ) 1
    rw [abs_sub_comm (1 - 1 / r) (∫ w, A w ∂μ), ← hX] at hTri
    have hL : |1 - 1 / r - 1| = 1 / |r| := by
      rw [show 1 - 1 / r - 1 = -(1 / r) by ring, abs_neg, abs_div, abs_one]
    rw [hL] at hTri
    have hE : 1 / |r| - D / r ^ 2 ≤ |∫ w, X w ∂μ| := by linarith
    calc
      ENNReal.ofReal (1 / |r| - D / r ^ 2) ≤ ENNReal.ofReal |∫ w, X w ∂μ| :=
        ENNReal.ofReal_le_ofReal hE
      _ = ‖∫ w, X w ∂μ‖ₑ := (Real.enorm_eq_ofReal_abs _).symm
      _ ≤ eLpNorm X 1 μ := by
        rw [eLpNorm_one_eq_lintegral_enorm hXmeas]
        exact enorm_integral_le_lintegral_enorm X
      _ ≤ eLpNorm X (ENNReal.ofReal p) μ :=
        eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp)

#print axioms motionSectorMeans_core

end BrownianWinding
