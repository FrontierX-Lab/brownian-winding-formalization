import BrownianWinding.External.YorBridgeLaw
import BrownianWinding.LoopKernelIntegral
import BrownianWinding.ConfinedAreaFubini
import BrownianWinding.SquaredRadiusIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

noncomputable section

private abbrev positiveRay := (volume : Measure ℝ).restrict (Ioi 0)

private def loopRadialAtom (a u : ℝ) : ℝ :=
  Real.exp (-u) * (External.yorPhi u a - External.yorPhi u (a + 2 * Real.pi))

private theorem yorPhi_neg (u a : ℝ) : External.yorPhi u (-a) = -External.yorPhi u a := by
  unfold External.yorPhi
  simp only [neg_sq, neg_div, mul_neg, integral_neg]

private theorem cauchy_nonneg_le_inv {a : ℝ} (ha : 0 < a) (s : ℝ) :
    0 ≤ a / (s ^ 2 + a ^ 2) ∧ a / (s ^ 2 + a ^ 2) ≤ a⁻¹ := by
  have hsq : 0 < a ^ 2 := by positivity
  constructor
  · positivity
  · calc
      _ ≤ a / a ^ 2 := div_le_div_of_nonneg_left ha.le hsq (le_add_of_nonneg_left (sq_nonneg s))
      _ = _ := by field_simp

private theorem integrable_yorPhiRow {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    Integrable (fun s : ℝ => Real.exp (-u * Real.cosh s) * (a / (s ^ 2 + a ^ 2)))
      positiveRay := by
  have hRate : -u / 2 < 0 := by linarith
  have hExp := (integrableOn_exp_mul_Ioi hRate 0).const_mul (a⁻¹)
  refine hExp.mono' (by fun_prop) ?_
  apply (ae_restrict_iff' measurableSet_Ioi).2
  refine ae_of_all _ fun s hs => ?_
  change 0 < s at hs
  obtain ⟨hK0, hK⟩ := cauchy_nonneg_le_inv ha s
  have hcosh : s / 2 ≤ Real.cosh s := by
    rw [Real.cosh_eq]
    linarith only [Real.add_one_le_exp s, Real.exp_pos (-s)]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hK0)]
  calc
    _ ≤ Real.exp ((-u / 2) * s) * a⁻¹ := by
      apply mul_le_mul _ hK hK0 (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonpos_left hcosh (show -u ≤ 0 by linarith)
      apply Real.exp_le_exp.mpr
      linarith only [hmul]
    _ = _ := mul_comm _ _

private theorem loopRadialAtom_as_single_integral {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    loopRadialAtom a u = (1 / Real.pi) * ∫ s : ℝ, Real.exp (-(1 + Real.cosh s) * u) *
      (a / (s ^ 2 + a ^ 2) - (a + 2 * Real.pi) / (s ^ 2 + (a + 2 * Real.pi) ^ 2)) ∂positiveRay := by
  let b := a + 2 * Real.pi
  have hb : 0 < b := by dsimp [b]; positivity
  unfold loopRadialAtom External.yorPhi
  rw [← mul_sub, mul_left_comm, ← integral_sub (integrable_yorPhiRow ha hu) (integrable_yorPhiRow hb hu),
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  dsimp only
  rw [← mul_sub, ← mul_assoc, ← Real.exp_add]
  rw [show -u + -u * Real.cosh s = -(1 + Real.cosh s) * u by ring]

private theorem loopRadial_analyticData {a : ℝ} (ha : 0 < a) :
    let b := a + 2 * Real.pi
    let kernel := fun p : ℝ × ℝ => Real.exp (-(1 + Real.cosh p.1) * p.2) *
      (a / (p.1 ^ 2 + a ^ 2) - b / (p.1 ^ 2 + b ^ 2))
    Integrable kernel (positiveRay.prod positiveRay) ∧
      (∫ u, loopRadialAtom a u ∂positiveRay) =
        (1 / Real.pi) * (2 * Real.pi / (a + Real.pi) ^ 2) := by
  dsimp only
  let b := a + 2 * Real.pi
  let c (s : ℝ) := 1 + Real.cosh s
  let R (s : ℝ) := a / (s ^ 2 + a ^ 2) - b / (s ^ 2 + b ^ 2)
  let K (p : ℝ × ℝ) := Real.exp (-c p.1 * p.2) * R p.1
  let D (p : ℝ × ℝ) := Real.exp (-c p.1 * p.2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hc (s : ℝ) : 0 < c s := by dsimp [c]; positivity
  have hnorm (p : ℝ × ℝ) : ‖D p‖ = D p := Real.norm_of_nonneg (Real.exp_pos _).le
  have hDrow (s : ℝ) : (∫ u, D (s, u) ∂positiveRay) = (c s)⁻¹ := by
    change (∫ u in Ioi (0 : ℝ), Real.exp (-c s * u)) = _
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (hc s))]
    simp
  have hD : Integrable D (positiveRay.prod positiveRay) := by
    refine (integrable_prod_iff (show Measurable D by dsimp [D, c]; fun_prop).aestronglyMeasurable).2 ⟨?_, ?_⟩
    · exact ae_of_all _ fun s => integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (hc s)) 0
    · simpa only [hnorm, hDrow, c, positiveRay, IntegrableOn] using integrableOn_cosh_weight
  have hK : Integrable K (positiveRay.prod positiveRay) := by
    refine (hD.const_mul (a⁻¹ + b⁻¹)).mono' (by dsimp [K, R, c]; fun_prop) (ae_of_all _ fun p => ?_)
    change ‖D p * R p.1‖ ≤ (a⁻¹ + b⁻¹) * D p
    obtain ⟨hA0, hA⟩ := cauchy_nonneg_le_inv ha p.1
    obtain ⟨hB0, hB⟩ := cauchy_nonneg_le_inv hb p.1
    rw [norm_mul, hnorm, mul_comm (a⁻¹ + b⁻¹)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc
      ‖R p.1‖ ≤ a / (p.1 ^ 2 + a ^ 2) + b / (p.1 ^ 2 + b ^ 2) := by
        rw [Real.norm_eq_abs]
        dsimp [R]
        have h := abs_sub_le (a / (p.1 ^ 2 + a ^ 2)) 0 (b / (p.1 ^ 2 + b ^ 2))
        rwa [sub_zero, zero_sub, abs_neg, abs_of_nonneg hA0, abs_of_nonneg hB0] at h
      _ ≤ a⁻¹ + b⁻¹ := add_le_add hA hB
  refine ⟨hK, ?_⟩
  have hrow (s : ℝ) : (∫ u, K (s,u) ∂positiveRay) = (c s)⁻¹ * R s := by
    change (∫ u, D (s,u) * R s ∂positiveRay) = _
    rw [integral_mul_const, hDrow]
  calc
    _ = ∫ u, (1 / Real.pi) * (∫ s, K (s,u) ∂positiveRay) ∂positiveRay := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      exact loopRadialAtom_as_single_integral ha hu
    _ = (1 / Real.pi) * (∫ s, (c s)⁻¹ * R s ∂positiveRay) := by
      rw [integral_const_mul, ← integral_integral_swap hK]
      simp_rw [hrow]
    _ = _ := by rw [integral_cauchy_difference_cosh ha]

/-- Radial average of the normalized rooted-loop winding density. -/
private theorem integral_loopRadialAtom {a : ℝ} (ha : 0 < a) :
    (∫ y : ℂ, loopRadialAtom a (‖y‖ ^ 2)) = 2 * Real.pi / (a + Real.pi) ^ 2 := by
  rw [integral_squared_radius, (loopRadial_analyticData ha).2]
  field_simp [Real.pi_ne_zero]

private theorem loopSectorAtom_eq_radial {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {n : ℤ} (hn : n ≠ 0) {y : ℂ} (hy : y ≠ 0) :
    (bridgeLaw μ 1 0 0).real {w | y ∈ sector .chord w n} =
      loopRadialAtom (2 * Real.pi * (n.natAbs : ℝ) - Real.pi) (‖y‖ ^ 2) := by
  have hySeg : y ∉ segment ℝ (0 : ℂ) 0 := by simp [hy]
  have hU : bridgeU 1 0 0 y = ‖y‖ ^ 2 := by simp [bridgeU, pow_two]
  have hPhi : bridgePhi 0 0 y = 0 := by simp [bridgePhi, hy]
  let P := bridgeLaw μ 1 0 0
  have hMeas (S : Set (PlanarPath × ℂ)) (hS : MeasurableSet S) :
      MeasurableSet {w : PlanarPath | (w, y) ∈ S} :=
    hS.preimage (measurable_id.prodMk measurable_const)
  have hs : MeasurableSet {w : PlanarPath | y ∈ sector .chord w n} :=
    hMeas {p | p.2 ∈ sector .chord p.1 n} (measurableSet_sector_joint .chord n)
  have ht : MeasurableSet {w : PlanarPath | y ∉ pathTrace w ∧ chordClosedIndex w y = n} :=
    hMeas _ (isClosed_pathTrace_joint.measurableSet.compl.inter
      (measurableSet_eq_fun measurable_chordClosedIndex_joint measurable_const))
  have he : P.real {w | y ∈ sector .chord w n} =
      P.real {w : PlanarPath | y ∉ pathTrace w ∧ chordClosedIndex w y = n} := by
    change (P _).toReal = (P _).toReal
    apply congrArg ENNReal.toReal
    dsimp [P]
    rw [bridgeLaw, Measure.map_apply (measurable_bridgePath _ _ _) hs,
      Measure.map_apply (measurable_bridgePath _ _ _) ht]
    apply measure_congr
    filter_upwards [hμ.startsAtZero] with w hw
    have h0 := bridgePath_zero 1 0 0 w hw
    have h1 := bridgePath_one 1 0 0 w
    have hOff : y ∉ closingChord (bridgePath 1 0 0 w) := by
      simpa only [closingChord, h0, h1] using hySeg
    apply propext
    change (y ∉ pathTrace (bridgePath 1 0 0 w) ∧ y ∉ closingChord (bridgePath 1 0 0 w) ∧
      chordClosedIndex (bridgePath 1 0 0 w) y = n) ↔
        y ∉ pathTrace (bridgePath 1 0 0 w) ∧ chordClosedIndex (bridgePath 1 0 0 w) y = n
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hOff, h.2⟩⟩
  rw [he]
  have hYor := External.yorBridgeAtom hμ (by norm_num : (0 : ℝ) < 1) hySeg hn
  dsimp only at hYor
  rw [hPhi, hU, Real.cos_zero, mul_one, add_zero] at hYor
  change (bridgeLaw μ 1 0 0).real _ = _
  rw [hYor]
  unfold loopRadialAtom
  have hncast : (n.natAbs : ℝ) = |(n : ℝ)| := by simp only [Nat.cast_natAbs, Int.cast_abs]
  rw [hncast]
  by_cases h : 0 ≤ (n : ℝ)
  · rw [abs_of_nonneg h, show 2 * Real.pi * (n : ℝ) - Real.pi + 2 * Real.pi =
        2 * Real.pi * (n : ℝ) + Real.pi by ring]
  · rw [abs_of_neg (lt_of_not_ge h)]
    rw [show 2 * Real.pi * (n : ℝ) - Real.pi =
        -(2 * Real.pi * -(n : ℝ) - Real.pi + 2 * Real.pi) by ring,
      show 2 * Real.pi * (n : ℝ) + Real.pi = -(2 * Real.pi * -(n : ℝ) - Real.pi) by ring]
    simp only [yorPhi_neg, neg_sub_neg]

/-- For every nonzero signed level, the rooted-loop
mean is exactly the reciprocal square with the Brownian normalization. -/
theorem loopChordSectorArea_mean (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℤ} (hn : n ≠ 0) : (∫ w, sectorArea .chord w n ∂bridgeLaw μ 1 0 0) =
      1 / (2 * Real.pi * (n : ℝ) ^ 2) := by
  haveI := hμ.probability
  let P := bridgeLaw μ 1 0 0
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath 1 0 0).aemeasurable).2 inferInstance
  have hn₂ : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hAn : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
    exact_mod_cast (show 1 ≤ n.natAbs by omega)
  have ha : 0 < 2 * Real.pi * (n.natAbs : ℝ) - Real.pi := by
    nlinarith only [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hAn)]
  have haeq : 2 * Real.pi * (n.natAbs : ℝ) - Real.pi + Real.pi = 2 * Real.pi * |(n : ℝ)| := by
    simp [Nat.cast_natAbs]
  change (∫ w, sectorArea .chord w n ∂P) = _
  calc
    _ = ∫ y : ℂ, P.real {w | y ∈ sector .chord w n} :=
      integral_chordSectorArea_eq_integral_real_mem P id measurable_id n hn
    _ = ∫ y : ℂ, loopRadialAtom (2 * Real.pi * (n.natAbs : ℝ) - Real.pi) (‖y‖ ^ 2) := by
      have hOff : ∀ᵐ y : ℂ, y ≠ 0 := by
        rw [ae_iff]
        simp
      refine integral_congr_ae ?_
      filter_upwards [hOff] with y hy
      exact loopSectorAtom_eq_radial hμ hn hy
    _ = 2 * Real.pi / (2 * Real.pi * |(n : ℝ)|) ^ 2 := by rw [integral_loopRadialAtom ha, haeq]
    _ = _ := by rw [mul_pow, sq_abs]; field_simp [Real.pi_ne_zero, hn₂]

#print axioms loopChordSectorArea_mean

end

end BrownianWinding
