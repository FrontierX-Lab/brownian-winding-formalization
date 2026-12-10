import BrownianWinding.G2.BesselAngularSlice
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- At each nonnegative order the Bessel series is continuous on compact positive intervals. -/
theorem continuousOn_besselIFirst_arg {a b ν : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hν : 0 ≤ ν) : ContinuousOn (besselIFirst ν) (Icc a b) := by
  let f (j : ℕ) (u : ℝ) :=
    (u / 2) ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))
  have hSum : Summable (fun j => f j b) := summable_besselIFirst_terms hν hb
  change ContinuousOn (fun u => ∑' j, f j u) (Icc a b)
  refine continuousOn_tsum (f := f) (u := fun j => f j b) ?_ hSum ?_
  · intro j
    apply ContinuousOn.div_const
    intro u hu
    have hU : 0 < u / 2 := div_pos (ha.trans_le hu.1) (by norm_num)
    have h := (continuousAt_id.div_const (2 : ℝ)).rpow
      (continuousAt_const (y := 2 * (j : ℝ) + ν)) (Or.inl hU.ne')
    exact h.continuousWithinAt
  · intro j u hu
    have hu₀ : 0 ≤ u := ha.le.trans hu.1
    have hDen : 0 ≤ (j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.Gamma_pos_of_pos (by positivity)).le
    have hPow : 0 ≤ 2 * (j : ℝ) + ν := by positivity
    have hf₀ : 0 ≤ f j u :=
      div_nonneg (Real.rpow_nonneg (div_nonneg hu₀ (by norm_num)) _) hDen
    rw [Real.norm_eq_abs, abs_of_nonneg hf₀]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (div_nonneg hu₀ (by norm_num))
        (div_le_div_of_nonneg_right hu.2 (by norm_num)) hPow) hDen

/-- For fixed angle, the exact density in the ordinary radial variable is continuous on each
compact positive interval. The frequency majorant is independent of the radial variable. -/
theorem continuousOn_liftedEndpointDensity_weight_Icc {h r a b : ℝ}
    (hh : 0 < h) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    ContinuousOn (fun s => s * liftedEndpointDensity h r s θ) (Icc a b) := by
  let F (s ν : ℝ) := Real.cos (ν * θ) * liftedRadialOrderKernel h r s ν
  let B (ν : ℝ) := b / h * besselIFirst |ν| (r * b / h)
  have hPref : Continuous (liftedRadialPrefactor h r) := by
    unfold liftedRadialPrefactor
    fun_prop
  have hArg : Continuous (fun s : ℝ => r * s / h) := by fun_prop
  have hArgLe {s t : ℝ} (hst : s ≤ t) : r * s / h ≤ r * t / h :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hst hr.le) hh.le
  have hArgMaps : MapsTo (fun s : ℝ => r * s / h) (Icc a b) (Icc (r * a / h) (r * b / h)) :=
    fun _ hs => ⟨hArgLe hs.1, hArgLe hs.2⟩
  have hC (ν : ℝ) : ContinuousOn (fun s : ℝ => F s ν) (Icc a b) := by
    have hB := (continuousOn_besselIFirst_arg (div_pos (mul_pos hr ha) hh)
      (div_pos (mul_pos hr hb) hh) (abs_nonneg ν)).comp hArg.continuousOn hArgMaps
    have hProduct : ContinuousOn
        (fun s => Real.cos (ν * θ) * (liftedRadialPrefactor h r s * besselIFirst |ν| (r * s / h)))
        (Icc a b) := (hPref.continuousOn.mul hB).const_mul _
    refine hProduct.congr (fun s hs => ?_)
    have hu := div_pos (mul_pos hr (ha.trans_le hs.1)) hh
    simp only [F, liftedRadialOrderKernel, if_pos hu]
  have hMeas (s : ℝ) : Measurable (F s) :=
    (by fun_prop : Measurable (fun ν : ℝ => Real.cos (ν * θ))).mul
      ((measurable_liftedRadialOrderKernel h r).comp (measurable_const.prodMk measurable_id))
  have hBound (s : ℝ) (hs : s ∈ Icc a b) (ν : ℝ) : ‖F s ν‖ ≤ B ν := by
    have hCos : |Real.cos (ν * θ)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    dsimp only [F]
    rw [norm_mul, Real.norm_eq_abs (Real.cos (ν * θ))]
    exact (mul_le_of_le_one_left (norm_nonneg _) hCos).trans
      (liftedRadialOrderKernel_bound hh hr (ha.trans_le hs.1) hs.2)
  have hBi : Integrable B ((volume : Measure ℝ).restrict (Ioi 0)) :=
    ((integrable_besselIFirst_abs_order (div_pos (mul_pos hr hb) hh)).integrableOn).const_mul _
  have hIntegral : ContinuousOn (fun s => ∫ ν in Ioi (0 : ℝ), F s ν) (Icc a b) :=
    continuousOn_of_dominated (fun s _ => (hMeas s).aestronglyMeasurable)
      (fun s hs => ae_of_all _ (hBound s hs)) hBi (ae_of_all _ hC)
  exact (hIntegral.const_mul (1 / Real.pi)).congr fun s hs =>
    liftedEndpointDensity_weight_eq_order_integral hh hr (ha.trans_le hs.1) θ

theorem continuousOn_liftedEndpointDensity_weight {h r : ℝ}
    (hh : 0 < h) (hr : 0 < r) (θ : ℝ) :
    ContinuousOn (fun s => s * liftedEndpointDensity h r s θ) (Ioi 0) := by
  intro s hs
  have hs₀ : 0 < s := mem_Ioi.mp hs
  have hLower : s / 2 < s := by linarith
  have hUpper : s < 2 * s := by linarith
  have hc := continuousOn_liftedEndpointDensity_weight_Icc hh hr
    (show 0 < s / 2 by positivity) (show 0 < 2 * s by positivity) θ
  exact ((hc s ⟨hLower.le, hUpper.le⟩).continuousAt
    (Icc_mem_nhds hLower hUpper)).continuousWithinAt

/-- A continuous radial function with nonnegative integrals on all compact positive
intervals is pointwise nonnegative at positive radius. -/
theorem nonnegative_of_nonnegative_positiveInterval_integrals {F : ℝ → ℝ}
    (hC : ContinuousOn F (Ioi 0))
    (hIntegrals : ∀ a b : ℝ, 0 < a → a < b → 0 ≤ ∫ s in Icc a b, F s)
    {s : ℝ} (hs : 0 < s) : 0 ≤ F s := by
  by_contra! hNeg
  have hAt : ContinuousAt F s := (hC s hs).continuousAt (isOpen_Ioi.mem_nhds hs)
  have hE : {t | F t < F s / 2} ∈ 𝓝 s := by
    exact hAt.eventually (isOpen_Iio.mem_nhds (show F s < F s / 2 by linarith))
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hE
  let d := min (s / 2) (ε / 2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have ha : 0 < s - d := by
    have h := min_le_left (s / 2) (ε / 2)
    change d ≤ s / 2 at h
    linarith
  have hab : s - d < s + d := by linarith
  have hdε : d < ε := (min_le_right (s / 2) (ε / 2)).trans_lt (by linarith)
  have hSub : Icc (s - d) (s + d) ⊆ Ioi 0 := fun _ ht => ha.trans_le ht.1
  have hUpper (t : ℝ) (ht : t ∈ Icc (s - d) (s + d)) : F t ≤ F s / 2 := by
    apply le_of_lt
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt hdε
  have hInt : IntegrableOn F (Icc (s - d) (s + d)) :=
    (hC.mono hSub).integrableOn_compact isCompact_Icc
  have hConst : IntegrableOn (fun _ : ℝ => F s / 2) (Icc (s - d) (s + d)) :=
    continuousOn_const.integrableOn_compact isCompact_Icc
  have hLess :
      (∫ t in Icc (s - d) (s + d), F t) ≤ ∫ _ in Icc (s - d) (s + d), F s / 2 :=
    setIntegral_mono_on hInt hConst measurableSet_Icc hUpper
  have hLength : 0 < (s + d) - (s - d) := sub_pos.mpr hab
  have hBelow : (∫ _ in Icc (s - d) (s + d), F s / 2) < 0 := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal hLength.le, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hLength (div_neg_of_neg_of_pos hNeg (by norm_num))
  exact (not_lt_of_ge (hIntegrals _ _ ha hab)) (hLess.trans_lt hBelow)

/-- The exact interval characteristic functions make the ordinary radial-angle
density pointwise nonnegative on the physical domain. -/
theorem liftedEndpointDensity_weight_nonnegative_of_radialSlice {h r : ℝ}
    (hh : 0 < h) (hr : 0 < r) (A : Set ℝ → Measure ℝ)
    (hFinite : ∀ a b : ℝ, 0 < a → a < b → IsFiniteMeasure (A (Icc a b)))
    (hChar : ∀ a b : ℝ, 0 < a → a < b → ∀ ν : ℝ, charFun (A (Icc a b)) ν =
      ((∫ s in Icc a b, s / h * Real.exp (-(r ^ 2 + s ^ 2) / (2 * h)) *
        besselIFirst |ν| (r * s / h)) : ℂ))
    {s : ℝ} (hs : 0 < s) (θ : ℝ) : 0 ≤ s * liftedEndpointDensity h r s θ := by
  refine nonnegative_of_nonnegative_positiveInterval_integrals
    (continuousOn_liftedEndpointDensity_weight hh hr θ) (fun a b ha hab => ?_) hs
  letI : IsFiniteMeasure (A (Icc a b)) := hFinite a b ha hab
  have hSub : Icc a b ⊆ Ioc 0 b := fun _ ht => ⟨ha.trans_le ht.1, ht.2⟩
  obtain ⟨hInt, hEq⟩ := angularInversion_eq_real_radialSlice hh hr (ha.trans hab) (A (Icc a b))
    measurableSet_Icc hSub (hChar a b ha hab)
  rw [← hEq θ]
  exact angularInversion_real_nonnegative _ hInt _

#print axioms continuousOn_liftedEndpointDensity_weight
#print axioms liftedEndpointDensity_weight_nonnegative_of_radialSlice

end BrownianWinding
