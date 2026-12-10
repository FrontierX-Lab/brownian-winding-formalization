import BrownianWinding.BridgeKernel
import BrownianWinding.BridgeGaussian
import BrownianWinding.BridgePolar
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace BrownianWinding

private theorem integrableOn_besselKernel {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s : ℝ => Real.exp (-u * Real.cosh s)) (Ioi 0) := by
  apply (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hu) 0).mono'
  · exact (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cosh)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt (show 0 < s from hs)
    have hsc : s ≤ Real.cosh s := (Real.self_le_sinh_iff.mpr hs0).trans (by
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith [Real.exp_pos (-s)])
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsc (by linarith))

private theorem besselCutoff_properties {u : ℝ} (hu : 0 < u) :
    let L := 2 + logPlus (1 / u)
    2 ≤ L ∧ 4 ≤ Real.exp L ∧ 4 ≤ u * Real.exp L := by
  let L := 2 + logPlus (1 / u)
  have hl : 0 ≤ logPlus (1 / u) := le_max_left _ _
  have hL : 2 ≤ L := by dsimp [L]; linarith
  have hexp_two : 4 ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have hh := Real.add_one_le_exp 1
    nlinarith [sq_nonneg (Real.exp 1 - 2)]
  have hE4 : 4 ≤ Real.exp L := hexp_two.trans (Real.exp_le_exp.mpr (by dsimp [L]; linarith))
  have hlog : Real.log (1 / u) ≤ logPlus (1 / u) := le_max_right _ _
  have hcase := (Real.log_le_iff_le_exp (show 0 < 1 / u by positivity)).1 hlog
  have huE4 : 4 ≤ u * Real.exp L := by
    dsimp [L]
    rw [Real.exp_add]
    have hprod : 1 ≤ u * Real.exp (logPlus (1 / u)) := by
      simpa [mul_comm] using (div_le_iff₀ hu).1 hcase
    calc
      _ ≤ Real.exp 2 := hexp_two
      _ = Real.exp 2 * 1 := by ring
      _ ≤ Real.exp 2 * (u * Real.exp (logPlus (1 / u))) := by gcongr
      _ = _ := by ring
  exact ⟨hL, hE4, huE4⟩

/-- A uniform bound for the exponentially scaled Bessel function. -/
theorem exp_mul_besselKZero_le {u : ℝ} (hu : 0 < u) :
    Real.exp u * besselKZero u ≤ 3 + logPlus (1 / u) := by
  let L := 2 + logPlus (1 / u)
  have hprops : 2 ≤ L ∧ 4 ≤ Real.exp L ∧ 4 ≤ u * Real.exp L := besselCutoff_properties hu
  have hL2 : 2 ≤ L := hprops.1
  have hE4 : 4 ≤ Real.exp L := hprops.2.1
  have huE4 : 4 ≤ u * Real.exp L := hprops.2.2
  have hL : 0 < L := by linarith
  let g (s : ℝ) := Real.exp u * Real.exp (-u * Real.cosh s)
  have hg : IntegrableOn g (Ioi (0 : ℝ)) := (integrableOn_besselKernel hu).const_mul _
  have hsplit : Ioc (0 : ℝ) L ∪ Ioi L = Ioi 0 := Ioc_union_Ioi_eq_Ioi hL.le
  have hleft : IntegrableOn g (Ioc (0 : ℝ) L) := hg.mono_set Ioc_subset_Ioi_self
  have hright : IntegrableOn g (Ioi L) := hg.mono_set (Ioi_subset_Ioi hL.le)
  have hlow : (∫ s in Ioc (0 : ℝ) L, g s) ≤ L := by
    calc
      _ ≤ ∫ _ : ℝ in Ioc (0 : ℝ) L, (1 : ℝ) := by
         apply setIntegral_mono_on hleft (integrableOn_const (ne_of_lt measure_Ioc_lt_top))
           measurableSet_Ioc
         intro s _
         dsimp [g]
         rw [← Real.exp_add, ← Real.exp_zero]
         apply Real.exp_le_exp.mpr
         nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr (Real.one_le_cosh s))]
      _ = _ := by
         simp [Measure.real, Real.volume_Ioc, hL.le]
  have hhigh : (∫ s in Ioi L, g s) ≤ 1 := by
    calc
      _ ≤ ∫ s : ℝ in Ioi L, Real.exp L * Real.exp (-s) := by
        apply setIntegral_mono_on hright ((integrableOn_exp_neg_Ioi L).const_mul _) measurableSet_Ioi
        intro s hs
        have hsL : L < s := hs
        have hE4s := hE4.trans (Real.exp_le_exp.mpr hsL.le)
        have hcos : Real.exp s / 4 ≤ Real.cosh s - 1 := by
          rw [Real.cosh_eq]
          linarith only [hE4s, Real.exp_pos (-s)]
        have hden : 4 / u ≤ Real.exp L := (div_le_iff₀ hu).2 (by simpa [mul_comm] using huE4)
        have hcrit : Real.exp (s - L) ≤ u * (Real.cosh s - 1) := calc
          _ = Real.exp s / Real.exp L := Real.exp_sub _ _
          _ ≤ Real.exp s / (4 / u) :=
            div_le_div_of_nonneg_left (Real.exp_pos s).le (by positivity) hden
          _ = u * (Real.exp s / 4) := by field_simp <;> ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hcos hu.le
        have hh := Real.add_one_le_exp (s - L)
        dsimp [g]
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith only [hh, hcrit])
      _ = 1 := by rw [integral_const_mul, integral_exp_neg_Ioi, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero]
  change Real.exp u * (∫ s in Ioi (0 : ℝ), Real.exp (-u * Real.cosh s)) ≤ _
  rw [← integral_const_mul, ← hsplit,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hleft hright]
  dsimp [L] at hlow
  linarith only [hlow, hhigh]

private theorem logPlus_mul_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logPlus (a * b) ≤ logPlus a + logPlus b := by
  unfold logPlus
  rw [Real.log_mul ha.ne' hb.ne']
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- Equation (3.3), the logarithmic envelope by distances to the endpoints. -/
theorem bridgeCoefficient_endpoint_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (x z y : ℂ), 0 < h → y ∉ segment ℝ x z →
      bridgeCoefficient h x z y ≤
        C * (1 + logPlus (Real.sqrt h / ‖y - x‖) + logPlus (Real.sqrt h / ‖y - z‖)) := by
  refine ⟨3 / (2 * Real.pi ^ 2), by positivity, ?_⟩
  intro h x z y hh hy
  have hu := bridgeU_pos hh hy
  have hx : y ≠ x := by
    intro he
    apply hy
    rw [he]
    exact left_mem_segment ℝ x z
  have hz : y ≠ z := by
    intro he
    apply hy
    rw [he]
    exact right_mem_segment ℝ x z
  have hxn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hzn : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hstart : 1 / bridgeU h x z y = (Real.sqrt h / ‖y - x‖) * (Real.sqrt h / ‖y - z‖) := by
    rw [bridgeU, norm_sub_rev x y, norm_sub_rev z y, div_mul_div_comm, Real.mul_self_sqrt hh.le]
    field_simp
  have hlog := logPlus_mul_le (div_pos (Real.sqrt_pos.2 hh) hxn) (div_pos (Real.sqrt_pos.2 hh) hzn)
  rw [← hstart] at hlog
  have hexp : Real.exp (-bridgeU h x z y * Real.cos (bridgePhi x z y)) ≤
      Real.exp (bridgeU h x z y) := by
    apply Real.exp_le_exp.2
    have hcos := Real.neg_one_le_cos (bridgePhi x z y)
    nlinarith only [mul_le_mul_of_nonneg_left hcos hu.le]
  have hnum := (mul_le_mul_of_nonneg_right hexp (besselKZero_nonneg _)).trans (exp_mul_besselKZero_le hu)
  rw [bridgeCoefficient, div_mul_eq_mul_div]
  apply (div_le_div_iff_of_pos_right (show 0 < 2 * Real.pi ^ 2 by positivity)).2
  have h₁ : 0 ≤ logPlus (Real.sqrt h / ‖y - x‖) := le_max_left _ _
  have h₂ : 0 ≤ logPlus (Real.sqrt h / ‖y - z‖) := le_max_left _ _
  nlinarith only [hnum, hlog, h₁, h₂]

/-- Uniform quadratic weight estimate for the Bessel integral, equation (2.9). -/
theorem besselKZero_weighted_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u →
      (∫ s in Ioi (0 : ℝ), (1 + s ^ 2) * Real.exp (-u * Real.cosh s)) ≤
        C * (1 + (logPlus (1 / u)) ^ 2) * besselKZero u := by
  refine ⟨621, by norm_num, ?_⟩
  intro u hu
  let L := 2 + logPlus (1 / u)
  have hprops : 2 ≤ L ∧ 4 ≤ Real.exp L ∧ 4 ≤ u * Real.exp L := besselCutoff_properties hu
  have hL2 : 2 ≤ L := hprops.1
  have hE4 : 4 ≤ Real.exp L := hprops.2.1
  have huE4 : 4 ≤ u * Real.exp L := hprops.2.2
  have hL : 0 < L := by linarith
  let k (s : ℝ) := Real.exp (-u * Real.cosh s)
  let w (s : ℝ) := (1 + s ^ 2) * k s
  have hkp (s : ℝ) : 0 < k s := Real.exp_pos _
  have hk := integrableOn_besselKernel hu
  have hsplit : Ioc (0 : ℝ) L ∪ Ioi L = Ioi 0 := Ioc_union_Ioi_eq_Ioi hL.le
  have hleft : IntegrableOn k (Ioc (0 : ℝ) L) := hk.mono_set Ioc_subset_Ioi_self
  have hright : IntegrableOn k (Ioi L) := hk.mono_set (Ioi_subset_Ioi hL.le)
  have hlower (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) L) : k L ≤ k s := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    exact Real.cosh_le_cosh.2 (by simpa [abs_of_nonneg hs.1.le, abs_of_pos hL] using hs.2)
  have hKsplit : besselKZero u = (∫ s in Ioc (0 : ℝ) L, k s) + ∫ s in Ioi L, k s := by
    unfold besselKZero
    rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hleft hright]
  have hlocal : (∫ s in Ioc (0 : ℝ) L, k s) ≤ besselKZero u := by
    rw [hKsplit]
    exact le_add_of_nonneg_right (integral_nonneg fun s => (hkp s).le)
  have hcentral : k L ≤ besselKZero u := by
    calc
      _ ≤ L * k L := by nlinarith only [(hkp L).le, mul_nonneg (show 0 ≤ L - 1 by linarith) (hkp L).le]
      _ = ∫ _ : ℝ in Ioc (0 : ℝ) L, k L := by simp [Measure.real, Real.volume_Ioc, hL.le]
      _ ≤ ∫ s in Ioc (0 : ℝ) L, k s := by
        exact setIntegral_mono_on (integrableOn_const (ne_of_lt measure_Ioc_lt_top))
          hleft measurableSet_Ioc hlower
      _ ≤ _ := hlocal
  have hlowPt (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) L) : w s ≤ (1 + L ^ 2) * k s := by
    apply mul_le_mul_of_nonneg_right _ (hkp s).le
    have hs0 : 0 ≤ s := hs.1.le
    have hsL : s ≤ L := hs.2
    gcongr
  have hwleft : IntegrableOn w (Ioc (0 : ℝ) L) := by
    apply (hleft.const_mul (1 + L ^ 2)).mono'
    · exact (by fun_prop : Continuous w).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simpa only [Real.norm_of_nonneg (show 0 ≤ w s by dsimp [w]; positivity)] using hlowPt s hs
  have hlower_int : (∫ s in Ioc (0 : ℝ) L, w s) ≤ (1 + L ^ 2) * besselKZero u := by
    calc
      _ ≤ ∫ s in Ioc (0 : ℝ) L, (1 + L ^ 2) * k s :=
        setIntegral_mono_on hwleft (hleft.const_mul _) measurableSet_Ioc hlowPt
      _ = (1 + L ^ 2) * ∫ s in Ioc (0 : ℝ) L, k s := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlocal (by positivity)
  have hEneg : Real.exp (-L) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  have hSh : Real.exp L / 4 ≤ Real.sinh L := by rw [Real.sinh_eq]; linarith only [hE4,hEneg]
  have huSh : 1 ≤ u * Real.sinh L := by
    linarith only [huE4, mul_le_mul_of_nonneg_left hSh hu.le]
  let M := 34 * (1 + L ^ 2) * k L * Real.exp (L / 2)
  have hhPt (s : ℝ) (hs : s ∈ Ioi L) : w s ≤ M * Real.exp ((-1 / 2) * s) := by
    let t := s - L
    have ht : 0 ≤ t := sub_nonneg.mpr hs.le
    have hst : L + t = s := by dsimp [t]; ring
    have hSh0 : 0 ≤ Real.sinh L := Real.sinh_nonneg_iff.2 hL.le
    have hcosh : Real.cosh L + Real.sinh L * t ≤ Real.cosh s := calc
      _ ≤ Real.cosh L * Real.cosh t + Real.sinh L * Real.sinh t := by
        nlinarith only [mul_nonneg (Real.cosh_pos L).le (sub_nonneg.mpr (Real.one_le_cosh t)),
          mul_nonneg hSh0 (sub_nonneg.mpr (Real.self_le_sinh_iff.2 ht))]
      _ = Real.cosh (L + t) := (Real.cosh_add L t).symm
      _ = _ := congrArg Real.cosh hst
    have hkernel : k s ≤ k L * Real.exp (-t) := by
      dsimp [k]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hu.le (sub_nonneg.mpr hcosh), mul_nonneg ht (sub_nonneg.mpr huSh)]
    have hE1 : 1 ≤ Real.exp (t / 2) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by positivity)
    have hE2 : t ^ 2 ≤ 16 * Real.exp (t / 2) := by
      have hbase : t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
      have hsq : (t / 4) ^ 2 ≤ Real.exp (t / 4) ^ 2 := by gcongr <;> positivity
      rw [pow_two (Real.exp (t / 4)), ← Real.exp_add, show t / 4 + t / 4 = t / 2 by ring] at hsq
      nlinarith only [hsq]
    have hw' : 1 + s ^ 2 ≤ 2 * (1 + L ^ 2) * (1 + t ^ 2) := by
      rw [← hst]
      nlinarith only [sq_nonneg (L - t), sq_nonneg L, sq_nonneg t,
        mul_nonneg (sq_nonneg L) (sq_nonneg t)]
    have hw'' : 1 + s ^ 2 ≤ 34 * (1 + L ^ 2) * Real.exp (t / 2) := by
      calc
        _ ≤ 2 * (1 + L ^ 2) * (1 + t ^ 2) := hw'
        _ ≤ 2 * (1 + L ^ 2) * (17 * Real.exp (t / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hE1, hE2]) (by positivity)
        _ = _ := by ring
    calc
      w s ≤ (1 + s ^ 2) * (k L * Real.exp (-t)) := mul_le_mul_of_nonneg_left hkernel (by positivity)
      _ ≤ (34 * (1 + L ^ 2) * Real.exp (t / 2)) * (k L * Real.exp (-t)) := by
        exact mul_le_mul_of_nonneg_right hw'' (mul_nonneg (hkp L).le (Real.exp_pos _).le)
      _ = 34 * (1 + L ^ 2) * k L * Real.exp (t / 2 + -t) := by rw [Real.exp_add]; ring
      _ = _ := by
        rw [show t / 2 + -t = L / 2 + (-1 / 2) * s by dsimp [t]; ring, Real.exp_add]
        dsimp [M]
        ring
  have hM : IntegrableOn (fun s : ℝ => M * Real.exp ((-1 / 2) * s)) (Ioi L) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) L).const_mul M
  have hwright : IntegrableOn w (Ioi L) := by
    apply hM.mono'
    · exact (by fun_prop : Continuous w).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      simpa only [Real.norm_of_nonneg (show 0 ≤ w s by dsimp [w]; positivity)] using hhPt s hs
  have hupper_int : (∫ s in Ioi L, w s) ≤ 68 * (1 + L ^ 2) * besselKZero u := by
    calc
      _ ≤ ∫ s in Ioi L, M * Real.exp ((-1 / 2) * s) :=
        setIntegral_mono_on hwright hM measurableSet_Ioi hhPt
      _ = 68 * (1 + L ^ 2) * k L := by
        rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0)]
        dsimp [M]
        rw [show (-1 / 2 : ℝ) * L = -(L / 2) by ring, Real.exp_neg]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcentral (by positivity)
  have hlog : 0 ≤ logPlus (1 / u) := le_max_left _ _
  have hsize : 1 + L ^ 2 ≤ 9 * (1 + (logPlus (1 / u)) ^ 2) := by
    dsimp [L]
    nlinarith only [sq_nonneg (logPlus (1 / u) - 2), sq_nonneg (logPlus (1 / u))]
  change (∫ s in Ioi (0 : ℝ), w s) ≤ _
  rw [← hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hwleft hwright]
  calc
    _ ≤ 69 * (1 + L ^ 2) * besselKZero u := by linarith only [hlower_int, hupper_int]
    _ ≤ _ := by
      have dh := mul_le_mul_of_nonneg_right hsize (besselKZero_nonneg u)
      nlinarith only [dh]

private theorem bridge_law_of_cosines {x z y : ℂ} (hxy : x ≠ y) :
    ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 + ‖z - y‖ ^ 2 -
      2 * (‖x - y‖ * ‖z - y‖) * Real.cos (bridgePhi x z y) := by
  have ha : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hcos := Complex.norm_mul_cos_arg ((z - y) / (x - y))
  rw [norm_div] at hcos
  have hcos' : ‖z - y‖ * Real.cos (bridgePhi x z y) =
      ‖x - y‖ * (((z - y) / (x - y)).re) := by
    dsimp [bridgePhi]
    calc
      _ = ‖x - y‖ * ((‖z - y‖ / ‖x - y‖) * Real.cos (((z - y) / (x - y)).arg)) := by
        field_simp
      _ = _ := by rw [hcos]
  have hre : ‖x - y‖ * ‖z - y‖ * Real.cos (bridgePhi x z y) =
      (z - y).re * (x - y).re + (z - y).im * (x - y).im := by
    rw [mul_assoc, hcos', ← mul_assoc, ← pow_two, Complex.div_re, Complex.normSq_eq_norm_sq]
    field_simp
  rw [mul_assoc, hre]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

private theorem besselKernel_integral_univ (u : ℝ) :
    (∫ s : ℝ, Real.exp (-u * Real.cosh s)) = 2 * besselKZero u := by
  simpa only [Real.cosh_abs, besselKZero] using
    (integral_comp_abs (f := fun s : ℝ => Real.exp (-u * Real.cosh s)))

/-- The pointwise occupation identity (3.1) for arbitrary bridge endpoints. -/
theorem bridgeCoefficient_eq_occupation_density {h : ℝ} {x z y : ℂ}
    (hh : 0 < h) (hy : y ∉ segment ℝ x z) :
    bridgeCoefficient h x z y = (1 / (2 * Real.pi)) *
      ∫ s in Ioo (0 : ℝ) h, heatKernel s x y * heatKernel (h - s) y z / heatKernel h x z := by
  have hx : x ≠ y := by
    intro hxy
    apply hy
    rw [← hxy]
    exact left_mem_segment ℝ x z
  have hz : z ≠ y := by
    intro hzy
    apply hy
    rw [← hzy]
    exact right_mem_segment ℝ x z
  set r := ‖x - y‖ with hr_def
  set q := ‖z - y‖ with hq_def
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hq : 0 < q := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hpi := Real.pi_pos
  let a (t : ℝ) := r * Real.exp t
  let f (t : ℝ) := h * a t / (a t + q)
  let d (t : ℝ) := h * a t * q / (a t + q) ^ 2
  have ap (t : ℝ) : 0 < a t := by dsimp [a]; positivity
  have den (t : ℝ) : 0 < a t + q := add_pos (ap t) hq
  have der (t : ℝ) : HasDerivAt f (d t) t := by
    have ha : HasDerivAt a (a t) t := by
      simpa [a] using (Real.hasDerivAt_exp t).const_mul r
    have hf := (ha.const_mul h).div (ha.add_const q) (den t).ne'
    convert hf using 1
    dsimp [d, a]
    ring
  have fm : Monotone f := by
    apply monotone_of_hasDerivAt_nonneg fun t => der t
    intro t
    dsimp [d]
    positivity
  have fim : f '' (univ : Set ℝ) = Ioo 0 h := by
    ext s
    constructor
    · rintro ⟨t, -, rfl⟩
      change 0 < f t ∧ f t < h
      constructor
      · exact div_pos (mul_pos hh (ap t)) (den t)
      · apply (div_lt_iff₀ (den t)).2
        nlinarith [mul_pos hh hq]
    · intro hs
      have hs0 : 0 < s := hs.1
      have hsh : 0 < h - s := sub_pos.mpr hs.2
      let b := s * q / (r * (h - s))
      have hb : 0 < b := by dsimp [b]; positivity
      refine ⟨Real.log b, mem_univ _, ?_⟩
      have ha : a (Real.log b) = s * q / (h - s) := by
        rw [show a (Real.log b) = r * Real.exp (Real.log b) from rfl, Real.exp_log hb]
        dsimp [b]
        field_simp <;> ring
      have hden := (den (Real.log b)).ne'
      rw [ha] at hden
      dsimp [f]
      rw [ha]
      field_simp
      <;> ring
  rw [← fim, integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
    (fun t _ => (der t).hasDerivWithinAt) (fm.monotoneOn _)]
  have hcalc (t : ℝ) :
      d t • (heatKernel (f t) x y * heatKernel (h - f t) y z / heatKernel h x z) =
        (Real.exp (-bridgeU h x z y * Real.cos (bridgePhi x z y)) / (2 * Real.pi)) *
          Real.exp (-bridgeU h x z y * Real.cosh t) := by
    have hft : 0 < f t := div_pos (mul_pos hh (ap t)) (den t)
    have hrem : h - f t = h * q / (a t + q) := by
      apply (eq_div_iff (den t).ne').2
      dsimp [f]
      rw [sub_mul, div_mul_cancel₀ _ (den t).ne']
      ring
    have hfr : 0 < h - f t := by rw [hrem]; positivity
    have hcos := bridge_law_of_cosines (z := z) hx
    rw [← hr_def, ← hq_def] at hcos
    have hexp :
        -(r ^ 2) / (2 * f t) + -(q ^ 2) / (2 * (h - f t)) - (-‖x - z‖ ^ 2 / (2 * h)) =
          -(r * q / h) * Real.cos (bridgePhi x z y) - (r * q / h) * Real.cosh t := by
      have het : 0 < Real.exp t := Real.exp_pos _
      rw [hcos, hrem, Real.cosh_eq, Real.exp_neg]
      dsimp [f, a]
      field_simp
      <;> ring
    simp only [smul_eq_mul, heatKernel, ← hr_def, norm_sub_rev y z, ← hq_def,
      show bridgeU h x z y = r * q / h from rfl]
    have hfac : d t * ((2 * Real.pi * f t)⁻¹ * (2 * Real.pi * (h - f t))⁻¹ /
        (2 * Real.pi * h)⁻¹) = (2 * Real.pi)⁻¹ := by
      have hd : d t = f t * (h - f t) / h := by
        rw [hrem]
        dsimp [d, f]
        field_simp [(den t).ne', hh.ne'] <;> ring
      rw [hd]
      field_simp [hft.ne', hfr.ne', hh.ne', hpi.ne'] <;> ring
    calc
      _ = (d t * ((2 * Real.pi * f t)⁻¹ * (2 * Real.pi * (h - f t))⁻¹ /
          (2 * Real.pi * h)⁻¹)) *
          Real.exp (-(r ^ 2) / (2 * f t) + -(q ^ 2) / (2 * (h - f t)) -
            (-‖x - z‖ ^ 2 / (2 * h))) := by
              rw [Real.exp_sub, Real.exp_add]
              ring
      _ = _ := by
        rw [hfac, hexp, sub_eq_add_neg, Real.exp_add]
        ring
  simp_rw [hcalc, setIntegral_univ, integral_const_mul, besselKernel_integral_univ]
  unfold bridgeCoefficient
  field_simp
  <;> ring

private theorem volume_complex_segment (x z : ℂ) : volume (segment ℝ x z) = 0 := by
  by_cases he : x = z
  · subst z
    simp [segment_same]
  · let S : Submodule ℝ ℂ := ℝ ∙ (z - x)
    have hdim : Module.finrank ℝ S = 1 := finrank_span_singleton (sub_ne_zero.mpr (Ne.symm he))
    have hproper : S ≠ ⊤ := by
      intro h
      rw [h] at hdim
      have hf : Module.finrank ℝ ℂ = 1 := by simpa using hdim
      rw [Complex.finrank_real_complex] at hf
      norm_num at hf
    have hnull : volume (S : Set ℂ) = 0 := Measure.addHaar_submodule volume S hproper
    have hsub : segment ℝ x z ⊆ (fun y => y - x) ⁻¹' (S : Set ℂ) := by
      intro y hy
      obtain ⟨a, b, ha, hb, hsum, rfl⟩ := hy
      change a • x + b • z - x ∈ S
      have hz : z - x ∈ S := Submodule.subset_span (by simp)
      have hvec : a • x + b • z - x = b • (z - x) := by
        calc
          _ = a • x + b • z - (a + b) • x := by rw [hsum, one_smul]
          _ = _ := by rw [add_smul, smul_sub]; abel
      rw [hvec]
      exact S.smul_mem b hz
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    simp_rw [sub_eq_add_neg]
    rw [measure_preimage_add_right, hnull]

/-- The mass of a bridge coefficient depends on the duration alone, (3.2). -/
theorem integral_bridgeCoefficient {h : ℝ} (hh : 0 < h) (x z : ℂ) :
    (∫ y : ℂ, bridgeCoefficient h x z y) = h / (2 * Real.pi) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 h)
  let g (s : ℝ) (y : ℂ) := heatKernel s x y * heatKernel (h - s) y z / heatKernel h x z
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp [g, Function.uncurry, heatKernel]
    fun_prop
  have hss : ∀ᵐ s ∂μ, s ∈ Ioo 0 h := ae_restrict_mem measurableSet_Ioo
  have hrow (s : ℝ) (hs : s ∈ Ioo 0 h) : (∫ y : ℂ, g s y) = 1 := by
    dsimp [g]
    simp_rw [heatKernel_bridge_factorization hs.1 hs.2]
    exact integral_heatKernel (div_pos (mul_pos hs.1 (sub_pos.mpr hs.2)) hh) _
  have hrows_int (s : ℝ) (hs : s ∈ Ioo 0 h) : Integrable (g s) := by
    by_cases hn : Integrable (g s)
    · exact hn
    · exfalso
      have hvalue := hrow s hs
      rw [integral_undef hn] at hvalue
      exact zero_ne_one hvalue
  have hrows_norm : (fun s : ℝ => ∫ y : ℂ, ‖g s y‖) =ᵐ[μ] fun _ => 1 := by
    filter_upwards [hss] with s hs
    have hpos (y : ℂ) : 0 ≤ g s y := by
      dsimp [g]
      exact (div_pos (mul_pos (heatKernel_pos hs.1 x y)
        (heatKernel_pos (sub_pos.mpr hs.2) y z)) (heatKernel_pos hh x z)).le
    simpa only [Real.norm_of_nonneg (hpos _)] using hrow s hs
  have hprod : Integrable (Function.uncurry g) (μ.prod volume) := by
    apply (integrable_prod_iff hg_meas.aestronglyMeasurable).2
    constructor
    · exact hss.mono hrows_int
    · have hi : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
        exact integrableOn_const (ne_of_lt measure_Ioo_lt_top)
      exact hi.congr hrows_norm.symm
  have hy : ∀ᵐ y : ℂ, y ∉ segment ℝ x z := by
    apply ae_iff.2
    simpa using volume_complex_segment x z
  calc
    _ = ∫ y : ℂ, (1 / (2 * Real.pi)) * ∫ s, g s y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hy] with y hy
      exact bridgeCoefficient_eq_occupation_density hh hy
    _ = (1 / (2 * Real.pi)) * ∫ s, (∫ y : ℂ, g s y) ∂μ := by
      rw [integral_const_mul, ← integral_integral_swap hprod]
    _ = (1 / (2 * Real.pi)) * ∫ _ : ℝ, (1 : ℝ) ∂μ := by
      congr 1
      exact integral_congr_ae (hss.mono hrow)
    _ = _ := by
      dsimp [μ]
      simp [Measure.real, Real.volume_Ioo, hh.le] <;> ring

/-- The bridge occupation coefficient is integrable over the plane. -/
theorem integrable_bridgeCoefficient {h : ℝ} (hh : 0 < h) (x z : ℂ) :
    Integrable (bridgeCoefficient h x z) := by
  by_cases hn : Integrable (bridgeCoefficient h x z)
  · exact hn
  · exfalso
    have hvalue := integral_bridgeCoefficient hh x z
    rw [integral_undef hn] at hvalue
    exact (ne_of_gt (div_pos hh (by positivity : 0 < 2 * Real.pi))) hvalue.symm

/-- A straight closing segment has planar volume zero. -/
theorem ae_off_bridge_segment (x z : ℂ) : ∀ᵐ y : ℂ, y ∉ segment ℝ x z := by
  exact ae_iff.2 (by simpa using volume_complex_segment x z)

private theorem integrable_logPlus_ratio {a : ℝ} (ha : 0 < a) (v : ℂ) :
    Integrable (fun y : ℂ => logPlus (a / ‖y - v‖)) := by
  apply (integrable_reciprocalDiskProfile ha v).mono'
  · unfold logPlus
    have hm : Measurable (fun y : ℂ => max 0 (Real.log (a / ‖y - v‖))) := by fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards with y
    rw [Real.norm_of_nonneg (show 0 ≤ logPlus (a / ‖y - v‖) from le_max_left _ _)]
    exact logPlus_ratio_le_profile ha (y - v)

/-- Lemma 3.3(a), the common-duration coefficient mass over a measurable set of finite area.
For area zero the right-hand side is zero, using Lean's total real division. -/
theorem bridgeCoefficient_small_set_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (T : ℕ) (x z : Fin T → ℂ) (E : Set ℂ),
      0 < h → MeasurableSet E → volume E ≠ ⊤ →
      let α := (volume E).toReal
      (∫ y in E, ∑ i, bridgeCoefficient h (x i) (z i) y) ≤
        C * T * α * (1 + logPlus (Real.pi * h / α)) := by
  obtain ⟨C, hC, hbound⟩ := bridgeCoefficient_endpoint_log_bound
  refine ⟨5 * C, by positivity, ?_⟩
  intro h T x z E hh hE hfinite
  by_cases he : volume E = 0
  · rw [Measure.restrict_eq_zero.mpr he]
    simp [he]
  let α := (volume E).toReal
  let L := logPlus (Real.pi * h / α)
  let a := Real.sqrt h
  have ha : 0 < a := Real.sqrt_pos.2 hh
  have hα : 0 < α := ENNReal.toReal_pos he hfinite
  have hL : 0 ≤ L := le_max_left _ _
  have ha2 : a ^ 2 = h := Real.sq_sqrt hh.le
  have hlog (v : ℂ) : (∫ y in E, logPlus (a / ‖y - v‖)) ≤ 2 * α * (1 + L) := by
    simpa only [ha2] using integral_logPlus_ratio_on_set ha v E he hfinite
  have hone : IntegrableOn (fun _ : ℂ => (1 : ℝ)) E := integrableOn_const hfinite
  have hlogint (v : ℂ) : IntegrableOn (fun y : ℂ => logPlus (a / ‖y - v‖)) E :=
    (integrable_logPlus_ratio ha v).integrableOn
  have hpoint (i : Fin T) : (∫ y in E, bridgeCoefficient h (x i) (z i) y) ≤
      5 * C * α * (1 + L) := by
    calc
      _ ≤ ∫ y in E, C * (1 + logPlus (a / ‖y - x i‖) + logPlus (a / ‖y - z i‖)) := by
        apply integral_mono_ae (integrable_bridgeCoefficient hh _ _).integrableOn
          (((hone.add (hlogint (x i))).add (hlogint (z i))).const_mul C)
        exact ae_restrict_of_ae ((ae_off_bridge_segment (x i) (z i)).mono
          fun y hy => hbound h (x i) (z i) y hh hy)
      _ = C * (α + (∫ y in E, logPlus (a / ‖y - x i‖)) + ∫ y in E, logPlus (a / ‖y - z i‖)) := by
        have hpair : IntegrableOn (fun y : ℂ => 1 + logPlus (a / ‖y - x i‖)) E :=
          hone.add (hlogint (x i))
        rw [integral_const_mul, integral_add hpair (hlogint (z i)),
          integral_add hone (hlogint (x i)), integral_const, measureReal_restrict_apply_univ]
        simp [α, Measure.real]
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left (hlog (x i)) hC.le,
          mul_le_mul_of_nonneg_left (hlog (z i)) hC.le,
          mul_nonneg (mul_nonneg hC.le hα.le) hL]
  change (∫ y in E, ∑ i, bridgeCoefficient h (x i) (z i) y) ≤ (5 * C) * T * α * (1 + L)
  rw [integral_finset_sum _ (fun i _ => (integrable_bridgeCoefficient hh (x i) (z i)).integrableOn)]
  calc
    _ ≤ ∑ _ : Fin T, 5 * C * α * (1 + L) := Finset.sum_le_sum fun i _ => hpoint i
    _ = _ := by simp; ring

/-- Integrability and Lemma 3.3(b)'s mass bound for the logarithmically weighted coefficient. -/
theorem bridgeCoefficient_log_weighted_integrable_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (x z : ℂ), 0 < h →
      Integrable (fun y : ℂ => bridgeCoefficient h x z y *
        (1 + (logPlus (1 / bridgeU h x z y)) ^ 2)) ∧
      (∫ y : ℂ, bridgeCoefficient h x z y *
        (1 + (logPlus (1 / bridgeU h x z y)) ^ 2)) ≤ C * h := by
  obtain ⟨C, hC, hbound⟩ := bridgeCoefficient_endpoint_log_bound
  refine ⟨(2 * Real.pi)⁻¹ + (124 * C) * (4 * Real.pi), by positivity, ?_⟩
  intro h x z hh
  let a := Real.sqrt h
  have ha : 0 < a := Real.sqrt_pos.2 hh
  let c (y : ℂ) := bridgeCoefficient h x z y
  let R (y : ℂ) := reciprocalDiskProfile a (y - x) + reciprocalDiskProfile a (y - z)
  have hi1 := integrable_reciprocalDiskProfile ha x
  have hi2 := integrable_reciprocalDiskProfile ha z
  have hRi : Integrable R := hi1.add hi2
  have hci : Integrable c := integrable_bridgeCoefficient hh x z
  have hdom (y : ℂ) (hy : y ∉ segment ℝ x z) :
      c y * (1 + (logPlus (1 / bridgeU h x z y)) ^ 2) ≤ c y + (124 * C) * R y := by
    have hx : y ≠ x := by intro he; apply hy; rw [he]; exact left_mem_segment ℝ x z
    have hz : y ≠ z := by intro he; apply hy; rw [he]; exact right_mem_segment ℝ x z
    have hxn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have hzn : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    let X := logPlus (a / ‖y - x‖)
    let Z := logPlus (a / ‖y - z‖)
    let L := logPlus (1 / bridgeU h x z y)
    have hX : 0 ≤ X := le_max_left _ _
    have hZ : 0 ≤ Z := le_max_left _ _
    have hL : 0 ≤ L := le_max_left _ _
    have harg : 1 / bridgeU h x z y = (a / ‖y - x‖) * (a / ‖y - z‖) := by
      rw [bridgeU, norm_sub_rev x y, norm_sub_rev z y, div_mul_div_comm]
      dsimp [a]
      rw [Real.mul_self_sqrt hh.le]
      field_simp
    have hsum : L ≤ X + Z := by
      dsimp [L, X, Z]
      rw [harg]
      exact logPlus_mul_le (div_pos ha hxn) (div_pos ha hzn)
    have hcoef : c y ≤ C * (1 + X + Z) := hbound h x z y hh hy
    have hc0 : 0 ≤ c y := bridgeCoefficient_nonneg h x z y
    have hL2 : L ^ 2 ≤ (X + Z) ^ 2 := by gcongr
    have hpoly : (X + Z) ^ 2 + (X + Z) ^ 3 ≤ 4 * ((X ^ 2 + X ^ 3) + (Z ^ 2 + Z ^ 3)) := by
      nlinarith only [sq_nonneg (X - Z), mul_nonneg (add_nonneg hX hZ) (sq_nonneg (X - Z)),
        sq_nonneg X, sq_nonneg Z]
    have hpX : X ^ 2 + X ^ 3 ≤ 31 * reciprocalDiskProfile a (y - x) :=
      logPlus_square_cube_le_profile ha (y - x)
    have hpZ : Z ^ 2 + Z ^ 3 ≤ 31 * reciprocalDiskProfile a (y - z) :=
      logPlus_square_cube_le_profile ha (y - z)
    change c y * (1 + L ^ 2) ≤ _
    calc
      _ = c y + c y * L ^ 2 := by ring
      _ ≤ c y + c y * (X + Z) ^ 2 := add_le_add (le_rfl : c y ≤ c y) (mul_le_mul_of_nonneg_left hL2 hc0)
      _ ≤ c y + C * (1 + X + Z) * (X + Z) ^ 2 :=
        add_le_add (le_rfl : c y ≤ c y) (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
      _ = c y + C * ((X + Z) ^ 2 + (X + Z) ^ 3) := by ring
      _ ≤ c y + C * (4 * ((X ^ 2 + X ^ 3) + (Z ^ 2 + Z ^ 3))) := by gcongr
      _ ≤ _ := by
        dsimp [R]
        nlinarith only [mul_le_mul_of_nonneg_left hpX hC.le, mul_le_mul_of_nonneg_left hpZ hC.le]
  constructor
  · have hweight : Measurable (fun y : ℂ => 1 + (logPlus (1 / bridgeU h x z y)) ^ 2) := by
      unfold logPlus bridgeU
      fun_prop
    apply (hci.add (hRi.const_mul (124 * C))).mono'
      (hci.aestronglyMeasurable.mul hweight.aestronglyMeasurable)
    filter_upwards [ae_off_bridge_segment x z] with y hy
    change ‖c y * (1 + (logPlus (1 / bridgeU h x z y)) ^ 2)‖ ≤ c y + (124 * C) * R y
    have hn : 0 ≤ c y * (1 + (logPlus (1 / bridgeU h x z y)) ^ 2) :=
      mul_nonneg (bridgeCoefficient_nonneg h x z y) (by positivity)
    rw [Real.norm_of_nonneg hn]
    exact hdom y hy
  · calc
      _ ≤ ∫ y : ℂ, c y + (124 * C) * R y := by
        apply integral_mono_of_nonneg _ (hci.add (hRi.const_mul _)) ((ae_off_bridge_segment x z).mono hdom)
        exact ae_of_all _ fun y => mul_nonneg (bridgeCoefficient_nonneg h x z y) (by positivity)
      _ = _ := by
        change (∫ y : ℂ, c y + (124 * C) * R y) = _
        rw [integral_add hci (hRi.const_mul _), integral_const_mul,
          show (∫ y : ℂ, c y) = h / (2 * Real.pi) from integral_bridgeCoefficient hh x z]
        dsimp [R]
        rw [integral_add hi1 hi2, integral_reciprocalDiskProfile ha x, integral_reciprocalDiskProfile ha z,
          show a ^ 2 = h from Real.sq_sqrt hh.le]
        ring

/-- Lemma 3.3(b), the global logarithmically weighted bridge coefficient estimate. -/
theorem bridgeCoefficient_log_weighted_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℝ) (x z : ℂ), 0 < h →
      (∫ y : ℂ, bridgeCoefficient h x z y *
        (1 + (logPlus (1 / bridgeU h x z y)) ^ 2)) ≤ C * h := by
  obtain ⟨C, hC, h⟩ := bridgeCoefficient_log_weighted_integrable_bound
  exact ⟨C, hC, fun t x z ht => (h t x z ht).2⟩

end BrownianWinding
