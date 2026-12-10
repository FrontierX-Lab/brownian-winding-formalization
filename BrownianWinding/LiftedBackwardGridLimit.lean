import BrownianWinding.BackwardTestLimit
import BrownianWinding.LiftedBackwardChartTaylor
import BrownianWinding.PathContinuity
import BrownianWinding.StoppedLiftedBackwardGrid
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Algebra.Order.Field

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

private def annularScale (m : ℕ) : ℝ := (m : ℝ) + 1

private theorem annularScale_pos (m : ℕ) : 0 < annularScale m := by dsimp [annularScale]; positivity

private def annularEvent (h : ℝ) (x y : ℂ) (m : ℕ) : Set PlanarPath :=
  {w | ∀ t : unitInterval,
    1 / annularScale m ≤ ‖translatedMotion h x w t - y‖ ∧ ‖translatedMotion h x w t - y‖ ≤ annularScale m}

private theorem measurableSet_annularEvent (h : ℝ) (x y : ℂ) (m : ℕ) :
    MeasurableSet (annularEvent h x y m) := by
  have hEq : annularEvent h x y m = ⋂ t : unitInterval,
      (fun w : PlanarPath => ‖translatedMotion h x w t - y‖) ⁻¹' Icc (1 / annularScale m) (annularScale m) := by
    ext w
    simp [annularEvent]
  rw [hEq]
  apply IsClosed.measurableSet
  refine isClosed_iInter fun t => isClosed_Icc.preimage ?_
  change Continuous (fun w : PlanarPath => ‖x + Real.sqrt h • w t - y‖)
  exact ((continuous_const.add ((continuous_eval_const t).const_smul (Real.sqrt h))).sub continuous_const).norm

private theorem monotone_annularEvent (h : ℝ) (x y : ℂ) : Monotone (annularEvent h x y) := by
  intro m n hmn w hw t
  have hScale : annularScale m ≤ annularScale n := by
    dsimp [annularScale]
    exact add_le_add (by exact_mod_cast hmn) le_rfl
  exact ⟨(one_div_le_one_div_of_le (annularScale_pos m) hScale).trans (hw t).1,
    (hw t).2.trans hScale⟩

private theorem ae_mem_iUnion_annularEvent {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) :
    ∀ᵐ w ∂μ, w ∈ ⋃ m, annularEvent h x y m := by
  filter_upwards [translatedMotion_ae_avoids_point hμ hh hxy] with w hw
  obtain ⟨ε, hε, M, _, hBounds⟩ := exists_annulus_of_not_mem_pathTrace (translatedMotion h x w) hw
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / ε) M)
  have hm' : max (1 / ε) M ≤ annularScale m := hm.le.trans (by dsimp [annularScale]; linarith)
  have hLower : 1 / annularScale m ≤ ε := (div_le_iff₀ (annularScale_pos m)).2 (by
    rw [mul_comm]
    exact (div_le_iff₀ hε).1 ((le_max_left _ _).trans hm'))
  exact mem_iUnion.2 ⟨m, fun t => ⟨hLower.trans (hBounds t).1.le,
    (hBounds t).2.le.trans ((le_max_right _ _).trans hm')⟩⟩

private theorem tendsto_measureReal_annularEvent_compl {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) :
    Tendsto (fun m : ℕ => μ.real (annularEvent h x y m)ᶜ) atTop (𝓝 0) := by
  letI := hμ.probability
  have hNull : μ ((⋃ m, annularEvent h x y m)ᶜ) = 0 :=
    ae_iff.1 (ae_mem_iUnion_annularEvent hμ hh hxy)
  have hAnti : Antitone (fun m => (annularEvent h x y m)ᶜ) :=
    fun _ _ hmn => compl_subset_compl.2 (monotone_annularEvent h x y hmn)
  have hLim := tendsto_measure_iInter_atTop (μ := μ)
    (fun m => (measurableSet_annularEvent h x y m).compl.nullMeasurableSet) hAnti
    ⟨0, measure_ne_top μ _⟩
  rw [← compl_iUnion, hNull] at hLim
  simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLim

private theorem tendsto_lifted_backward_grid_error (h A D : ℝ) (hh : 0 ≤ h) :
    Tendsto (fun n : ℕ => (n : ℝ) * (A * (Real.sqrt (h / n)) ^ 3 + D * (h / n) ^ 2)) atTop (𝓝 0) := by
  let v (n : ℕ) := h / (n : ℝ)
  have hv : Tendsto v atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [v, div_eq_mul_inv, mul_zero] using H.const_mul h
  have hSqrt : Tendsto (fun n : ℕ => Real.sqrt (v n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hv
  have hLim : Tendsto (fun n : ℕ => h * (A * Real.sqrt (v n) + D * v n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using ((hSqrt.const_mul A).add (hv.const_mul D)).const_mul h
  refine hLim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hn)
  have hV : 0 ≤ v n := div_nonneg hh (Nat.cast_nonneg n)
  have hMul : (n : ℝ) * v n = h := by dsimp [v]; exact mul_div_cancel₀ _ hn'
  change h * (A * Real.sqrt (v n) + D * v n) = (n : ℝ) * (A * Real.sqrt (v n) ^ 3 + D * v n ^ 2)
  rw [pow_succ _ 2, Real.sq_sqrt hV]
  calc
    _ = ((n : ℝ) * v n) * (A * Real.sqrt (v n) + D * v n) := by rw [hMul]
    _ = _ := by ring

private theorem norm_integral_lifted_backward_grid_step_total {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (ξ : ℝ) {q h ε M : ℝ} (hq : 0 < q) (hh : 0 < h) (hε : 0 < ε) :
    ∃ A ≥ 0, ∃ D ≥ 0, ∀ n : ℕ, 0 < n → ∀ x y : ℂ,
      ‖(∫ w, stoppedLiftedGridValue (liftedBackwardTest ξ q h) h y ε M n n (translatedMotion h x w) ∂μ) -
        liftedBackwardTest ξ q h (0, x - y, 0)‖ ≤
        (n : ℝ) * (A * (Real.sqrt (h / n)) ^ 3 + D * (h / n) ^ 2) := by
  obtain ⟨K, _, hK⟩ := exists_liftedBackwardTest_bound ξ hq hh.le
  obtain ⟨A, hA, D, hD, hStep⟩ := exists_liftedBackwardChartIncrement_gaussian_bound
    (M := M) ξ hq hh.le hε
  refine ⟨A, hA, D, hD, ?_⟩
  intro n hn x y
  let v := (h / (n : ℝ)).toNNReal
  have hv : (v : ℝ) = h / (n : ℝ) := Real.coe_toNNReal _ (by positivity)
  let C := A * (Real.sqrt (h / (n : ℝ))) ^ 3 + D * (h / (n : ℝ)) ^ 2
  have hLocal (j : ℕ) (hj : j < n) (z : ℂ) (hz : ε ≤ ‖z‖) (hZM : ‖z‖ ≤ M) (θ : ℝ) :
      ‖∫ d, liftedGridChartChange (liftedBackwardTest ξ q h) h n j z θ d ∂gaussianIncrement v‖ ≤ C := by
    have hScaledTime := congrArg (fun s : ℝ => h * s) (unitTimeGrid_succ_sub hj)
    have hTime : h * (unitTimeGrid n (j + 1) : ℝ) - (v : ℝ) = h * (unitTimeGrid n j : ℝ) := by
      simp only [mul_sub, div_eq_mul_inv, one_mul] at hScaledTime
      rw [hv, div_eq_mul_inv]
      linarith only [hScaledTime]
    have ht0 : 0 ≤ h * (unitTimeGrid n (j + 1) : ℝ) - (v : ℝ) := by
      rw [hTime]
      exact mul_nonneg hh.le (unitTimeGrid n j).2.1
    have htH : h * (unitTimeGrid n (j + 1) : ℝ) ≤ h :=
      mul_le_of_le_one_right hh.le (unitTimeGrid n (j + 1)).2.2
    have hStepBound := hStep v (h * (unitTimeGrid n (j + 1) : ℝ)) ht0 htH z θ hz hZM
    simp only [liftedBackwardChartIncrement, hTime] at hStepBound
    simpa only [liftedGridChartChange, hv, C] using hStepBound
  have hGrid := norm_integral_stoppedLiftedGridValue_sub_initial_le_sum hμ
    (measurable_liftedBackwardTest ξ q h) hh.le x y ε M K n (fun _ => C) hK
    (fun _ _ => by dsimp [C]; positivity) hLocal
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, C] using hGrid

/-- The true translated Wiener endpoint has the complex backward test expectation.
All grid-localization parameters disappear in the terminal limit. -/
theorem integral_liftedBackwardTest_terminal {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (ξ : ℝ) {q h : ℝ} (hq : 0 < q) (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) :
    (∫ w, liftedBackwardTest ξ q h
        (h, translatedMotion h x w 1 - y, angularIncrement (translatedMotion h x w) y) ∂μ) =
      liftedBackwardTest ξ q h (0, x - y, 0) := by
  letI := hμ.probability
  let B := liftedBackwardTest ξ q h
  let W := translatedMotion h x
  let A := annularEvent h x y
  let F (m n : ℕ) (w : PlanarPath) :=
    stoppedLiftedGridValue B h y (1 / annularScale m) (annularScale m) n n (W w)
  let f (w : PlanarPath) := B (h, W w 1 - y, angularIncrement (W w) y)
  let c := B (0, x - y, 0)
  have hB : Measurable B := measurable_liftedBackwardTest ξ q h
  have hW : Measurable W := measurable_translatedMotion h x
  obtain ⟨K, _, hK⟩ := exists_liftedBackwardTest_bound ξ hq hh.le
  have hFm (m n : ℕ) : AEStronglyMeasurable (F m n) μ :=
    ((measurable_stoppedLiftedGridValue hB h y _ _ n n).comp hW).aestronglyMeasurable
  have hfm : AEStronglyMeasurable f μ := (hB.comp (measurable_const.prodMk
    ((((ContinuousMap.measurable_eval 1).comp hW).sub measurable_const).prodMk
      (measurable_angularIncrement_joint.comp (hW.prodMk measurable_const))))).aestronglyMeasurable
  have hFb (m n : ℕ) (w : PlanarPath) : ‖F m n w‖ ≤ K := by
    apply hK
    exact ⟨mul_nonneg hh.le (unitTimeGrid n _).2.1,
      mul_le_of_le_one_right hh.le (unitTimeGrid n _).2.2⟩
  have hfb (w : PlanarPath) : ‖f w‖ ≤ K := hK h ⟨hh.le, le_rfl⟩ _ _
  have hPath (m : ℕ) (w : PlanarPath) (hw : w ∈ A m) :
      Tendsto (fun n => F m n w) atTop (𝓝 (f w)) := by
    have hAvoid : y ∉ pathTrace (W w) := by
      rintro ⟨t, ht⟩
      have h := (hw t).1
      rw [ht, sub_self, norm_zero] at h
      exact (not_le_of_gt (one_div_pos.2 (annularScale_pos m))) h
    have hAngle := eventually_annularGridStop_angle_eq_angularIncrement (W w) hAvoid _ _ hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), hAngle] with n hn hArg
    have hStop := annularGridStop_eq_last_of_forall_mem (W w) y _ _ n hw
    have hLift : liftedGridAngle y n n (W w) = angularIncrement (W w) y := by
      rw [hStop] at hArg
      exact hArg
    have hLastTime : h * (unitTimeGrid n n : ℝ) = h := by
      rw [unitTimeGrid_last hn]
      exact mul_one h
    simp only [F, stoppedLiftedGridValue, hStop, min_self, liftedGridValue, hLift, f]
    rw [hLastTime, unitTimeGrid_last hn]
  have hMean (m : ℕ) : Tendsto (fun n => ∫ w, F m n w ∂μ) atTop (𝓝 c) := by
    obtain ⟨R, _, D, _, hM⟩ := norm_integral_lifted_backward_grid_step_total
      hμ ξ hq hh (M := annularScale m) (one_div_pos.2 (annularScale_pos m))
    apply tendsto_iff_norm_sub_tendsto_zero.2
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
      (tendsto_lifted_backward_grid_error h R D hh.le)
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact hM n hn x y
  exact integral_eq_of_stopped_grid_limits μ A (measurableSet_annularEvent h x y)
    K F f c hFm hfm hFb hfb hPath hMean (tendsto_measureReal_annularEvent_compl hμ hh hxy)

/-- The transformed marginal of the true real angular lift, at either sign of the frequency. -/
theorem liftedEndpoint_power_laplace_fourier_transform {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (ξ : ℝ) {q h : ℝ} (hq : 0 < q) (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) :
    (∫ w, let W := translatedMotion h x w
      (↑(‖W 1 - y‖ ^ |ξ| * Real.exp (-(q * ‖W 1 - y‖ ^ 2))) : ℂ) *
        Complex.exp ((↑(ξ * angularIncrement W y) : ℂ) * Complex.I) ∂μ) =
      (‖x - y‖ ^ |ξ| * squaredBesselLaplaceTest (2 * (|ξ| + 1)) q h 0 (‖x - y‖ ^ 2) : ℝ) := by
  simpa [liftedBackwardTest, squaredBesselLaplaceTest_terminal] using
    integral_liftedBackwardTest_terminal hμ ξ hq hh hxy

/-- The same identity in the closed form used to identify the Bessel kernel. -/
theorem liftedEndpoint_power_laplace_fourier_transform_explicit
    {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) (ξ : ℝ)
    {q h : ℝ} (hq : 0 < q) (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) :
    (∫ w, let W := translatedMotion h x w
      (↑(‖W 1 - y‖ ^ |ξ| * Real.exp (-(q * ‖W 1 - y‖ ^ 2))) : ℂ) *
        Complex.exp ((↑(ξ * angularIncrement W y) : ℂ) * Complex.I) ∂μ) =
      (‖x - y‖ ^ |ξ| * ((1 + 2 * q * h) ^ (-(|ξ| + 1))) *
        Real.exp (-(q * ‖x - y‖ ^ 2) / (1 + 2 * q * h)) : ℝ) := by
  rw [liftedEndpoint_power_laplace_fourier_transform hμ ξ hq hh hxy,
    squaredBesselLaplaceTest_initial_explicit hq.le hh.le, ← mul_assoc]

#print axioms integral_liftedBackwardTest_terminal
#print axioms liftedEndpoint_power_laplace_fourier_transform
#print axioms liftedEndpoint_power_laplace_fourier_transform_explicit

end BrownianWinding
