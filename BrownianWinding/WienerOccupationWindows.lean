import BrownianWinding.EndpointIndependence
import BrownianWinding.EndpointLaw
import BrownianWinding.FirstEntranceOccupation
import BrownianWinding.GaussianSmallBalls
import BrownianWinding.WienerPrefixIndependence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.ProjIcc

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Interval

/-- Interpret the first-entrance integral estimate on a product occupation event. -/
private theorem measure_biUnion_mul_le_product_occupation {Ω T ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace T] [LinearOrder ι]
    (μ : Measure Ω) (ν : Measure T) [SFinite μ] [SFinite ν]
    (I : Finset ι) (hit : ι → Set Ω) (hHit : ∀ i, MeasurableSet (hit i))
    (occ : Set (Ω × T)) (hOcc : MeasurableSet occ) (L : ℝ≥0∞)
    (hLower : ∀ i ∈ I, μ (firstEntranceOn I hit i) * L ≤
      (μ.prod ν) (Prod.fst ⁻¹' firstEntranceOn I hit i ∩ occ)) :
    μ (⋃ i ∈ I, hit i) * L ≤ (μ.prod ν) occ := by
  have hStrip (A : Set Ω) :
      (μ.prod ν) (Prod.fst ⁻¹' A ∩ occ) = ∫⁻ w in A, ν (Prod.mk w ⁻¹' occ) ∂μ := by
    have hFst : Prod.fst ⁻¹' A = A ×ˢ (univ : Set T) := by
      ext p
      simp
    calc
      _ = ((μ.prod ν).restrict (A ×ˢ (univ : Set T))) occ := by
        rw [Measure.restrict_apply hOcc, ← hFst, inter_comm occ]
      _ = ((μ.restrict A).prod ν) occ := by
        rw [← Measure.prod_restrict, Measure.restrict_univ]
      _ = _ := Measure.prod_apply hOcc
  rw [Measure.prod_apply hOcc]
  refine measure_biUnion_mul_le_lintegral_of_firstEntrance μ I hit hHit _ L ?_
  intro i hi
  exact (hLower i hi).trans_eq (hStrip (firstEntranceOn I hit i))

/-- The evaluation of a path extended by constants outside the unit interval. -/
private noncomputable def extendedEval (p : PlanarPath × ℝ) : ℂ :=
  p.1 (Set.projIcc 0 1 zero_le_one p.2)

private theorem measurable_extendedEval : Measurable extendedEval := by
  have hProj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  have h : Continuous extendedEval :=
    continuous_eval.comp
      (continuous_fst.prodMk (hProj.comp continuous_snd))
  exact h.measurable

private theorem extendedEval_eq (w : PlanarPath) {t : ℝ} (ht : t ∈ Icc 0 1) :
    extendedEval (w, t) = w ⟨t, ht⟩ := by
  change w (Set.projIcc (0 : ℝ) 1 zero_le_one t) = w ⟨t, ht⟩
  rw [Set.projIcc_of_mem zero_le_one ht]

private def occupationEvent (y : ℂ) (r : ℝ) : Set (PlanarPath × ℝ) :=
  {p | p.2 ∈ Ioo 0 1 ∧ extendedEval p ∈ Metric.ball y r}

private theorem measurableSet_occupationEvent (y : ℂ) (r : ℝ) :
    MeasurableSet (occupationEvent y r) :=
  (measurableSet_Ioo.preimage measurable_snd).inter
    (Metric.isOpen_ball.measurableSet.preimage measurable_extendedEval)

/-- Expected unit-time occupation of a small disk separated from the start. -/
private theorem wiener_occupationEvent_upper {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {y : ℂ} (hy : y ≠ 0) {r : ℝ} (hr : 0 < r) (hr_y : 4 * r ≤ ‖y‖) :
    (μ.prod (volume : Measure ℝ)) (occupationEvent y (2 * r)) ≤
      ENNReal.ofReal (16 * r ^ 2 / ‖y‖ ^ 2) := by
  letI := hμ.probability
  let C := ENNReal.ofReal (16 * r ^ 2 / ‖y‖ ^ 2)
  rw [Measure.prod_apply_symm (measurableSet_occupationEvent y (2 * r))]
  calc
    _ ≤ ∫⁻ t, (Ioo (0 : ℝ) 1).indicator (fun _ => C) t ∂volume := by
      apply lintegral_mono
      intro t
      change μ ((fun w : PlanarPath => (w, t)) ⁻¹' occupationEvent y (2 * r)) ≤
        (Ioo (0 : ℝ) 1).indicator (fun _ => C) t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
        let u : unitInterval := ⟨t, ht.1.le, ht.2.le⟩
        have hSection : (fun w : PlanarPath => (w, t)) ⁻¹' occupationEvent y (2 * r) =
            (fun w : PlanarPath => w u) ⁻¹' Metric.ball y (2 * r) := by
          ext w
          change (t ∈ Ioo 0 1 ∧ extendedEval (w, t) ∈ Metric.ball y (2 * r)) ↔
            w u ∈ Metric.ball y (2 * r)
          rw [extendedEval_eq w u.2, and_iff_right ht]
        rw [hSection, ← Measure.map_apply (ContinuousMap.measurable_eval u)
          Metric.isOpen_ball.measurableSet, (wiener_eval_law hμ u).map_eq]
        exact gaussianIncrement_smallBall_upper (Real.toNNReal_pos.2 ht.1).ne' hy hr hr_y
      · rw [Set.indicator_of_notMem ht]
        have he : (fun w : PlanarPath => (w, t)) ⁻¹' occupationEvent y (2 * r) = ∅ := by
          ext w
          exact iff_false_intro (fun hw => ht hw.1)
        simp [he]
    _ = C := by
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
      norm_num

/-- The radius-`r` increment contributions between `r²` and `d` have a
logarithmic gain, even after translating the interval to the entrance time. -/
private theorem lintegral_inverse_window {s r d C : ℝ}
    (hr : 0 < r) (hwindow : r ^ 2 ≤ d) (hC : 0 ≤ C) :
    (∫⁻ t in Ioc (s + r ^ 2) (s + d), ENNReal.ofReal (C * (t - s)⁻¹) ∂volume) =
      ENNReal.ofReal (C * Real.log (d / r ^ 2)) := by
  have hab : s + r ^ 2 ≤ s + d := add_le_add le_rfl hwindow
  have hr' : 0 < r ^ 2 := sq_pos_of_pos hr
  have hd : 0 < d := hr'.trans_le hwindow
  have hint : IntervalIntegrable (fun t => C * (t - s)⁻¹) volume (s + r ^ 2) (s + d) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    apply continuous_const.continuousOn.mul
    apply ContinuousOn.inv₀ ((continuous_id.sub continuous_const).continuousOn)
    intro t ht
    change t - s ≠ 0
    linarith only [ht.1, hr']
  rw [← ofReal_integral_eq_lintegral_ofReal hint.1
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
        have h : 0 < t - s := by linarith [ht.1]
        exact mul_nonneg hC (inv_nonneg.mpr h.le)),
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right]
  have he (q : ℝ) : s + q - s = q := by ring
  simp only [he, integral_inv_of_pos hr' hd]

private def pathHit (y : ℂ) (r : ℝ) (t : unitInterval) : Set PlanarPath :=
  {w | w t ∈ Metric.ball y r}

private theorem measurableSet_pathHit (y : ℂ) (r : ℝ) (t : unitInterval) :
    MeasurableSet (pathHit y r t) :=
  Metric.isOpen_ball.measurableSet.preimage (ContinuousMap.measurable_eval t)

private theorem firstEntranceOn_pathHit_prefix (I : Finset unitInterval) (y : ℂ) (r : ℝ)
    (s : unitInterval) :
    (clippedPrefix s) ⁻¹' firstEntranceOn I (pathHit y r) s =
      firstEntranceOn I (pathHit y r) s :=
  clippedPrefix_preimage_firstEntranceOn I (Metric.ball y r) s

private theorem wiener_firstEntrance_window_lower {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (I : Finset unitInterval) (y : ℂ)
    {a d r : ℝ} (hd : 0 < d) (hEnd : a + d < 1) (hr : 0 < r) (hwindow : r ^ 2 ≤ d)
    (s : unitInterval) (hs : (s : ℝ) ≤ a) :
    let A := firstEntranceOn I (pathHit y r) s
    μ A * ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / 2 * Real.log (d / r ^ 2)) ≤
      (μ.prod (volume : Measure ℝ)) (Prod.fst ⁻¹' A ∩ occupationEvent y (2 * r)) := by
  letI := hμ.probability
  let A := firstEntranceOn I (pathHit y r) s
  let D := Prod.fst ⁻¹' A ∩ occupationEvent y (2 * r)
  let W := Ioc ((s : ℝ) + r ^ 2) ((s : ℝ) + d)
  let C := Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / 2
  have hA : MeasurableSet A :=
    measurableSet_firstEntranceOn I (measurableSet_pathHit y r) s
  have hD : MeasurableSet D := (hA.preimage measurable_fst).inter
    (measurableSet_occupationEvent y (2 * r))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPoint : ∀ t ∈ W,
      μ A * ENNReal.ofReal (C * (t - (s : ℝ))⁻¹) ≤
        μ ((fun w : PlanarPath => (w,t)) ⁻¹' D) := by
    intro t ht
    have ht0 : 0 < t := by linarith [s.2.1, ht.1, sq_pos_of_pos hr]
    have ht1 : t < 1 := by linarith [ht.2]
    let b : unitInterval := ⟨t, ht0.le, ht1.le⟩
    have hsb : s ≤ b := by exact (show (s : ℝ) ≤ t by linarith [ht.1, sq_pos_of_pos hr])
    let v : ℝ≥0 := ⟨t - (s : ℝ), sub_nonneg.mpr hsb⟩
    let Iw := fun w : PlanarPath => w b - w s
    let B := Metric.ball (0 : ℂ) r
    have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
    have hIw : Measurable Iw := (ContinuousMap.measurable_eval b).sub
      (ContinuousMap.measurable_eval s)
    have hLaw : μ.map Iw = gaussianIncrement v := hμ.gaussianIncrements s b hsb
    have hInd := (wiener_clippedPrefix_indep_increment hμ hsb).measure_inter_preimage_eq_mul
      A B hA hB
    change μ ((clippedPrefix s) ⁻¹' A ∩ Iw ⁻¹' B) =
      μ ((clippedPrefix s) ⁻¹' A) * μ (Iw ⁻¹' B) at hInd
    rw [firstEntranceOn_pathHit_prefix I y r s, ← Measure.map_apply hIw hB, hLaw] at hInd
    have hSub : A ∩ Iw ⁻¹' B ⊆ (fun w : PlanarPath => (w,t)) ⁻¹' D := by
      rintro w ⟨hw, hIncr⟩
      refine ⟨hw, ⟨ht0, ht1⟩, ?_⟩
      rw [extendedEval_eq w b.2]
      have hStart : dist (w s) y < r := Metric.mem_ball.mp (show w s ∈ Metric.ball y r from hw.1)
      have hIncr' : dist (w b) (w s) < r := by
        simpa [Iw, B, Metric.mem_ball, dist_eq_norm] using hIncr
      exact (dist_triangle _ _ _).trans_lt (by linarith)
    have hv : r ^ 2 ≤ (v : ℝ) := by
      change r ^ 2 ≤ t - (s : ℝ)
      linarith only [ht.1]
    have hDelta : t - (s : ℝ) ≠ 0 := by linarith [ht.1, sq_pos_of_pos hr]
    have hKernel : C * (t - (s : ℝ))⁻¹ =
        Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / (2 * (v : ℝ)) := by
      change Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / 2 * (t - (s : ℝ))⁻¹ =
        Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / (2 * (t - (s : ℝ)))
      field_simp [hDelta]
    rw [hKernel]
    calc
      _ ≤ μ A * gaussianIncrement v B := mul_le_mul_of_nonneg_left
        (gaussianIncrement_smallBall_lower hr hv) (by positivity)
      _ = _ := hInd.symm
      _ ≤ _ := measure_mono hSub
  change μ A * ENNReal.ofReal (C * Real.log (d / r ^ 2)) ≤ (μ.prod volume) D
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal (C * (t - (s : ℝ))⁻¹)) := by fun_prop
  rw [← lintegral_inverse_window hr hwindow hC,
    ← lintegral_const_mul (μ A) hf, Measure.prod_apply_symm hD]
  exact (setLIntegral_mono' measurableSet_Ioc hPoint).trans
    (setLIntegral_le_lintegral W _)

open Classical in
/-- At a fixed cutoff below the terminal time, a finite set of observations
can enter a small disk only at the cost of a logarithmically larger occupation. -/
private theorem wiener_finite_entrance_bound {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (I : Finset unitInterval) {a d r : ℝ} (hI : ∀ t ∈ I, (t : ℝ) ≤ a)
    (hd : 0 < d) (hEnd : a + d < 1) (hr : 0 < r) (hwindow : r ^ 2 ≤ d)
    {y : ℂ} (hy : y ≠ 0) (hr_y : 4 * r ≤ ‖y‖) :
    μ (⋃ t ∈ I, pathHit y r t) *
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / 2 * Real.log (d / r ^ 2)) ≤
      ENNReal.ofReal (16 * r ^ 2 / ‖y‖ ^ 2) := by
  letI := hμ.probability
  exact (measure_biUnion_mul_le_product_occupation μ volume I (pathHit y r)
    (measurableSet_pathHit y r) (occupationEvent y (2 * r))
    (measurableSet_occupationEvent y (2 * r)) _
    (fun s hs => wiener_firstEntrance_window_lower hμ I y hd hEnd hr hwindow s (hI s hs))).trans
    (wiener_occupationEvent_upper hμ hy hr hr_y)

private def hitsBefore (y : ℂ) (a : ℝ) : Set PlanarPath :=
  {w | ∃ t : unitInterval, (t : ℝ) < a ∧ w t = y}

/-- The finite estimates control every hit strictly before a fixed cutoff. -/
private theorem wiener_hit_before_bound {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {a d r : ℝ} (hd : 0 < d) (hEnd : a + d < 1) (hr : 0 < r) (hwindow : r ^ 2 ≤ d)
    {y : ℂ} (hy : y ≠ 0) (hr_y : 4 * r ≤ ‖y‖) :
    μ (hitsBefore y a) *
        ENNReal.ofReal (Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / 2 * Real.log (d / r ^ 2)) ≤
      ENNReal.ofReal (16 * r ^ 2 / ‖y‖ ^ 2) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (α := unitInterval)
  let T := D ∩ {t : unitInterval | (t : ℝ) < a}
  have hTc : T.Countable := hDc.mono inter_subset_left
  have hSubset : hitsBefore y a ⊆ ⋃ t ∈ T, pathHit y r t := by
    rintro w ⟨t, ht, hwt⟩
    let U := {s : unitInterval | (s : ℝ) < a} ∩ w ⁻¹' Metric.ball y r
    have hOpen : IsOpen U := (isOpen_lt continuous_subtype_val continuous_const).inter
      (Metric.isOpen_ball.preimage w.continuous)
    have htU : t ∈ U := ⟨ht, by change w t ∈ Metric.ball y r; rw [hwt]; exact Metric.mem_ball_self hr⟩
    obtain ⟨s, hsD, hsU⟩ := hD.exists_mem_open hOpen ⟨t, htU⟩
    exact mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨⟨hsD, hsU.1⟩, hsU.2⟩⟩
  exact (mul_le_mul_of_nonneg_right (measure_mono hSubset) (by positivity)).trans
    (measure_countable_biUnion_mul_le_of_finset μ T hTc (pathHit y r) _ _
      (fun I hI => wiener_finite_entrance_bound hμ I (fun t ht => (hI ht).2.le)
        hd hEnd hr hwindow hy hr_y))

private theorem wiener_hit_before_null {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {a : ℝ} (ha : a < 1) {y : ℂ} (hy : y ≠ 0) : μ (hitsBefore y a) = 0 := by
  letI := hμ.probability
  by_contra hNonzero
  let p := (μ (hitsBefore y a)).toReal
  have hp : 0 < p := ENNReal.toReal_pos hNonzero (measure_ne_top μ _)
  let d := (1 - a) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have hEnd : a + d < 1 := by dsimp [d]; linarith
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  let B := 16 / ‖y‖ ^ 2
  let c := Real.exp (-(1 / 2 : ℝ)) / 2
  have hB : 0 < B := by dsimp [B]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  let L := B / (p * c) + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let r := min (‖y‖ / 4) (Real.sqrt (d / Real.exp L))
  have hr : 0 < r := lt_min (by positivity) (Real.sqrt_pos.2 (by positivity))
  have hr_y : 4 * r ≤ ‖y‖ := by linarith [min_le_left (‖y‖ / 4) (Real.sqrt (d / Real.exp L))]
  have hSquare : r ^ 2 ≤ d / Real.exp L := by
    have h := pow_le_pow_left₀ hr.le (min_le_right (‖y‖ / 4) (Real.sqrt (d / Real.exp L))) 2
    rwa [Real.sq_sqrt (by positivity)] at h
  have hWindow : r ^ 2 ≤ d := hSquare.trans (div_le_self hd.le (Real.one_le_exp hL.le))
  have hr' : 0 < r ^ 2 := sq_pos_of_pos hr
  have hLog : L ≤ Real.log (d / r ^ 2) := by
    apply (Real.le_log_iff_exp_le (div_pos hd hr')).2
    exact (le_div_iff₀ hr').2 (by
      rw [mul_comm]
      exact (le_div_iff₀ (Real.exp_pos L)).1 hSquare)
  have hLogNonneg : 0 ≤ Real.log (d / r ^ 2) := hL.le.trans hLog
  have hBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wiener_hit_before_bound hμ hd hEnd hr hWindow hy hr_y)
  have hLeft : Real.exp (-(1 / 2 : ℝ)) * r ^ 2 / 2 * Real.log (d / r ^ 2) =
      c * Real.log (d / r ^ 2) * r ^ 2 := by dsimp [c]; ring
  have hRight : 16 * r ^ 2 / ‖y‖ ^ 2 = B * r ^ 2 := by dsimp [B]; ring
  rw [ENNReal.toReal_mul, hLeft, hRight, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at hBound
  have hScaled : p * c * Real.log (d / r ^ 2) ≤ B :=
    (mul_le_mul_iff_left₀ hr').1 (by simpa only [p, mul_assoc] using hBound)
  have hStrict : B < p * c * L := by
    dsimp [L]
    rw [mul_add, mul_div_cancel₀ _ (mul_pos hp hc).ne', mul_one]
    exact lt_add_of_pos_right _ (mul_pos hp hc)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hLog (mul_pos hp hc).le).trans hScaled)) hStrict

/-- A planar Wiener path started at zero almost surely misses each other fixed point. -/
theorem wiener_ae_avoids_fixed_point {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {y : ℂ} (hy : y ≠ 0) : ∀ᵐ w ∂μ, y ∉ pathTrace w := by
  let a (n : ℕ) : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have ha (n : ℕ) : a n < 1 := by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hCover (t : unitInterval) (ht : (t : ℝ) < 1) : ∃ n : ℕ, (t : ℝ) < a n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((t : ℝ) / (1 - (t : ℝ)))
    refine ⟨n, ?_⟩
    dsimp [a]
    apply (lt_div_iff₀ (by positivity)).2
    have hn' := (div_lt_iff₀ (sub_pos.2 ht)).1 hn
    nlinarith only [hn']
  have hEarly : ∀ᵐ w ∂μ, ∀ n : ℕ, w ∉ hitsBefore y (a n) := by
    rw [ae_all_iff]
    intro n
    rw [ae_iff]
    have hSet : {w | ¬ w ∉ hitsBefore y (a n)} = hitsBefore y (a n) := by
      ext w
      simp
    rw [hSet]
    exact wiener_hit_before_null hμ (ha n) hy
  have hTerminal : ∀ᵐ w ∂μ, w 1 ≠ y := by
    rw [ae_iff]
    simp only [not_ne_iff]
    change μ ((fun w : PlanarPath => w 1) ⁻¹' ({y} : Set ℂ)) = 0
    rw [← Measure.map_apply (ContinuousMap.measurable_eval 1) (measurableSet_singleton _),
      wiener_terminal_law hμ, gaussianIncrement_density 1 one_ne_zero]
    exact (withDensity_absolutelyContinuous _ _) (measure_singleton _)
  filter_upwards [hEarly, hTerminal] with w hw hw1
  rintro ⟨t, ht⟩
  rcases lt_or_eq_of_le t.2.2 with ht' | ht'
  · obtain ⟨n, hn⟩ := hCover t ht'
    exact hw n ⟨t, hn, ht⟩
  · have htOne : t = 1 := Subtype.ext ht'
    apply hw1
    simpa only [htOne] using ht

#print axioms wiener_finite_entrance_bound
#print axioms wiener_ae_avoids_fixed_point

end BrownianWinding
