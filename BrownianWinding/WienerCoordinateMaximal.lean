import BrownianWinding.WienerCoordinateMGF
import BrownianWinding.WienerPrefixIndependence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem lintegral_exp_of_gaussian_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) μ) (rate : ℝ) :
    (∫⁻ w, ENNReal.ofReal (Real.exp (rate * X w)) ∂μ) =
      ENNReal.ofReal (Real.exp ((v : ℝ) * rate ^ 2 / 2)) := by
  have hInt : Integrable (fun w => Real.exp (rate * X w)) μ :=
    hX.integrable_comp (integrable_exp_mul_gaussianReal rate)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun w => (Real.exp_pos (rate * X w)).le)]
  change ENNReal.ofReal (mgf X μ rate) = _
  rw [mgf_gaussianReal hX rate]
  simp

private theorem setLIntegral_lastIncrement {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (s : unitInterval) {A : Set PlanarPath} (hA : MeasurableSet A)
    (hPrefix : clippedPrefix s ⁻¹' A = A) (imaginary : Bool) (rate : ℝ) :
    (∫⁻ w in A, ENNReal.ofReal (Real.exp (rate * planarCoordinate imaginary (w 1 - w s))) ∂μ) =
      μ A * ENNReal.ofReal (Real.exp (((1 : ℝ) - s) * rate ^ 2 / 2)) := by
  letI := hμ.probability
  let I (w : PlanarPath) := w 1 - w s
  let g (z : ℂ) := ENNReal.ofReal (Real.exp (rate * planarCoordinate imaginary z))
  let f : PlanarPath → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hf : Measurable f := (measurable_const (a := (1 : ℝ≥0∞))).indicator hA
  have hI : Measurable I := (ContinuousMap.measurable_eval 1).sub (ContinuousMap.measurable_eval s)
  have hg : Measurable g := ENNReal.continuous_ofReal.measurable.comp
    ((measurable_const (a := rate)).mul (continuous_planarCoordinate imaginary).measurable).exp
  have hFix : f ∘ clippedPrefix s = f := by
    funext w
    have hMem : clippedPrefix s w ∈ A ↔ w ∈ A := by
      change w ∈ clippedPrefix s ⁻¹' A ↔ w ∈ A
      rw [hPrefix]
    by_cases hw : w ∈ A <;> simp [f, hw, hMem]
  have hInd := (wiener_clippedPrefix_indep_lastIncrement hμ s).comp hf hg
  change IndepFun (f ∘ clippedPrefix s) (g ∘ I) μ at hInd
  rw [hFix] at hInd
  have hGaussian := wiener_coordinate_incrementLaw hμ imaginary (t := 1) s.2.2
  have hEvent : A.indicator (g ∘ I) = f * (g ∘ I) := by
    funext w
    by_cases hw : w ∈ A <;> simp [f, hw]
  change (∫⁻ w in A, (g ∘ I) w ∂μ) = _
  rw [← lintegral_indicator hA, hEvent,
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf (hg.comp hI) hInd]
  rw [show (∫⁻ w, f w ∂μ) = μ A by
    dsimp only [f]
    rw [lintegral_indicator hA, setLIntegral_const, one_mul]]
  exact congrArg (μ A * ·) (lintegral_exp_of_gaussian_law hGaussian rate)

private def coordinateCrossing (imaginary : Bool) (sign b : ℝ) (t : unitInterval) :
    Set PlanarPath := {w | b < sign * planarCoordinate imaginary (w t)}

private theorem wiener_finite_coordinate_crossing {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (imaginary : Bool) {sign : ℝ} (hsign : sign ^ 2 = 1)
    (I : Finset unitInterval) {rate : ℝ} (hRate : 0 ≤ rate) (b : ℝ) :
    μ (⋃ t ∈ I, coordinateCrossing imaginary sign b t) * ENNReal.ofReal (Real.exp (rate * b)) ≤
      ENNReal.ofReal (Real.exp (rate ^ 2 / 2)) := by
  let hit := coordinateCrossing imaginary sign b
  let L := ENNReal.ofReal (Real.exp (rate * b))
  let F (w : PlanarPath) := ENNReal.ofReal (Real.exp (rate * (sign * planarCoordinate imaginary (w 1))))
  letI := hμ.probability
  have hHit (t : unitInterval) : MeasurableSet (hit t) := by
    exact measurableSet_lt (measurable_const (a := b))
      ((measurable_const (a := sign)).mul ((continuous_planarCoordinate imaginary).measurable.comp
        (ContinuousMap.measurable_eval t)))
  have hLower (s : unitInterval) (_hs : s ∈ I) : μ (firstEntranceOn I hit s) * L ≤
      ∫⁻ w in firstEntranceOn I hit s, F w ∂μ := by
    let A := firstEntranceOn I hit s
    let G (w : PlanarPath) := ENNReal.ofReal (Real.exp ((rate * sign) * planarCoordinate imaginary (w 1 - w s)))
    have hA : MeasurableSet A := measurableSet_firstEntranceOn I hHit s
    have hPrefix : clippedPrefix s ⁻¹' A = A :=
      clippedPrefix_preimage_firstEntranceOn I {z | b < sign * planarCoordinate imaginary z} s
    have hG : Measurable G := by
      have hX := (continuous_planarCoordinate imaginary).measurable.comp
        ((ContinuousMap.measurable_eval 1).sub (ContinuousMap.measurable_eval s))
      exact ENNReal.continuous_ofReal.measurable.comp
        ((measurable_const (a := rate * sign)).mul hX).exp
    have hMass : μ A ≤ ∫⁻ w in A, G w ∂μ := by
      rw [show (∫⁻ w in A, G w ∂μ) = _ from
        setLIntegral_lastIncrement hμ s hA hPrefix imaginary (rate * sign)]
      conv_lhs => rw [← mul_one (μ A)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
        (div_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) (sq_nonneg _)) (by norm_num)))
    calc
      μ A * L = L * μ A := mul_comm _ _
      _ ≤ L * (∫⁻ w in A, G w ∂μ) := mul_le_mul_of_nonneg_left hMass (by positivity)
      _ = ∫⁻ w in A, L * G w ∂μ := (lintegral_const_mul _ hG).symm
      _ ≤ ∫⁻ w in A, F w ∂μ := by
        apply setLIntegral_mono' hA
        intro w hw
        have hw' : b < sign * planarCoordinate imaginary (w s) := hw.1
        dsimp only [F, L, G]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, planarCoordinate_sub]
        apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        calc
          _ ≤ rate * (sign * planarCoordinate imaginary (w s)) +
              rate * sign * (planarCoordinate imaginary (w 1) - planarCoordinate imaginary (w s)) :=
            add_le_add (mul_le_mul_of_nonneg_left hw'.le hRate) le_rfl
          _ = _ := by ring
  have hTerminalCoord : HasLaw (fun w : PlanarPath => planarCoordinate imaginary (w 1))
      (gaussianReal 0 1) μ := by
    have h := wiener_coordinate_evalLaw hμ imaginary (1 : unitInterval)
    have hOne : (⟨((1 : unitInterval) : ℝ), (1 : unitInterval).property.1⟩ : ℝ≥0) = 1 := by
      apply Subtype.ext
      simp
    rwa [hOne] at h
  have hIntegral := lintegral_exp_of_gaussian_law hTerminalCoord (rate * sign)
  rw [mul_pow, hsign] at hIntegral
  simp only [Function.comp_apply, NNReal.coe_one, one_mul, mul_one] at hIntegral
  calc
    _ ≤ ∫⁻ w, F w ∂μ :=
      measure_biUnion_mul_le_lintegral_of_firstEntrance μ I hit hHit F L hLower
    _ = _ := by simpa only [F, mul_assoc] using hIntegral

private theorem wiener_coordinate_crossing {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (imaginary : Bool) {sign : ℝ} (hsign : sign ^ 2 = 1) {rate : ℝ} (hRate : 0 ≤ rate) (b : ℝ) :
    μ {w | ∃ t : unitInterval, b < sign * planarCoordinate imaginary (w t)} ≤
      ENNReal.ofReal (Real.exp (rate ^ 2 / 2 - rate * b)) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (α := unitInterval)
  let H := {w : PlanarPath | ∃ t : unitInterval, b < sign * planarCoordinate imaginary (w t)}
  have hSub : H ⊆ ⋃ t ∈ D, coordinateCrossing imaginary sign b t := by
    rintro w ⟨t, ht⟩
    have hOpen : IsOpen {s : unitInterval | b < sign * planarCoordinate imaginary (w s)} :=
      isOpen_lt (show Continuous (fun _ : unitInterval => b) from continuous_const)
        ((show Continuous (fun _ : unitInterval => sign) from continuous_const).mul
          ((continuous_planarCoordinate imaginary).comp w.continuous))
    obtain ⟨s, hsD, hs⟩ := hD.exists_mem_open hOpen ⟨t, ht⟩
    exact mem_iUnion.2 ⟨s, mem_iUnion.2 ⟨hsD, hs⟩⟩
  let L := ENNReal.ofReal (Real.exp (rate * b))
  let B := ENNReal.ofReal (Real.exp (rate ^ 2 / 2))
  have hBound : μ H * L ≤ B := by
    calc
      _ ≤ μ (⋃ t ∈ D, coordinateCrossing imaginary sign b t) * L :=
        mul_le_mul_of_nonneg_right (measure_mono hSub) (by positivity)
      _ ≤ B := measure_countable_biUnion_mul_le_of_finset μ D hDc
        (coordinateCrossing imaginary sign b) L B
          (fun I _ => wiener_finite_coordinate_crossing hμ imaginary hsign I hRate b)
  have hNonzero : ENNReal.ofReal (Real.exp (rate * b)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  rw [Real.exp_sub, ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  exact (ENNReal.le_div_iff_mul_le (.inl hNonzero) (.inl ENNReal.ofReal_ne_top)).2 hBound

private theorem wiener_coordinate_crossing_closed {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (imaginary : Bool) {sign : ℝ} (hsign : sign ^ 2 = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    μ {w | ∃ t : unitInterval, a ≤ sign * planarCoordinate imaginary (w t)} ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) := by
  have hClosure : a ∈ closure (Iio a) := by
    rw [closure_Iio a]
    exact mem_Iic.2 (le_refl a)
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hClosure
  have hCont : Continuous (fun b : ℝ => ENNReal.ofReal (Real.exp (a ^ 2 / 2 - a * b))) := by
    exact ENNReal.continuous_ofReal.comp (by fun_prop)
  let H := {w : PlanarPath | ∃ t : unitInterval, a ≤ sign * planarCoordinate imaginary (w t)}
  have hThreshold (b : ℝ) (hb : b ∈ Iio a) :
      H ⊆ {w | ∃ t : unitInterval, b < sign * planarCoordinate imaginary (w t)} := by
    rintro w ⟨t, ht⟩
    exact ⟨t, (mem_Iio.1 hb).trans_le ht⟩
  have hBound : μ H ≤ ENNReal.ofReal (Real.exp (a ^ 2 / 2 - a * a)) :=
    ge_of_tendsto (hCont.continuousWithinAt (s := Iio a) (x := a))
      (eventually_nhdsWithin_of_forall fun b hb =>
        (measure_mono (hThreshold b hb)).trans (wiener_coordinate_crossing hμ imaginary hsign ha b))
  rwa [show a ^ 2 / 2 - a * a = -a ^ 2 / 2 by ring] at hBound

/-- The absolute supremum of either coordinate has the two-sided Gaussian bound. -/
theorem wiener_coordinate_sup_tail_complete (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (imaginary : Bool) {a : ℝ} (ha : 0 ≤ a) :
    μ {w | ∃ t : unitInterval, a ≤ |if imaginary then (w t).im else (w t).re|} ≤
      ENNReal.ofReal (2 * Real.exp (-a ^ 2 / 2)) := by
  let H (sign : ℝ) := {w : PlanarPath | ∃ t : unitInterval, a ≤ sign * planarCoordinate imaginary (w t)}
  have hSub : {w : PlanarPath | ∃ t : unitInterval,
      a ≤ |if imaginary then (w t).im else (w t).re|} ⊆ H 1 ∪ H (-1) := by
    rintro w ⟨t, ht⟩
    change a ≤ |planarCoordinate imaginary (w t)| at ht
    by_cases hPos : 0 ≤ planarCoordinate imaginary (w t)
    · rw [abs_of_nonneg hPos] at ht
      exact Or.inl ⟨t, by simpa using ht⟩
    · rw [abs_of_nonpos (le_of_not_ge hPos)] at ht
      exact Or.inr ⟨t, by simpa using ht⟩
  calc
    _ ≤ μ (H 1 ∪ H (-1)) := measure_mono hSub
    _ ≤ μ (H 1) + μ (H (-1)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) + ENNReal.ofReal (Real.exp (-a ^ 2 / 2)) :=
      add_le_add (wiener_coordinate_crossing_closed hμ imaginary (sign := 1) (by norm_num) ha)
        (wiener_coordinate_crossing_closed hμ imaginary (sign := -1) (by norm_num) ha)
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

#print axioms wiener_coordinate_sup_tail_complete

end BrownianWinding
