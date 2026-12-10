import BrownianWinding.BridgeMarginal
import BrownianWinding.IndependentStepConditioning
import BrownianWinding.LiftedGrid
import BrownianWinding.WienerPointAvoidance
import BrownianWinding.WienerPrefixIndependence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal

theorem monotone_unitTimeGrid (n : ℕ) : Monotone (unitTimeGrid n) := by
  intro i j hij
  change ((min i n : ℕ) : ℝ) / (n : ℝ) ≤ ((min j n : ℕ) : ℝ) / (n : ℝ)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast min_le_min hij (le_refl n)

theorem unitTimeGrid_succ_sub {n j : ℕ} (hj : j < n) :
    (unitTimeGrid n (j + 1) : ℝ) - (unitTimeGrid n j : ℝ) = 1 / (n : ℝ) := by
  change ((min (j + 1) n : ℕ) : ℝ) / (n : ℝ) - ((min j n : ℕ) : ℝ) / (n : ℝ) = _
  rw [min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le, ← sub_div, Nat.cast_succ,
    add_sub_cancel_left]

/-- The angle obtained by adding the principal arguments of the chords seen so far. -/
noncomputable def liftedGridAngle (y : ℂ) (n j : ℕ) (w : PlanarPath) : ℝ :=
  ∑ i ∈ Finset.range j,
    Complex.arg ((w (unitTimeGrid n (i + 1)) - y) / (w (unitTimeGrid n i) - y))

@[simp] theorem liftedGridAngle_zero (y : ℂ) (n : ℕ) (w : PlanarPath) :
    liftedGridAngle y n 0 w = 0 := by simp [liftedGridAngle]

theorem liftedGridAngle_succ (y : ℂ) (n j : ℕ) (w : PlanarPath) :
    liftedGridAngle y n (j + 1) w = liftedGridAngle y n j w +
      Complex.arg ((w (unitTimeGrid n (j + 1)) - y) / (w (unitTimeGrid n j) - y)) :=
  Finset.sum_range_succ _ _

theorem measurable_liftedGridAngle (y : ℂ) (n j : ℕ) : Measurable (liftedGridAngle y n j) := by
  unfold liftedGridAngle
  exact Finset.measurable_fun_sum _ (fun i _ => Complex.measurable_arg.comp
    (((ContinuousMap.measurable_eval _).sub measurable_const).div
      ((ContinuousMap.measurable_eval _).sub measurable_const)))

private theorem liftedGridAngle_eq_of_eq_on_prefix {w w' : PlanarPath} (y : ℂ) (n j : ℕ)
    (h : ∀ i ≤ j, w (unitTimeGrid n i) = w' (unitTimeGrid n i)) :
    liftedGridAngle y n j w = liftedGridAngle y n j w' := by
  unfold liftedGridAngle
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_range.1 hi
  rw [h (i + 1) (Nat.succ_le_of_lt hi'), h i hi'.le]

private theorem active_annularGridStop_iff_of_eq_on_prefix {w w' : PlanarPath}
    (y : ℂ) (ε M : ℝ) (n j : ℕ)
    (h : ∀ i ≤ j, w (unitTimeGrid n i) = w' (unitTimeGrid n i)) :
    j < annularGridStop w y ε M n ↔ j < annularGridStop w' y ε M n := by
  rw [lt_annularGridStop_iff, lt_annularGridStop_iff]
  constructor
  · rintro ⟨hj, hIn⟩
    exact ⟨hj, fun i hi => by rw [← h i hi]; exact hIn i hi⟩
  · rintro ⟨hj, hIn⟩
    exact ⟨hj, fun i hi => by rw [h i hi]; exact hIn i hi⟩

theorem measurableSet_annularGridActive (y : ℂ) (ε M : ℝ) (n j : ℕ) :
    MeasurableSet {w : PlanarPath | j < annularGridStop w y ε M n} := by
  let A (i : ℕ) := {w : PlanarPath | ‖w (unitTimeGrid n i) - y‖ ∈ Icc ε M}
  have hA (i : ℕ) : MeasurableSet (A i) :=
    measurableSet_Icc.preimage (((ContinuousMap.measurable_eval _).sub measurable_const).norm)
  by_cases hj : j < n
  · have hEq : {w : PlanarPath | j < annularGridStop w y ε M n} =
        ⋂ i ∈ Finset.range (j + 1), A i := by
      ext w
      simp only [mem_setOf_eq, lt_annularGridStop_iff, hj, true_and, mem_iInter,
        Finset.mem_range, Nat.lt_succ_iff, A, mem_Icc]
    rw [hEq]
    exact (Finset.range (j + 1)).measurableSet_biInter (fun i _ => hA i)
  · have hEq : {w : PlanarPath | j < annularGridStop w y ε M n} = ∅ := by
      ext w
      simp [lt_annularGridStop_iff, hj]
    rw [hEq]
    exact MeasurableSet.empty

section Test

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- Evaluate the backward test at a physical grid time, centered location and lifted angle. -/
noncomputable def liftedGridValue (B : ℝ × ℂ × ℝ → E) (h : ℝ) (y : ℂ)
    (n j : ℕ) (w : PlanarPath) : E :=
  B (h * (unitTimeGrid n j : ℝ), w (unitTimeGrid n j) - y, liftedGridAngle y n j w)

/-- The first annular exit freezes both physical time and the lifted value. -/
noncomputable def stoppedLiftedGridValue (B : ℝ × ℂ × ℝ → E) (h : ℝ) (y : ℂ)
    (ε M : ℝ) (n j : ℕ) (w : PlanarPath) : E :=
  liftedGridValue B h y n (min j (annularGridStop w y ε M n)) w

theorem stoppedLiftedGridValue_succ (B : ℝ × ℂ × ℝ → E) (h : ℝ) (y : ℂ)
    (ε M : ℝ) (n j : ℕ) (w : PlanarPath) :
    stoppedLiftedGridValue B h y ε M n (j + 1) w =
      if j < annularGridStop w y ε M n then liftedGridValue B h y n (j + 1) w
      else stoppedLiftedGridValue B h y ε M n j w := by
  classical
  by_cases hj : j < annularGridStop w y ε M n
  · rw [if_pos hj]
    unfold stoppedLiftedGridValue
    rw [min_eq_left (Nat.succ_le_of_lt hj)]
  · have hle : annularGridStop w y ε M n ≤ j := le_of_not_gt hj
    rw [if_neg hj]
    unfold stoppedLiftedGridValue
    rw [min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ _))]

theorem measurable_liftedGridValue {B : ℝ × ℂ × ℝ → E} (hB : Measurable B)
    (h : ℝ) (y : ℂ) (n j : ℕ) : Measurable (liftedGridValue B h y n j) := by
  apply hB.comp
  exact measurable_const.prodMk (((ContinuousMap.measurable_eval _).sub measurable_const).prodMk
    (measurable_liftedGridAngle y n j))

theorem measurable_stoppedLiftedGridValue {B : ℝ × ℂ × ℝ → E} (hB : Measurable B)
    (h : ℝ) (y : ℂ) (ε M : ℝ) (n j : ℕ) : Measurable (stoppedLiftedGridValue B h y ε M n j) := by
  induction j with
  | zero =>
    have hEq : stoppedLiftedGridValue B h y ε M n 0 = liftedGridValue B h y n 0 := by
      funext w
      unfold stoppedLiftedGridValue
      rw [min_eq_left (Nat.zero_le _)]
    rw [hEq]
    exact measurable_liftedGridValue hB h y n 0
  | succ j ih =>
    have hEq : stoppedLiftedGridValue B h y ε M n (j + 1) = fun w =>
        if j < annularGridStop w y ε M n then liftedGridValue B h y n (j + 1) w
        else stoppedLiftedGridValue B h y ε M n j w :=
      funext (stoppedLiftedGridValue_succ B h y ε M n j)
    rw [hEq]
    exact Measurable.ite (measurableSet_annularGridActive y ε M n j)
      (measurable_liftedGridValue hB h y n (j + 1)) ih

/-- One backward difference, transported to a Cartesian increment by the local argument. -/
noncomputable def liftedGridChartChange (B : ℝ × ℂ × ℝ → E) (h : ℝ) (n j : ℕ)
    (z : ℂ) (θ : ℝ) (d : ℂ) : E :=
  B (h * (unitTimeGrid n (j + 1) : ℝ), z + d, θ + Complex.arg ((z + d) / z)) -
    B (h * (unitTimeGrid n j : ℝ), z, θ)

private theorem measurable_liftedGridChartChange_comp {A : Type*} [MeasurableSpace A]
    [SecondCountableTopology E]
    {B : ℝ × ℂ × ℝ → E} (hB : Measurable B) (h : ℝ) (n j : ℕ)
    {z : A → ℂ} {θ : A → ℝ} {d : A → ℂ}
    (hz : Measurable z) (hθ : Measurable θ) (hd : Measurable d) :
    Measurable (fun a => liftedGridChartChange B h n j (z a) (θ a) (d a)) := by
  have hw := hz.add hd
  have hφ := hθ.add (Complex.measurable_arg.comp (hw.div hz))
  exact (hB.comp (measurable_const.prodMk (hw.prodMk hφ))).sub
    (hB.comp (measurable_const.prodMk (hz.prodMk hθ)))

end Test

section Wiener

/-- The physical position increment over a deterministic time cell. -/
noncomputable def physicalGridIncrement (h : ℝ) (n j : ℕ) (w : PlanarPath) : ℂ :=
  Real.sqrt h • (w (unitTimeGrid n (j + 1)) - w (unitTimeGrid n j))

theorem measurable_physicalGridIncrement (h : ℝ) (n j : ℕ) :
    Measurable (physicalGridIncrement h n j) := by
  change Measurable (fun w : PlanarPath => Real.sqrt h •
    (w (unitTimeGrid n (j + 1)) - w (unitTimeGrid n j)))
  exact ((ContinuousMap.measurable_eval (Y := ℂ) (unitTimeGrid n (j + 1))).sub
    (ContinuousMap.measurable_eval (unitTimeGrid n j))).const_smul (Real.sqrt h)

theorem wiener_physicalGridIncrement_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 ≤ h) {n j : ℕ} (hj : j < n) :
    μ.map (physicalGridIncrement h n j) = gaussianIncrement (h / (n : ℝ)).toNNReal := by
  let s := unitTimeGrid n j
  let t := unitTimeGrid n (j + 1)
  have hst : s ≤ t := monotone_unitTimeGrid n (Nat.le_succ j)
  let v : ℝ≥0 := ⟨(t : ℝ) - (s : ℝ), sub_nonneg.mpr hst⟩
  let D (w : PlanarPath) := w t - w s
  have hD : Measurable D := (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hScale : Measurable (fun z : ℂ => Real.sqrt h • z) :=
    (measurable_id : Measurable (fun z : ℂ => z)).const_smul (Real.sqrt h)
  have hVar : (Real.sqrt h) ^ 2 * (v : ℝ) = h / (n : ℝ) := by
    rw [Real.sq_sqrt hh, show (v : ℝ) = 1 / (n : ℝ) from unitTimeGrid_succ_sub hj]
    simp only [div_eq_mul_inv, one_mul]
  have hLaw : μ.map D = gaussianIncrement v := hμ.gaussianIncrements s t hst
  change μ.map ((fun z : ℂ => Real.sqrt h • z) ∘ D) = _
  calc
    _ = (gaussianIncrement v).map (fun z : ℂ => Real.sqrt h • z) := by
      rw [← Measure.map_map hScale hD, hLaw]
    _ = gaussianIncrement ((Real.sqrt h) ^ 2 * (v : ℝ)).toNNReal :=
      gaussianIncrement_map_real_smul v (Real.sqrt h)
    _ = _ := by rw [hVar]

theorem wiener_clippedPrefix_indep_physicalGridIncrement {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (h : ℝ) (n j : ℕ) :
    IndepFun (clippedPrefix (unitTimeGrid n j)) (physicalGridIncrement h n j) μ := by
  exact (wiener_clippedPrefix_indep_increment hμ
    (monotone_unitTimeGrid n (Nat.le_succ j))).comp measurable_id
      ((measurable_id : Measurable (fun z : ℂ => z)).const_smul (Real.sqrt h))

private theorem translatedMotion_eq_on_grid_prefix (h : ℝ) (x : ℂ) (n j : ℕ) (w : PlanarPath) :
    ∀ i ≤ j, translatedMotion h x (clippedPrefix (unitTimeGrid n j) w) (unitTimeGrid n i) =
      translatedMotion h x w (unitTimeGrid n i) := by
  intro i hi
  change x + Real.sqrt h • w (clippedTime (unitTimeGrid n j) (unitTimeGrid n i)) =
    x + Real.sqrt h • w (unitTimeGrid n i)
  rw [clippedTime_eq_of_le (monotone_unitTimeGrid n hi)]

private theorem translatedMotion_centered_grid_succ (h : ℝ) (x y : ℂ) (n j : ℕ) (w : PlanarPath) :
    translatedMotion h x w (unitTimeGrid n (j + 1)) - y =
      (translatedMotion h x w (unitTimeGrid n j) - y) + physicalGridIncrement h n j w := by
  change x + Real.sqrt h • w (unitTimeGrid n (j + 1)) - y =
    (x + Real.sqrt h • w (unitTimeGrid n j) - y) +
      Real.sqrt h • (w (unitTimeGrid n (j + 1)) - w (unitTimeGrid n j))
  rw [smul_sub]
  abel

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

/-- The frozen observable advances exactly by the chart change on active grid prefixes. -/
theorem stoppedLiftedGridValue_translated_sub_succ (B : ℝ × ℂ × ℝ → E)
    (h : ℝ) (x y : ℂ) (ε M : ℝ) (n j : ℕ) (w : PlanarPath) :
    let W := translatedMotion h x w
    stoppedLiftedGridValue B h y ε M n (j + 1) W - stoppedLiftedGridValue B h y ε M n j W =
      if j < annularGridStop W y ε M n then
        liftedGridChartChange B h n j (W (unitTimeGrid n j) - y) (liftedGridAngle y n j W)
          (physicalGridIncrement h n j w)
      else 0 := by
  classical
  dsimp only
  rw [stoppedLiftedGridValue_succ]
  split_ifs with hj
  · unfold stoppedLiftedGridValue liftedGridValue liftedGridChartChange
    rw [min_eq_left hj.le, liftedGridAngle_succ, translatedMotion_centered_grid_succ]
  · exact sub_self _

/-- The information revealed by the continuous Wiener prefix ending at grid index `j`. -/
noncomputable def wienerGridPrefixSpace (n j : ℕ) : MeasurableSpace PlanarPath :=
  (inferInstance : MeasurableSpace PlanarPath).comap (clippedPrefix (unitTimeGrid n j))

theorem wienerGridPrefixSpace_le (n j : ℕ) :
    wienerGridPrefixSpace n j ≤ (inferInstance : MeasurableSpace PlanarPath) :=
  (measurable_clippedPrefix _).comap_le

private theorem physicalGridTime_mem (h : ℝ) (hh : 0 ≤ h) (n j : ℕ) :
    h * (unitTimeGrid n j : ℝ) ∈ Icc 0 h :=
  ⟨mul_nonneg hh (unitTimeGrid n j).2.1,
    mul_le_of_le_one_right hh (unitTimeGrid n j).2.2⟩

variable [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]

/-- An active stopped grid step has the Gaussian chart drift as its conditional mean.
The update includes the first exiting endpoint and freezes on subsequent steps. -/
theorem condExp_stoppedLiftedGridValue_sub_succ {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {B : ℝ × ℂ × ℝ → E} (hB : Measurable B)
    {h : ℝ} (hh : 0 ≤ h) (x y : ℂ) (ε M K : ℝ) {n j : ℕ} (hj : j < n)
    (hK : ∀ t ∈ Icc (0 : ℝ) h, ∀ z θ, ‖B (t, z, θ)‖ ≤ K) :
    μ[fun w => stoppedLiftedGridValue B h y ε M n (j + 1) (translatedMotion h x w) -
      stoppedLiftedGridValue B h y ε M n j (translatedMotion h x w) | wienerGridPrefixSpace n j]
      =ᵐ[μ] fun w =>
        let W := translatedMotion h x w
        if j < annularGridStop W y ε M n then
          ∫ d, liftedGridChartChange B h n j (W (unitTimeGrid n j) - y) (liftedGridAngle y n j W) d
            ∂gaussianIncrement (h / (n : ℝ)).toNNReal
        else 0 := by
  classical
  letI := hμ.probability
  let P := clippedPrefix (unitTimeGrid n j)
  let D := physicalGridIncrement h n j
  let W := translatedMotion h x
  let g (p : PlanarPath × ℂ) :=
    if j < annularGridStop (W p.1) y ε M n then
      liftedGridChartChange B h n j (W p.1 (unitTimeGrid n j) - y) (liftedGridAngle y n j (W p.1)) p.2
    else 0
  have hP : Measurable P := measurable_clippedPrefix _
  have hD : Measurable D := measurable_physicalGridIncrement h n j
  have hW : Measurable W := measurable_translatedMotion h x
  have hLoc : Measurable (fun p : PlanarPath × ℂ => W p.1 (unitTimeGrid n j) - y) :=
    ((ContinuousMap.measurable_eval _).comp (hW.comp measurable_fst)).sub measurable_const
  have hAngle : Measurable (fun p : PlanarPath × ℂ => liftedGridAngle y n j (W p.1)) :=
    (measurable_liftedGridAngle y n j).comp (hW.comp measurable_fst)
  have hg : Measurable g := Measurable.ite
    ((measurableSet_annularGridActive y ε M n j).preimage (hW.comp measurable_fst))
    (measurable_liftedGridChartChange_comp hB h n j hLoc hAngle measurable_snd) measurable_const
  haveI : IsProbabilityMeasure (μ.map P) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (μ.map D) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hKnonneg : 0 ≤ K := (norm_nonneg (B (0, 0, 0))).trans (hK 0 ⟨le_rfl, hh⟩ 0 0)
  have hgInt : Integrable g ((μ.map P).prod (μ.map D)) := by
    refine (integrable_const (2 * K)).mono' hg.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [g]
    split_ifs
    · exact (norm_sub_le _ _).trans (by
        rw [two_mul]
        exact add_le_add (hK _ (physicalGridTime_mem h hh n (j + 1)) _ _)
          (hK _ (physicalGridTime_mem h hh n j) _ _))
    · rw [norm_zero]
      exact mul_nonneg (by norm_num) hKnonneg
  have hCond := condExp_joint_test_of_indep hP hD
    (wiener_clippedPrefix_indep_physicalGridIncrement hμ h n j) g hg.stronglyMeasurable hgInt
  rw [show μ.map D = gaussianIncrement (h / (n : ℝ)).toNNReal from
    wiener_physicalGridIncrement_law hμ hh hj] at hCond
  have hChart (w : PlanarPath) (d : ℂ) : g (P w, d) =
      if j < annularGridStop (W w) y ε M n then
        liftedGridChartChange B h n j (W w (unitTimeGrid n j) - y) (liftedGridAngle y n j (W w)) d
      else 0 := by
    have hw := translatedMotion_eq_on_grid_prefix h x n j w
    have hSame : j < annularGridStop (W (P w)) y ε M n ↔
        j < annularGridStop (W w) y ε M n :=
      active_annularGridStop_iff_of_eq_on_prefix y ε M n j hw
    change (if j < annularGridStop (W (P w)) y ε M n then _ else 0) = _
    by_cases ha : j < annularGridStop (W w) y ε M n
    · rw [if_pos (hSame.mpr ha), if_pos ha, hw j le_rfl,
        liftedGridAngle_eq_of_eq_on_prefix y n j hw]
    · rw [if_neg (mt hSame.mp ha), if_neg ha]
  have hDiff : (fun w => stoppedLiftedGridValue B h y ε M n (j + 1) (W w) -
      stoppedLiftedGridValue B h y ε M n j (W w)) = fun w => g (P w, D w) := by
    funext w
    exact (stoppedLiftedGridValue_translated_sub_succ B h x y ε M n j w).trans
      (hChart w (D w)).symm
  change μ[fun w => stoppedLiftedGridValue B h y ε M n (j + 1) (W w) -
      stoppedLiftedGridValue B h y ε M n j (W w) |
        (inferInstance : MeasurableSpace PlanarPath).comap P] =ᵐ[μ] _
  rw [hDiff]
  refine hCond.trans (ae_of_all _ fun w => ?_)
  by_cases hActive : j < annularGridStop (W w) y ε M n
  · dsimp only
    rw [if_pos hActive]
    apply integral_congr_ae
    exact ae_of_all _ (fun d => by
      change g (P w, d) = _
      rw [hChart, if_pos hActive])
  · dsimp only
    rw [if_neg hActive]
    calc
      _ = ∫ _ : ℂ, (0 : E) ∂gaussianIncrement (h / (n : ℝ)).toNNReal :=
        integral_congr_ae (ae_of_all _ (fun d => by
          change g (P w, d) = 0
          rw [hChart, if_neg hActive]))
      _ = 0 := by simp

/-- A bound for the one-step Gaussian chart residual controls the stopped
lifted-test expectation on the whole deterministic grid. -/
theorem norm_integral_stoppedLiftedGridValue_sub_initial_le_sum {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {B : ℝ × ℂ × ℝ → E} (hB : Measurable B)
    {h : ℝ} (hh : 0 ≤ h) (x y : ℂ) (ε M K : ℝ) (n : ℕ) (C : ℕ → ℝ)
    (hK : ∀ t ∈ Icc (0 : ℝ) h, ∀ z θ, ‖B (t, z, θ)‖ ≤ K)
    (hC : ∀ j < n, 0 ≤ C j)
    (hResidual : ∀ j < n, ∀ z : ℂ, ε ≤ ‖z‖ → ‖z‖ ≤ M → ∀ θ : ℝ,
      ‖∫ d, liftedGridChartChange B h n j z θ d ∂gaussianIncrement (h / (n : ℝ)).toNNReal‖ ≤ C j) :
    ‖(∫ w, stoppedLiftedGridValue B h y ε M n n (translatedMotion h x w) ∂μ) -
      B (0, x - y, 0)‖ ≤ ∑ j ∈ Finset.range n, C j := by
  letI := hμ.probability
  let W := translatedMotion h x
  let F (j : ℕ) := stoppedLiftedGridValue B h y ε M n j ∘ W
  have hF (j : ℕ) : Integrable (F j) μ := by
    apply (integrable_const K).mono'
      (((measurable_stoppedLiftedGridValue hB h y ε M n j).comp
        (measurable_translatedMotion h x)).aestronglyMeasurable)
    exact ae_of_all _ (fun w => hK _ (physicalGridTime_mem h hh n _) _ _)
  have hInitial : (∫ w, F 0 w ∂μ) = B (0, x - y, 0) := by
    calc
      _ = ∫ _ : PlanarPath, B (0, x - y, 0) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hμ.startsAtZero] with w hw
        have hStart : W w 0 = x := by
          change x + Real.sqrt h • w 0 = x
          simp [hw]
        simp [F, stoppedLiftedGridValue, liftedGridValue, hStart]
      _ = _ := by simp
  have hStep (j : ℕ) (hj : j < n) : ∀ᵐ w ∂μ,
      ‖(μ[fun w => F (j + 1) w - F j w | wienerGridPrefixSpace n j]) w‖ ≤ C j := by
    filter_upwards [condExp_stoppedLiftedGridValue_sub_succ hμ hB hh x y ε M K hj hK] with w hw
    change (μ[fun w => F (j + 1) w - F j w | wienerGridPrefixSpace n j]) w = _ at hw
    rw [hw]
    by_cases hActive : j < annularGridStop (W w) y ε M n
    · rw [if_pos hActive]
      have hRadius := radius_mem_annulus_of_lt_annularGridStop (W w) y ε M hActive
      exact hResidual j hj _ hRadius.1 hRadius.2 _
    · rw [if_neg hActive, norm_zero]
      exact hC j hj
  have h := norm_integral_grid_change_le_sum μ n (wienerGridPrefixSpace n) F C
    (fun j _ => wienerGridPrefixSpace_le n j) (fun j _ => hF j) hStep
  rwa [hInitial] at h

end Wiener

#print axioms unitTimeGrid_succ_sub
#print axioms measurable_stoppedLiftedGridValue
#print axioms wiener_physicalGridIncrement_law
#print axioms stoppedLiftedGridValue_translated_sub_succ
#print axioms condExp_stoppedLiftedGridValue_sub_succ
#print axioms norm_integral_stoppedLiftedGridValue_sub_initial_le_sum

end BrownianWinding
