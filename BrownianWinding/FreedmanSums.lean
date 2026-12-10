import BrownianWinding.FreedmanExponential
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

/-- Pull the predictable factor out at one step of the exponential estimate. -/
theorem integral_exp_le_freedman_step {Ω : Type*} {mΩ m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {P : @Measure Ω mΩ} [IsFiniteMeasure P] (r : ℝ) (A D X : Ω → ℝ)
    (hA : Measurable[m] A) (hD : Measurable[m] D)
    (hX : Integrable X P) (hX2 : Integrable (fun ω => X ω ^ 2) P)
    (hExp : Integrable (fun ω => Real.exp (r * X ω)) P)
    (hPrev : Integrable (fun ω => Real.exp (A ω)) P)
    (hNext : Integrable (fun ω => Real.exp (A ω + r * X ω - r ^ 2 * D ω)) P)
    (hCenter : P[X | m] =ᵐ[P] 0) (hRange : ∀ᵐ ω ∂P, |r * X ω| ≤ 1)
    (hVar : ∀ᵐ ω ∂P, (P[(fun z => X z ^ 2) | m]) ω ≤ D ω) :
    (∫ ω, Real.exp (A ω + r * X ω - r ^ 2 * D ω) ∂P) ≤ ∫ ω, Real.exp (A ω) ∂P := by
  let F (ω : Ω) := Real.exp (A ω - r ^ 2 * D ω)
  let G (ω : Ω) := Real.exp (r * X ω)
  let H (ω : Ω) := Real.exp (A ω + r * X ω - r ^ 2 * D ω)
  have hFM : StronglyMeasurable[m] F :=
    ((hA.sub ((measurable_const (a := r ^ 2)).mul hD)).exp).stronglyMeasurable
  have hEq : F * G = H := by
    funext ω
    change Real.exp (A ω - r ^ 2 * D ω) * Real.exp (r * X ω) = _
    rw [← Real.exp_add]
    congr 1
    ring
  have hFG : Integrable (F * G) P := by rw [hEq]; exact hNext
  have hPull := condExp_mul_of_stronglyMeasurable_left (μ := P) hFM hFG hExp
  rw [hEq] at hPull
  have hCond := condExp_exp_le_exp_condExp_sq hm r hX hX2 hExp hCenter hRange
  have hDom : P[H | m] ≤ᵐ[P] (fun ω => Real.exp (A ω)) := by
    filter_upwards [hPull, hCond, hVar] with ω hEqω hCondω hVarω
    have hExpVar : Real.exp (r ^ 2 * (P[(fun z => X z ^ 2) | m]) ω) ≤ Real.exp (r ^ 2 * D ω) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hVarω (sq_nonneg r))
    calc
      (P[H | m]) ω = F ω * (P[G | m]) ω := by simpa only [Pi.mul_apply] using hEqω
      _ ≤ F ω * Real.exp (r ^ 2 * D ω) :=
        mul_le_mul_of_nonneg_left (hCondω.trans hExpVar) (Real.exp_pos _).le
      _ = Real.exp (A ω) := by
        change Real.exp (A ω - r ^ 2 * D ω) * Real.exp (r ^ 2 * D ω) = _
        rw [← Real.exp_add, sub_add_cancel]
  calc
    (∫ ω, H ω ∂P) = ∫ ω, (P[H | m]) ω ∂P := (integral_condExp hm).symm
    _ ≤ ∫ ω, Real.exp (A ω) ∂P := integral_mono_ae integrable_condExp hPrev hDom

/-- An integrable terminal exponential with expectation at most one, for the
actual finite prefix sums and any common admissible real tilt. -/
theorem integrable_exp_freedman_sum {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (m : ℕ → MeasurableSpace Ω)
    (hMono : Monotone m) (hm : ∀ j ≤ N, m j ≤ mΩ)
    (X D : ℕ → Ω → ℝ)
    (hAdapt : ∀ j < N, Measurable[m (j + 1)] (X j))
    (hPred : ∀ j < N, Measurable[m j] (D j))
    (hCenter : ∀ j < N, P[X j | m j] =ᵐ[P] 0)
    (hVar : ∀ j < N, ∀ᵐ ω ∂P, (P[(fun z => X j z ^ 2) | m j]) ω ≤ D j ω)
    {b r : ℝ} (hBound : ∀ j < N, ∀ᵐ ω ∂P, |X j ω| ≤ b) (hCut : |r| * b ≤ 1) :
    let S (ω : Ω) := ∑ i ∈ Finset.range N, X i ω
    let V (ω : Ω) := ∑ i ∈ Finset.range N, D i ω
    let G (ω : Ω) := Real.exp (r * S ω - r ^ 2 * V ω)
    Integrable G P ∧ (∫ ω, G ω ∂P) ≤ 1 := by
  let S (j : ℕ) (ω : Ω) := ∑ i ∈ Finset.range j, X i ω
  let V (j : ℕ) (ω : Ω) := ∑ i ∈ Finset.range j, D i ω
  let A (j : ℕ) (ω : Ω) := r * S j ω - r ^ 2 * V j ω
  let G (j : ℕ) (ω : Ω) := Real.exp (A j ω)
  change Integrable (G N) P ∧ (∫ ω, G N ω ∂P) ≤ 1
  have hXmeas (j : ℕ) (hj : j < N) : Measurable (X j) :=
    (hAdapt j hj).mono (hm (j + 1) (by omega)) le_rfl
  have hAM (j : ℕ) (hj : j ≤ N) : Measurable[m j] (A j) := by
    have hS : Measurable[m j] (S j) := by
      apply Finset.measurable_fun_sum
      intro i hi
      have hij := Finset.mem_range.mp hi
      exact (hAdapt i (hij.trans_le hj)).mono (hMono (Nat.succ_le_of_lt hij)) le_rfl
    have hV : Measurable[m j] (V j) := by
      apply Finset.measurable_fun_sum
      intro i hi
      have hij := Finset.mem_range.mp hi
      exact (hPred i (hij.trans_le hj)).mono (hMono hij.le) le_rfl
    exact ((measurable_const (a := r)).mul hS).sub ((measurable_const (a := r ^ 2)).mul hV)
  have hD₀ (j : ℕ) (hj : j < N) : ∀ᵐ ω ∂P, 0 ≤ D j ω := by
    have h := condExp_nonneg (μ := P) (m := m j) (f := fun z => X j z ^ 2)
      (ae_of_all _ fun z => sq_nonneg (X j z))
    filter_upwards [h, hVar j hj] with ω hω hvω
    exact hω.trans hvω
  have hTilt (j : ℕ) (hj : j < N) : ∀ᵐ ω ∂P, |r * X j ω| ≤ 1 := by
    filter_upwards [hBound j hj] with ω hω
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans hCut
  have hAll : ∀ᵐ ω ∂P, ∀ j : Fin N, |r * X j ω| ≤ 1 ∧ 0 ≤ D j ω :=
    ae_all_iff.2 (fun j => (hTilt j j.isLt).and (hD₀ j j.isLt))
  have hFint (j : ℕ) (hj : j ≤ N) : Integrable (G j) P := by
    apply (integrable_const (Real.exp (j : ℝ))).mono'
      (((hAM j hj).mono (hm j hj) le_rfl).exp.aestronglyMeasurable)
    filter_upwards [hAll] with ω hω
    change ‖Real.exp (A j ω)‖ ≤ Real.exp (j : ℝ)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    change r * (∑ i ∈ Finset.range j, X i ω) - r ^ 2 * (∑ i ∈ Finset.range j, D i ω) ≤ (j : ℝ)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiN : i < N := (Finset.mem_range.mp hi).trans_le hj
        obtain ⟨hiTilt, hiD⟩ := hω ⟨i, hiN⟩
        exact (sub_le_self _ (mul_nonneg (sq_nonneg _) hiD)).trans ((le_abs_self _).trans hiTilt)
      _ = (j : ℝ) := by simp
  have hRec (j : ℕ) : G (j + 1) = fun ω => Real.exp (A j ω + r * X j ω - r ^ 2 * D j ω) := by
    funext ω
    change Real.exp (A (j + 1) ω) = _
    congr 1
    simp only [A, S, V, Finset.sum_range_succ]
    ring
  have hMass (j : ℕ) (hj : j ≤ N) : (∫ ω, G j ω ∂P) ≤ 1 := by
    induction j with
    | zero => simp [G, A, S, V]
    | succ j ih =>
        have hjN : j < N := by omega
        have hX : Integrable (X j) P := by
          apply (integrable_const b).mono' (hXmeas j hjN).aestronglyMeasurable
          simpa only [Real.norm_eq_abs] using hBound j hjN
        have hX2 : Integrable (fun ω => X j ω ^ 2) P := by
          apply (integrable_const (b ^ 2)).mono' ((hXmeas j hjN).pow_const 2).aestronglyMeasurable
          filter_upwards [hBound j hjN] with ω hω
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hω 2
        have hExp : Integrable (fun ω => Real.exp (r * X j ω)) P := by
          apply (integrable_const (Real.exp 1)).mono'
            (((measurable_const (a := r)).mul (hXmeas j hjN)).exp.aestronglyMeasurable)
          filter_upwards [hTilt j hjN] with ω hω
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans hω)
        have hStep := integral_exp_le_freedman_step (hm j hjN.le) (P := P) r (A j) (D j) (X j)
          (hAM j hjN.le) (hPred j hjN) hX hX2 hExp (hFint j hjN.le)
          (by rw [← hRec]; exact hFint (j + 1) hj) (hCenter j hjN) (hTilt j hjN) (hVar j hjN)
        rw [← hRec] at hStep
        exact hStep.trans (ih hjN.le)
  exact ⟨hFint N le_rfl, hMass N le_rfl⟩

/-- The paper's restricted-range Freedman inequality for the two-sided sum
on the event that its predictable variation bound is at most `v`. -/
theorem measure_abs_sum_le_freedman {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ) (m : ℕ → MeasurableSpace Ω)
    (hMono : Monotone m) (hm : ∀ j ≤ N, m j ≤ mΩ)
    (X D : ℕ → Ω → ℝ)
    (hAdapt : ∀ j < N, Measurable[m (j + 1)] (X j))
    (hPred : ∀ j < N, Measurable[m j] (D j))
    (hCenter : ∀ j < N, P[X j | m j] =ᵐ[P] 0)
    (hVar : ∀ j < N, ∀ᵐ ω ∂P, (P[(fun z => X j z ^ 2) | m j]) ω ≤ D j ω)
    {b x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v)
    (hBound : ∀ j < N, ∀ᵐ ω ∂P, |X j ω| ≤ b) (hCut : (x / (2 * v)) * b ≤ 1) :
    P {ω | x ≤ |∑ i ∈ Finset.range N, X i ω| ∧ (∑ i ∈ Finset.range N, D i ω) ≤ v} ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (4 * v)))) := by
  let S (ω : Ω) := ∑ i ∈ Finset.range N, X i ω
  let V (ω : Ω) := ∑ i ∈ Finset.range N, D i ω
  let r := x / (2 * v)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hAdmit : |r| * b ≤ 1 := by rw [abs_of_nonneg hr]; exact hCut
  have hPos := integrable_exp_freedman_sum P N m hMono hm X D hAdapt hPred hCenter hVar
    (r := r) hBound hAdmit
  have hNegAdmit : |-r| * b ≤ 1 := by simpa only [abs_neg] using hAdmit
  have hNeg := integrable_exp_freedman_sum P N m hMono hm X D hAdapt hPred hCenter hVar
    (r := -r) hBound hNegAdmit
  have hUpper := measure_terminal_event_le_freedman P S V hx hv hPos.1 hPos.2
  have hNegInt : Integrable (fun ω => Real.exp (r * (-S ω) - r ^ 2 * V ω)) P := by
    simpa only [neg_mul, mul_neg, neg_sq, S, V] using hNeg.1
  have hNegMass : (∫ ω, Real.exp (r * (-S ω) - r ^ 2 * V ω) ∂P) ≤ 1 := by
    simpa only [neg_mul, mul_neg, neg_sq, S, V] using hNeg.2
  have hLower := measure_terminal_event_le_freedman P (fun ω => -S ω) V hx hv hNegInt hNegMass
  have hSplit : {ω | x ≤ |S ω| ∧ V ω ≤ v} =
      {ω | x ≤ S ω ∧ V ω ≤ v} ∪ {ω | x ≤ -S ω ∧ V ω ≤ v} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · rintro ⟨hs, ht⟩
      by_cases hSign : 0 ≤ S ω
      · exact Or.inl ⟨by simpa only [abs_of_nonneg hSign] using hs, ht⟩
      · exact Or.inr ⟨by simpa only [abs_of_neg (lt_of_not_ge hSign)] using hs, ht⟩
    · rintro (⟨hs, ht⟩ | ⟨hs, ht⟩)
      · exact ⟨hs.trans (le_abs_self _), ht⟩
      · exact ⟨hs.trans (by simpa only [abs_neg] using le_abs_self (-S ω)), ht⟩
  change P {ω | x ≤ |S ω| ∧ V ω ≤ v} ≤ _
  rw [hSplit]
  refine (measure_union_le _ _).trans ((add_le_add hUpper hLower).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]

end BrownianWinding
