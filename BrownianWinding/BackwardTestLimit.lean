import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

private theorem integral_expected_error_le_outside_localization
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) (C : ℝ) (F : ℕ → Ω → E) (f : Ω → E) (c : E)
    (hF : ∀ n, AEStronglyMeasurable (F n) P) (hf : AEStronglyMeasurable f P)
    (hBounds : ∀ n ω, ‖F n ω‖ ≤ C) (hfBound : ∀ ω, ‖f ω‖ ≤ C)
    (hPath : ∀ ω ∈ A, Tendsto (fun n => F n ω) atTop (𝓝 (f ω)))
    (hMean : Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 c)) :
    ‖c - ∫ ω, f ω ∂P‖ ≤ (2 * C) * P.real Aᶜ := by
  let D (n : ℕ) (ω : Ω) := F n ω - f ω
  have hDint (n : ℕ) : Integrable (D n) P := by
    refine (integrable_const (2 * C)).mono' ((hF n).sub hf) (ae_of_all _ (fun ω => ?_))
    exact (norm_sub_le _ _).trans (by linarith only [hBounds n ω, hfBound ω])
  have hDlim : Tendsto (fun n => ∫ ω in A, D n ω ∂P) atTop (𝓝 (0 : E)) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ => 2 * C)
      (fun n => (hDint n).aestronglyMeasurable.restrict) (integrable_const _)
      (fun n => ae_of_all _ (fun ω =>
        (norm_sub_le (F n ω) (f ω)).trans (by linarith only [hBounds n ω, hfBound ω])))
      ((ae_restrict_iff' hA).2 (ae_of_all _ (fun ω hω => by
        have t := (hPath ω hω).sub (tendsto_const_nhds (x := f ω))
        simpa only [D, sub_self, Pi.sub_apply] using t)))
    simpa only [integral_zero] using h
  have hI (n : ℕ) : Integrable (F n) P :=
    (integrable_const C).mono' (hF n) (ae_of_all _ (hBounds n))
  have hi : Integrable f P := (integrable_const C).mono' hf (ae_of_all _ hfBound)
  have hStep (n : ℕ) : ‖(∫ ω, F n ω ∂P) - ∫ ω, f ω ∂P‖ ≤
      ‖∫ ω in A, D n ω ∂P‖ + (2 * C) * P.real Aᶜ := by
    rw [← integral_sub (hI n) hi, ← integral_add_compl hA (hDint n)]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have hm : IsFiniteMeasure (P.restrict Aᶜ) := inferInstance
    have hBound := norm_integral_le_of_norm_le_const (μ := P.restrict Aᶜ) (f := D n) (C := 2 * C)
      (ae_of_all _ (fun ω =>
        (norm_sub_le (F n ω) (f ω)).trans (by linarith only [hBounds n ω, hfBound ω])))
    simpa only [Measure.real, Measure.restrict_apply_univ, mul_comm] using hBound
  have hL := (hMean.sub (tendsto_const_nhds (x := ∫ ω, f ω ∂P))).norm
  have hR := hDlim.norm.add (tendsto_const_nhds (x := (2 * C) * P.real Aᶜ))
  have hFinal := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hStep)
  simpa only [norm_zero, zero_add] using hFinal

/-- Localized terminal laws identify an expectation when the localization
failure tends to zero and the stopped tests share a common bound. -/
theorem integral_eq_of_stopped_grid_limits
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : ℕ → Set Ω) (hA : ∀ m, MeasurableSet (A m))
    (C : ℝ) (F : ℕ → ℕ → Ω → E) (f : Ω → E) (c : E)
    (hF : ∀ m n, AEStronglyMeasurable (F m n) P) (hf : AEStronglyMeasurable f P)
    (hBounds : ∀ m n ω, ‖F m n ω‖ ≤ C) (hfBound : ∀ ω, ‖f ω‖ ≤ C)
    (hPath : ∀ m ω, ω ∈ A m → Tendsto (fun n => F m n ω) atTop (𝓝 (f ω)))
    (hMean : ∀ m, Tendsto (fun n => ∫ ω, F m n ω ∂P) atTop (𝓝 c))
    (hOutside : Tendsto (fun m => P.real (A m)ᶜ) atTop (𝓝 0)) :
    (∫ ω, f ω ∂P) = c := by
  have hBound (m : ℕ) : ‖c - ∫ ω, f ω ∂P‖ ≤ (2 * C) * P.real (A m)ᶜ :=
    integral_expected_error_le_outside_localization P (hA m) C (F m) f c
      (hF m) hf (hBounds m) hfBound (hPath m) (hMean m)
  have hLim := hOutside.const_mul (2 * C)
  have h₀ : ‖c - ∫ ω, f ω ∂P‖ ≤ 0 := by
    have hc := le_of_tendsto_of_tendsto
      (tendsto_const_nhds (x := ‖c - ∫ ω, f ω ∂P‖)) hLim (Eventually.of_forall hBound)
    simpa only [mul_zero] using hc
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h₀ (norm_nonneg _)))).symm

#print axioms integral_eq_of_stopped_grid_limits

end BrownianWinding
