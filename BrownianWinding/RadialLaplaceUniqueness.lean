import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal Polynomial Topology

abbrev PositiveRadius := Set.Ioi (0 : ℝ)

private theorem integrable_unitContinuous (ρ : Measure unitInterval) [IsFiniteMeasure ρ]
    (f : unitInterval → ℝ) (hf : Continuous f) : Integrable f ρ :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable ρ

private theorem integral_polynomial_eq_of_moments {μ ν : Measure unitInterval}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t : unitInterval, (t : ℝ) ^ n ∂μ) = ∫ t : unitInterval, (t : ℝ) ^ n ∂ν)
    (p : ℝ[X]) :
    (∫ t : unitInterval, p.eval (t : ℝ) ∂μ) = ∫ t : unitInterval, p.eval (t : ℝ) ∂ν := by
  have hRepr : (fun t : unitInterval => p.eval (t : ℝ)) =
      fun t : unitInterval => ∑ n ∈ p.support, p.coeff n * (t : ℝ) ^ n := by
    funext t
    rw [Polynomial.eval_eq_sum] <;> rfl
  have hInt (ρ : Measure unitInterval) [IsFiniteMeasure ρ] (n : ℕ) :
      Integrable (fun t : unitInterval => p.coeff n * (t : ℝ) ^ n) ρ :=
    integrable_unitContinuous ρ _ (continuous_const.mul (continuous_subtype_val.pow n))
  rw [hRepr, integral_finsetSum p.support (fun n _ => hInt μ n),
    integral_finsetSum p.support (fun n _ => hInt ν n)]
  simp only [integral_const_mul, h]

/-- Integer moments determine a finite measure on the compact interval `[0,1]`. -/
theorem unitMeasure_eq_of_moments {μ ν : Measure unitInterval} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ t : unitInterval, (t : ℝ) ^ n ∂μ) = ∫ t : unitInterval, (t : ℝ) ^ n ∂ν) :
    μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let F : C(unitInterval, ℝ) := ⟨fun t => f t, f.continuous⟩
  change (∫ t, F t ∂μ) = ∫ t, F t ∂ν
  by_contra hne
  let D := ‖(∫ t, F t ∂μ) - ∫ t, F t ∂ν‖
  let M := μ.real univ + ν.real univ + 1
  let ε := D / (2 * M)
  have hD : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hM : 0 < M := by
    dsimp [M]
    linarith only [measureReal_nonneg (μ := μ) (s := univ), measureReal_nonneg (μ := ν) (s := univ)]
  have hε : 0 < ε := div_pos hD (mul_pos (by norm_num) hM)
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 F ε hε
  let P : C(unitInterval, ℝ) := p.toContinuousMapOn _
  have hP : (∫ t, P t ∂μ) = ∫ t, P t ∂ν := integral_polynomial_eq_of_moments h p
  have hPoint (t : unitInterval) : ‖F t - P t‖ ≤ ε := by
    rw [norm_sub_rev]
    exact ((P - F).norm_coe_le_norm t).trans hp.le
  have hError (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
      ‖(∫ t, F t ∂ρ) - ∫ t, P t ∂ρ‖ ≤ ε * ρ.real univ := by
    rw [← integral_sub (integrable_unitContinuous ρ _ F.continuous)
      (integrable_unitContinuous ρ _ P.continuous)]
    exact norm_integral_le_of_norm_le_const (ae_of_all _ hPoint)
  have hDiff : (∫ t, F t ∂μ) - ∫ t, F t ∂ν =
      ((∫ t, F t ∂μ) - ∫ t, P t ∂μ) - ((∫ t, F t ∂ν) - ∫ t, P t ∂ν) := by
    rw [hP]
    ring
  have hUpper : D ≤ ε * (μ.real univ + ν.real univ) := by
    dsimp only [D]
    rw [hDiff]
    exact ((norm_sub_le _ _).trans (add_le_add (hError μ) (hError ν))).trans_eq (mul_add _ _ _).symm
  have hSmall : μ.real univ + ν.real univ < 2 * M := by dsimp only [M] at *; linarith only [hM]
  have hIdentity : ε * (2 * M) = D := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hM.ne')
  exact (not_lt_of_ge hUpper) ((mul_lt_mul_of_pos_left hSmall hε).trans_eq hIdentity)

/-- Compress positive radii into the unit interval using the Laplace argument. -/
noncomputable def radialLaplaceArgument (r : ℝ) : unitInterval :=
  ⟨Real.exp (-r ^ 2), (Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.mpr (sq_nonneg r))⟩

private theorem continuous_radialLaplaceArgument : Continuous radialLaplaceArgument := by
  exact (Real.continuous_exp.comp ((continuous_id.pow 2).neg)).subtype_mk _

private theorem radialLaplaceArgument_injOn : InjOn radialLaplaceArgument (Ioi (0 : ℝ)) := by
  intro r hr s hs heq
  have harg : -(r ^ 2) = -(s ^ 2) := Real.exp_injective (congrArg Subtype.val heq)
  exact (sq_eq_sq₀ hr.le hs.le).1 (neg_injective harg)

private theorem radialLaplaceEmbedding : MeasurableEmbedding
    ((Ioi (0 : ℝ)).domRestrict radialLaplaceArgument) :=
  continuous_radialLaplaceArgument.continuousOn.measurableEmbedding measurableSet_Ioi radialLaplaceArgument_injOn

/-- Finite positive-radius measures are determined by the Laplace tests at the
nonnegative integers. The integer zero records the total mass. -/
theorem positiveRadiusMeasure_eq_of_integerLaplace {μ ν : Measure PositiveRadius}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ r : PositiveRadius, Real.exp (-(n : ℝ) * (r : ℝ) ^ 2) ∂μ) =
      ∫ r : PositiveRadius, Real.exp (-(n : ℝ) * (r : ℝ) ^ 2) ∂ν) :
    μ = ν := by
  let T := (Ioi (0 : ℝ)).domRestrict radialLaplaceArgument
  have hT : MeasurableEmbedding T := radialLaplaceEmbedding
  apply hT.map_injective
  apply unitMeasure_eq_of_moments
  intro n
  have hMeas : Measurable (fun t : unitInterval => (t : ℝ) ^ n) := (continuous_subtype_val.pow n).measurable
  rw [integral_map hT.measurable.aemeasurable hMeas.aestronglyMeasurable,
    integral_map hT.measurable.aemeasurable hMeas.aestronglyMeasurable]
  have hf : (fun r : PositiveRadius => ((T r : unitInterval) : ℝ) ^ n) =
      fun r : PositiveRadius => Real.exp (-(n : ℝ) * (r : ℝ) ^ 2) := by
    funext r
    change Real.exp (-((r : ℝ) ^ 2)) ^ n = _
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hf]
  exact h n

/-- Cancel a radial tilt wherever the weight is strictly positive and finite.
This applies to restricted measures on compact annuli and also to the full
positive-radius space when the bounds hold pointwise there. -/
theorem measure_eq_of_finitePositiveWeight {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {w : X → ℝ≥0∞} (hw : Measurable w)
    (hμ : ∀ᵐ x ∂μ, w x ≠ 0 ∧ w x ≠ ∞) (hν : ∀ᵐ x ∂ν, w x ≠ 0 ∧ w x ≠ ∞)
    (h : μ.withDensity w = ν.withDensity w) : μ = ν := by
  calc
    _ = (μ.withDensity w).withDensity (fun x => (w x)⁻¹) :=
      (withDensity_inv_same hw (hμ.mono fun _ h => h.1) (hμ.mono fun _ h => h.2)).symm
    _ = (ν.withDensity w).withDensity (fun x => (w x)⁻¹) := by rw [h]
    _ = _ := withDensity_inv_same hw (hν.mono fun _ h => h.1) (hν.mono fun _ h => h.2)

/-- If a positive law agrees with the difference of the two parts of a
proposed density, the negative part has zero measure. This records
nonnegativity before taking the canonical `ENNReal.ofReal` density. -/
theorem ae_nonneg_and_measure_eq_of_signedDensity {X : Type*} [MeasurableSpace X]
    (ρ μ : Measure X) {f : X → ℝ} (hf : Measurable f)
    (h : μ + ρ.withDensity (fun x => ENNReal.ofReal (-f x)) =
      ρ.withDensity (fun x => ENNReal.ofReal (f x))) :
    (∀ᵐ x ∂ρ, 0 ≤ f x) ∧ μ = ρ.withDensity (fun x => ENNReal.ofReal (f x)) := by
  let νminus := ρ.withDensity (fun x => ENNReal.ofReal (-f x))
  let νplus := ρ.withDensity (fun x => ENNReal.ofReal (f x))
  have hLe : νminus ≤ νplus := (Measure.le_add_left le_rfl : νminus ≤ μ + νminus).trans_eq h
  have hSing : νminus ⟂ₘ νplus := (withDensity_ofReal_mutuallySingular (μ := ρ) hf).symm
  have hZero : νminus = 0 := Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (Measure.absolutelyContinuous_of_le hLe) hSing
  have hNeg := withDensity_eq_zero (hf.neg.ennreal_ofReal.aemeasurable) hZero
  have hPos : ∀ᵐ x ∂ρ, 0 ≤ f x := hNeg.mono fun x hx => neg_nonpos.mp (ENNReal.ofReal_eq_zero.mp hx)
  exact ⟨hPos, by simpa only [hZero, add_zero] using (show μ + νminus = νplus from h)⟩

end BrownianWinding
