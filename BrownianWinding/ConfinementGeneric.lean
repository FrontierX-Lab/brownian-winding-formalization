import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace BrownianWinding

/-- A probability law and its normalization on an event of positive mass
assign probabilities to any event that differ by at most the discarded mass. -/
theorem normalizeRestrict_event_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E A : Set Ω} (hE : MeasurableSet E) (hA : MeasurableSet A)
    (hPositive : μ E ≠ 0) :
    |μ.real A - ((μ E)⁻¹ • μ.restrict E).real A| ≤ μ.real Eᶜ := by
  let e := μ.real E
  let q := μ.real (A ∩ E) / e
  have he : 0 < e := ENNReal.toReal_pos hPositive (measure_ne_top μ _)
  have hex : μ.real E + μ.real Eᶜ = 1 := by
    simpa only [probReal_univ] using measureReal_add_measureReal_compl (μ := μ) hE
  have hq : 0 ≤ q := div_nonneg measureReal_nonneg he.le
  have hq1 : q ≤ 1 := (div_le_one he).2 (measureReal_mono inter_subset_right (measure_ne_top μ _))
  have hprod : e * q = μ.real (A ∩ E) := by
    dsimp [q]
    rw [mul_div_cancel₀ _ he.ne']
  have hqexit := congrArg (fun s : ℝ => s * q) hex
  change (e + μ.real Eᶜ) * q = 1 * q at hqexit
  rw [add_mul, one_mul, hprod] at hqexit
  have hqexit_nonneg : 0 ≤ μ.real Eᶜ * q := mul_nonneg measureReal_nonneg hq
  have hqexit_le : μ.real Eᶜ * q ≤ μ.real Eᶜ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1
      (measureReal_nonneg : 0 ≤ μ.real Eᶜ)
  have hbad : 0 ≤ μ.real (A ∩ Eᶜ) := measureReal_nonneg
  have hbad_le : μ.real (A ∩ Eᶜ) ≤ μ.real Eᶜ :=
    measureReal_mono inter_subset_right (measure_ne_top μ _)
  have hsplit : μ.real A = μ.real (A ∩ E) + μ.real (A ∩ Eᶜ) := by
    have hset : A = (A ∩ E) ∪ (A ∩ Eᶜ) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    have hd : Disjoint (A ∩ E) (A ∩ Eᶜ) := by
      refine Set.disjoint_left.2 ?_
      exact fun _ h₁ h₂ => h₂.2 h₁.2
    calc
      μ.real A = μ.real ((A ∩ E) ∪ (A ∩ Eᶜ)) := congrArg μ.real hset
      _ = _ := measureReal_union hd (hA.inter hE.compl) (measure_ne_top μ _) (measure_ne_top μ _)
  have hnorm : ((μ E)⁻¹ • μ.restrict E).real A = q := by
    simp only [q, e, Measure.real, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    rw [mul_comm]
  rw [hsplit, hnorm, abs_le]
  exact ⟨by linarith only [hqexit, hbad, hqexit_le],
    by linarith only [hqexit, hbad_le, hqexit_nonneg]⟩

/-- The bound for normalized restriction is attained on the discarded event. -/
theorem normalizeRestrict_compl_error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Set Ω} (hE : MeasurableSet E) :
    |μ.real Eᶜ - ((μ E)⁻¹ • μ.restrict E).real Eᶜ| = μ.real Eᶜ := by
  rw [show ((μ E)⁻¹ • μ.restrict E).real Eᶜ = 0 by
    simp [Measure.real, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hE.compl], sub_zero,
    abs_of_nonneg measureReal_nonneg]

/-- Normalization on a non-null event preserves total mass one. -/
private theorem normalizeRestrict_isProbability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} (hE : μ E ≠ 0) :
    IsProbabilityMeasure ((μ E)⁻¹ • μ.restrict E) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel hE (measure_ne_top μ _)

/-- Separately normalized restrictions of a finite family are the same
measure as the normalized restriction of their product to the rectangle. -/
theorem pi_normalizeRestrict_eq {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (E : ∀ i, Set (Ω i)) (hPositive : ∀ i, μ i (E i) ≠ 0) :
    Measure.pi (fun i => (μ i (E i))⁻¹ • (μ i).restrict (E i)) =
      ((Measure.pi μ) (Set.univ.pi E))⁻¹ • (Measure.pi μ).restrict (Set.univ.pi E) := by
  classical
  let ν (i : ι) := (μ i (E i))⁻¹ • (μ i).restrict (E i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => normalizeRestrict_isProbability (μ i) (hPositive i)
  change Measure.pi ν = _
  refine Measure.pi_eq ?_
  intro A hA
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (MeasurableSet.univ_pi hA),
    ← Set.pi_inter_distrib, Measure.pi_pi, Measure.pi_pi]
  let p := ∏ i, μ i (E i)
  let q := ∏ i, (μ i (E i))⁻¹
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => hPositive i)
  have hp_top : p ≠ ⊤ := ENNReal.prod_ne_top (fun i _ => measure_ne_top (μ i) (E i))
  have hpq : p * q = 1 := by
    dsimp [p, q]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun i _ => ENNReal.mul_inv_cancel (hPositive i) (measure_ne_top (μ i) _))
  have hinv : p⁻¹ = q := by
    calc
      p⁻¹ = p⁻¹ * 1 := (mul_one _).symm
      _ = p⁻¹ * (p * q) := by rw [hpq]
      _ = q := by rw [← mul_assoc, ENNReal.inv_mul_cancel hp hp_top, one_mul]
  change p⁻¹ * (∏ i, μ i (A i ∩ E i)) = ∏ i, ν i (A i)
  rw [hinv]
  dsimp [q]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [ν, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hA i)]

/-- Conditioning independent coordinates on separate events changes any
joint-event probability by at most the sum of the discarded masses. -/
theorem pi_normalizeRestrict_event_error {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] (E : ∀ i, Set (Ω i)) (hE : ∀ i, MeasurableSet (E i))
    (hPositive : ∀ i, μ i (E i) ≠ 0) {A : Set (∀ i, Ω i)} (hA : MeasurableSet A) :
    |(Measure.pi μ).real A - (Measure.pi (fun i => (μ i (E i))⁻¹ • (μ i).restrict (E i))).real A| ≤
      ∑ i, (μ i).real (E i)ᶜ := by
  classical
  let D := Set.univ.pi E
  have hD : MeasurableSet D := MeasurableSet.univ_pi hE
  have hPosD : Measure.pi μ D ≠ 0 := by
    rw [show D = Set.univ.pi E from rfl, Measure.pi_pi]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => hPositive i)
  have hcompl : Dᶜ = ⋃ i, Function.eval i ⁻¹' (E i)ᶜ := by
    ext x
    simp [D, Function.eval, not_forall]
  have hmarginal (i : ι) : (Measure.pi μ).real (Function.eval i ⁻¹' (E i)ᶜ) = (μ i).real (E i)ᶜ := by
    simp only [Measure.real]
    rw [← Set.univ_pi_update_univ, Measure.pi_pi]
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      simp [Function.update, hji]
    · simp
  rw [pi_normalizeRestrict_eq μ E hPositive]
  refine (normalizeRestrict_event_error (Measure.pi μ) hD hA hPosD).trans ?_
  rw [hcompl]
  calc
    _ ≤ ∑ i, (Measure.pi μ).real (Function.eval i ⁻¹' (E i)ᶜ) := measureReal_iUnion_fintype_le _
    _ = _ := Finset.sum_congr rfl (fun i _ => hmarginal i)

end BrownianWinding

#print axioms BrownianWinding.normalizeRestrict_event_error
#print axioms BrownianWinding.normalizeRestrict_compl_error
#print axioms BrownianWinding.pi_normalizeRestrict_eq
#print axioms BrownianWinding.pi_normalizeRestrict_event_error
