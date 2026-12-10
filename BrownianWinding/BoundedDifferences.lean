import BrownianWinding.BoundedDifferencesCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BigOperators

private theorem first_coordinate_mean_oscillation {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (Q : Measure B) [IsProbabilityMeasure Q]
    (f : A × B → ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ p, |f p| ≤ K)
    (d : ℝ) (h : ∀ a a' b, |f (a,b) - f (a',b)| ≤ d) (a a' : A) :
    |(∫ b, f (a,b) ∂Q) - ∫ b, f (a',b) ∂Q| ≤ d := by
  have hInt (a : A) : Integrable (fun b => f (a,b)) Q := by
    have hSlice : Measurable (fun b : B => f (a,b)) := hf.comp measurable_prodMk_left
    apply (integrable_const K).mono' hSlice.aestronglyMeasurable
    exact ae_of_all _ fun b => by simpa only [Real.norm_eq_abs] using hK (a,b)
  have hz := (hInt a).sub (hInt a')
  rw [← integral_sub (hInt a) (hInt a')]
  calc
    _ ≤ ∫ b, |f (a,b) - f (a',b)| ∂Q := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun b => f (a,b) - f (a',b))
    _ ≤ ∫ _b : B, d ∂Q := integral_mono hz.norm (integrable_const d) (h a a')
    _ = d := by simp

/-- The centered bounded-differences functional on a finite independent product
is sub-Gaussian, with parameter the sum of the squared half-oscillations. -/
theorem subgaussian_fin_boundedDifferences {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
    (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (∀ i, Ω i) → ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ w, |f w| ≤ K)
    (d : Fin n → ℝ≥0)
    (h : ∀ (i : Fin n) (u v : ∀ j, Ω j), (∀ j, j ≠ i → u j = v j) →
      |f u - f v| ≤ (d i : ℝ)) :
    HasSubgaussianMGF (fun w => f w - ∫ u, f u ∂Measure.pi ν)
      (∑ i : Fin n, (d i / 2) ^ 2) (Measure.pi ν) := by
  induction n with
  | zero =>
    let w : ∀ i : Fin 0, Ω i := fun i => Fin.elim0 i
    have he : f = fun _ => f w := funext fun v => congrArg f (funext fun i => Fin.elim0 i)
    rw [he]
    simp
  | succ n ih =>
    let i : Fin (n + 1) := 0
    let P := ν i
    let Q := Measure.pi (fun j => ν (i.succAbove j))
    let e := MeasurableEquiv.piFinSuccAbove Ω i
    let g (p : Ω i × (∀ j, Ω (i.succAbove j))) := f (e.symm p)
    let G (x : Ω i) := ∫ y, g (x,y) ∂Q
    let c₀ := (d i / 2) ^ 2
    let c₁ := ∑ j : Fin n, (d (i.succAbove j) / 2) ^ 2
    letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (ν i))
    letI : ∀ j : Fin n, IsProbabilityMeasure (ν (i.succAbove j)) := fun _ => inferInstance
    letI : IsProbabilityMeasure Q := inferInstanceAs
      (IsProbabilityMeasure (Measure.pi (fun j => ν (i.succAbove j))))
    have hE (x : Ω i) (w : ∀ j, Ω (i.succAbove j)) : e.symm (x,w) = i.insertNth x w := rfl
    have hgm : Measurable g := hf.comp e.symm.measurable
    have hgK (p : Ω i × (∀ j, Ω (i.succAbove j))) : |g p| ≤ K := hK _
    have hgi : Integrable g (P.prod Q) := by
      apply (integrable_const K).mono' hgm.aestronglyMeasurable
      exact ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hgK p
    have hGm : Measurable G := hgm.stronglyMeasurable.integral_prod_right'.measurable
    have hGosc (x x' : Ω i) : |G x - G x'| ≤ (d i : ℝ) := by
      apply first_coordinate_mean_oscillation Q g hgm K hgK
      intro a a' b
      apply h i
      rw [hE, hE]
      apply (Fin.forall_iff_succAbove
        (P := fun j => j ≠ i → i.insertNth a b j = i.insertNth a' b j) i).2
      refine ⟨fun bad => (bad rfl).elim, ?_⟩
      intro j _
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have hFirst : HasSubgaussianMGF
        (fun a => G a - ∫ p, g p ∂P.prod Q) c₀ P := by
      rw [integral_prod _ hgi]
      exact subgaussian_centered_of_oscillation P G hGm (d i) hGosc
    have hSecond (a : Ω i) : HasSubgaussianMGF
        (fun b => g (a,b) - G a) c₁ Q := by
      have hTail (j : Fin n) (u v : ∀ l, Ω (i.succAbove l)) (hSame : ∀ l, l ≠ j → u l = v l) :
          |g (a,u) - g (a,v)| ≤ (d (i.succAbove j) : ℝ) := by
        apply h (i.succAbove j)
        rw [hE, hE]
        apply (Fin.forall_iff_succAbove
          (P := fun l => l ≠ i.succAbove j → i.insertNth a u l = i.insertNth a v l) i).2
        refine ⟨fun _ => by simp [Fin.insertNth_apply_same], ?_⟩
        intro l hl
        rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        exact hSame l (fun hlj => hl (congrArg i.succAbove hlj))
      exact ih (fun j => ν (i.succAbove j)) (fun b => g (a,b))
        (hgm.comp measurable_prodMk_left) (fun b => hgK (a,b))
        (fun j => d (i.succAbove j)) hTail
    have hPQ := subgaussian_centered_prod P Q g hgm K hgK c₀ c₁ hFirst hSecond
    have he : MeasurePreserving e (Measure.pi ν) (P.prod Q) :=
      measurePreserving_piFinSuccAbove ν i
    have hm : (∫ p, g p ∂P.prod Q) = ∫ w, f w ∂Measure.pi ν := he.symm.integral_comp' f
    rw [hm, ← he.map_eq] at hPQ
    have hh := HasSubgaussianMGF.of_map e.measurable.aemeasurable hPQ
    rw [Fin.sum_univ_succAbove (fun j => (d j / 2) ^ 2) i]
    have hCenter : (fun p => g p - ∫ w, f w ∂Measure.pi ν) ∘ e =
        fun w => f w - ∫ u, f u ∂Measure.pi ν := by
      funext w
      change f (e.symm (e w)) - _ = _
      rw [e.symm_apply_apply]
    rw [hCenter] at hh
    exact hh

/-- The two-sided bounded-differences inequality on the finite product law. -/
theorem finite_boundedDifferences {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
    (ν : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (ν i)]
    (f : (∀ i, Ω i) → ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ w, |f w| ≤ K)
    (d : Fin n → ℝ≥0)
    (h : ∀ (i : Fin n) (u v : ∀ j, Ω j), (∀ j, j ≠ i → u j = v j) →
      |f u - f v| ≤ (d i : ℝ))
    (a : ℝ) (ha : 0 ≤ a) :
    Measure.pi ν {w | a < |f w - ∫ u, f u ∂Measure.pi ν|} ≤
      ENNReal.ofReal (2 * Real.exp (-(2 * a ^ 2) / ∑ i : Fin n, (d i : ℝ) ^ 2)) := by
  let P := Measure.pi ν
  let X (w : ∀ j, Ω j) := f w - ∫ u, f u ∂P
  let q : ℝ≥0 := ∑ i : Fin n, (d i / 2) ^ 2
  have hq : (q : ℝ) = (∑ i : Fin n, (d i : ℝ) ^ 2) / 4 := by
    simp only [q, NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hSub : HasSubgaussianMGF X q P := subgaussian_fin_boundedDifferences ν f hf K hK d h
  let L := {w | a ≤ X w}
  let R := {w | a ≤ -X w}
  let E := {w | a < |X w|}
  have hER : E ⊆ L ∪ R := by
    intro w hw
    by_contra hn
    change ¬(a ≤ X w ∨ a ≤ -X w) at hn
    change a < |X w| at hw
    have h₁ : X w < a := lt_of_not_ge (fun h₁ => hn (Or.inl h₁))
    have h₂ : -X w < a := lt_of_not_ge (fun h₂ => hn (Or.inr h₂))
    exact (not_lt_of_ge (abs_le.mpr ⟨by linarith, h₁.le⟩)) hw
  have hleft : P.real L ≤ Real.exp (-a ^ 2 / (2 * q)) := hSub.measure_ge_le ha
  have hright : P.real R ≤ Real.exp (-a ^ 2 / (2 * q)) := hSub.neg.measure_ge_le ha
  have hbound : P.real E ≤ 2 * Real.exp (-(2 * a ^ 2) / ∑ i : Fin n, (d i : ℝ) ^ 2) := by
    calc
      _ ≤ (P.real L) + (P.real R) :=
        (measureReal_mono hER).trans (measureReal_union_le L R)
      _ ≤ Real.exp (-a ^ 2 / (2 * q)) + Real.exp (-a ^ 2 / (2 * q)) :=
        add_le_add hleft hright
      _ = _ := by
        rw [hq, show (-a ^ 2 / (2 * ((∑ i : Fin n, (d i : ℝ) ^ 2) / 4))) =
          -(2 * a ^ 2) / ∑ i : Fin n, (d i : ℝ) ^ 2 by ring]
        ring
  change P E ≤ _
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact ENNReal.ofReal_le_ofReal hbound

#print axioms subgaussian_fin_boundedDifferences
#print axioms finite_boundedDifferences

end BrownianWinding
