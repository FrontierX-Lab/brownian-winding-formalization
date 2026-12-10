import BrownianWinding.WalkProduct
import BrownianWinding.WalkSuffixMoments
import BrownianWinding.KacExponentialTail

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal

private noncomputable def walkSuffix {T : ℕ} (f : ℂ → ℝ) (x : ℂ)
    (j : ℕ) (v : Fin T → ℂ) : ℝ :=
  ∑ i : Fin T, if j ≤ i.val then f (gaussianWalkPosition x v i.val) else 0

private theorem measurable_walkSuffix {T : ℕ} {f : ℂ → ℝ} (hf : Measurable f)
    (x : ℂ) (j : ℕ) : Measurable (walkSuffix (T := T) f x j) := by
  unfold walkSuffix
  apply Finset.measurable_fun_sum
  intro i _
  by_cases h : j ≤ i.val
  · simp only [if_pos h]
    exact hf.comp (measurable_gaussianWalkPosition (T := T) x i.val)
  · simpa only [if_neg h] using
      (measurable_const : Measurable fun _ : Fin T → ℂ => (0 : ℝ))

private theorem walkSuffix_nonneg_le {T : ℕ} (f : ℂ → ℝ) (x : ℂ)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (j : ℕ) (v : Fin T → ℂ) :
    0 ≤ walkSuffix f x j v ∧ walkSuffix f x j v ≤ (T : ℝ) := by
  unfold walkSuffix
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    split <;> simp [(hf _).1]
  · have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T)))
      (f := fun i => if j ≤ i.val then f (gaussianWalkPosition x v i.val) else 0)
      (g := fun _ => (1 : ℝ)) (fun i _ => by split <;> simp [(hf _).2])
    simpa using h

private theorem walkSuffix_append {A B : ℕ} (f : ℂ → ℝ) (x : ℂ)
    (u : Fin A → ℂ) (v : Fin B → ℂ) :
    walkSuffix f x A (Fin.append u v) =
      walkOccupation f (gaussianWalkPosition x u A) v := by
  unfold walkSuffix walkOccupation
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd,
    show ∀ i : Fin A, ¬A ≤ i.val from fun i => not_le_of_gt i.isLt,
    show ∀ i : Fin B, A ≤ A + i.val from fun i => Nat.le_add_right _ _,
    if_false, if_true, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  rw [gaussianWalkPosition_append_right]

private theorem integrable_of_nonneg_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → ℝ} (hF : Measurable F) (c : ℝ)
    (h : ∀ w, 0 ≤ F w ∧ F w ≤ c) : Integrable F P := by
  refine (integrable_const c).mono' hF.aestronglyMeasurable ?_
  exact ae_of_all _ fun w => (Real.norm_of_nonneg (h w).1).le.trans (h w).2

private theorem integrable_walkSuffix_term {T : ℕ} {f : ℂ → ℝ} (hf : Measurable f)
    (hBounds : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (x : ℂ) (j k : ℕ) :
    Integrable (fun v => f (gaussianWalkPosition (T := T) x v j) *
      (walkSuffix f x j v) ^ k) (gaussianWalkLaw T) := by
  have := gaussianWalkLaw_isProbabilityMeasure T
  apply integrable_of_nonneg_bounded
    ((hf.comp (measurable_gaussianWalkPosition x j)).mul ((measurable_walkSuffix hf x j).pow_const k))
    ((T : ℝ) ^ k)
  intro v
  obtain ⟨h₀, h₁⟩ := walkSuffix_nonneg_le f x hBounds j v
  obtain ⟨hg₀, hg₁⟩ := hBounds (gaussianWalkPosition x v j)
  refine ⟨mul_nonneg hg₀ (pow_nonneg h₀ _), ?_⟩
  change f (gaussianWalkPosition x v j) * (walkSuffix f x j v) ^ k ≤ _
  simpa only [one_mul] using
    mul_le_mul hg₁ (pow_le_pow_left₀ h₀ h₁ _) (pow_nonneg h₀ _) zero_le_one

private theorem integral_walkSuffix_term_le {T : ℕ} {f : ℂ → ℝ} (hf : Measurable f)
    (hBounds : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (x : ℂ) {j : ℕ} (hj : j ≤ T) (k : ℕ)
    (M : ℝ) (hTail : ∀ y : ℂ, (∫ v, (walkOccupation f y v) ^ k ∂gaussianWalkLaw (T - j)) ≤ M) :
    (∫ v, f (gaussianWalkPosition x v j) * (walkSuffix f x j v) ^ k ∂gaussianWalkLaw T) ≤
      M * ∫ v, f (gaussianWalkPosition x v j) ∂gaussianWalkLaw T := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + B - j = B by omega] at hTail
  have hTail' (y : ℂ) : (∫ v, (walkOccupation f y v) ^ k ∂gaussianWalkLaw B) ≤ M := by
    exact hTail y
  have := gaussianWalkLaw_isProbabilityMeasure j
  have := gaussianWalkLaw_isProbabilityMeasure B
  have := gaussianWalkLaw_isProbabilityMeasure (j + B)
  let P := gaussianWalkLaw j
  let Q := gaussianWalkLaw B
  haveI : IsProbabilityMeasure P := gaussianWalkLaw_isProbabilityMeasure j
  haveI : IsProbabilityMeasure Q := gaussianWalkLaw_isProbabilityMeasure B
  let e := gaussianWalkAppend j B
  let z (u : Fin j → ℂ) := gaussianWalkPosition x u j
  let H (p : (Fin j → ℂ) × (Fin B → ℂ)) := f (z p.1) * (walkOccupation f (z p.1) p.2) ^ k
  have hMeasZ : Measurable z := measurable_gaussianWalkPosition x j
  have hH : Integrable H (P.prod Q) := by
    have hJoint : Measurable (fun p : (Fin j → ℂ) × (Fin B → ℂ) => (z p.1, p.2)) :=
      (hMeasZ.comp measurable_fst).prodMk measurable_snd
    apply integrable_of_nonneg_bounded
      ((hf.comp (hMeasZ.comp measurable_fst)).mul
        (((measurable_walkOccupation_joint hf).comp hJoint).pow_const k)) ((B : ℝ) ^ k)
    intro p
    obtain ⟨hh₀, hh₁⟩ := walkOccupation_nonneg_le f hBounds (z p.1) p.2
    obtain ⟨hf₀, hf₁⟩ := hBounds (z p.1)
    exact ⟨mul_nonneg hf₀ (pow_nonneg hh₀ _), by
      change f (z p.1) * (walkOccupation f (z p.1) p.2) ^ k ≤ _
      simpa only [one_mul] using
        mul_le_mul hf₁ (pow_le_pow_left₀ hh₀ hh₁ _) (pow_nonneg hh₀ _) zero_le_one⟩
  have hiF : Integrable (fun u => f (z u)) P :=
    integrable_of_nonneg_bounded (hf.comp hMeasZ) 1 (fun u => hBounds (z u))
  have he := measurePreserving_gaussianWalkAppend j B
  calc
    _ = ∫ p, H p ∂P.prod Q := by
      rw [← he.integral_comp']
      apply integral_congr_ae
      apply ae_of_all
      rintro ⟨u, v⟩
      change f (gaussianWalkPosition x (gaussianWalkAppend j B (u,v)) j) *
        (walkSuffix f x j (gaussianWalkAppend j B (u,v))) ^ k = _
      rw [gaussianWalkAppend_apply, gaussianWalkPosition_append_left x u v le_rfl, walkSuffix_append]
    _ = ∫ u, ∫ v, H (u,v) ∂Q ∂P := integral_prod _ hH
    _ ≤ ∫ u, M * f (z u) ∂P := by
      apply integral_mono hH.integral_prod_left (hiF.const_mul _)
      intro u
      change (∫ v, f (z u) * (walkOccupation f (z u) v) ^ k ∂Q) ≤ M * f (z u)
      rw [integral_const_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hTail' _) (hBounds _).1
    _ = M * ∫ p : (Fin j → ℂ) × (Fin B → ℂ), f (z p.1) ∂P.prod Q := by
      rw [integral_const_mul]
      change M * (∫ u, (f ∘ z) u ∂P) =
        M * ∫ p : (Fin j → ℂ) × (Fin B → ℂ), (f ∘ z) p.1 ∂P.prod Q
      rw [integral_fun_fst (f ∘ z), probReal_univ, one_smul]
    _ = _ := by
      rw [← he.integral_comp']
      congr 1
      apply integral_congr_ae
      exact ae_of_all _ fun ⟨u,v⟩ => by
        change f (z u) = f (gaussianWalkPosition x (gaussianWalkAppend j B (u, v)) j)
        rw [gaussianWalkAppend_apply, gaussianWalkPosition_append_left x u v le_rfl]

/-- Kac's factorial moment bound for the actual finite Gaussian walk. The same
uniform potential controls each shorter horizon in the induction. -/
theorem gaussianWalk_kac_moment_bound (T : ℕ) {f : ℂ → ℝ} (hf : Measurable f)
    (hBounds : ∀ z, 0 ≤ f z ∧ f z ≤ 1) {U : ℝ} (hU : 0 < U)
    (hPotential : ∀ x, walkPotential T f x ≤ U) :
    ∀ (k A : ℕ), A ≤ T → ∀ x,
      (∫ v, (walkOccupation f x v) ^ k ∂gaussianWalkLaw A) ≤ (k.factorial : ℝ) * U ^ k := by
  intro k
  induction k with
  | zero =>
    intro A hA x
    have := gaussianWalkLaw_isProbabilityMeasure A
    simp
  | succ k ih =>
    intro A hA x
    have := gaussianWalkLaw_isProbabilityMeasure A
    let c := (k : ℝ) + 1
    let M := (k.factorial : ℝ) * U ^ k
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hM : 0 ≤ M := by dsimp [M]; positivity
    let X (i : Fin A) (v : Fin A → ℂ) := f (gaussianWalkPosition x v i.val)
    let G (i : Fin A) (v : Fin A → ℂ) := X i v * (walkSuffix f x i.val v) ^ k
    have hG (i : Fin A) : Integrable (G i) (gaussianWalkLaw A) :=
      integrable_walkSuffix_term hf hBounds x i.val k
    have hX (i : Fin A) : Integrable (X i) (gaussianWalkLaw A) :=
      integrable_of_nonneg_bounded (hf.comp (measurable_gaussianWalkPosition x i.val)) 1
        (fun _ => hBounds _)
    have hO : Integrable (fun v => (walkOccupation f x v) ^ (k + 1)) (gaussianWalkLaw A) := by
      apply integrable_of_nonneg_bounded ((measurable_walkOccupation hf x).pow_const _)
        ((A : ℝ) ^ (k + 1))
      intro v
      obtain ⟨h₀,h₁⟩ := walkOccupation_nonneg_le f hBounds x v
      exact ⟨pow_nonneg h₀ _, pow_le_pow_left₀ h₀ h₁ _⟩
    have hPoint (v : Fin A → ℂ) :
        (walkOccupation f x v) ^ (k + 1) ≤ c * ∑ i : Fin A, G i v := by
      have hS := finset_sum_pow_succ_le_suffix (Finset.univ : Finset (Fin A))
        (fun i => X i v) (fun i => (hBounds _).1) k
      change _ ≤ ((k : ℝ) + 1) * ∑ i : Fin A, f (gaussianWalkPosition x v i.val) *
        (walkSuffix f x i.val v) ^ k
      simpa only [Finset.sum_filter, X, walkOccupation, walkSuffix, Fin.le_def] using hS
    have hBoundTerm (i : Fin A) : (∫ v, G i v ∂gaussianWalkLaw A) ≤
        M * ∫ v, X i v ∂gaussianWalkLaw A :=
      integral_walkSuffix_term_le hf hBounds x i.isLt.le k M
        (fun y => ih (A - i.val) ((Nat.sub_le _ _).trans hA) y)
    have hPot := (walkPotential_mono_time hf hBounds x hA).trans (hPotential x)
    calc
      _ ≤ ∫ v, c * ∑ i : Fin A, G i v ∂gaussianWalkLaw A :=
        integral_mono hO ((integrable_finsetSum _ (fun i _ => hG i)).const_mul c) hPoint
      _ = c * ∑ i : Fin A, ∫ v, G i v ∂gaussianWalkLaw A := by
        rw [integral_const_mul, integral_finsetSum _ (fun i _ => hG i)]
      _ ≤ c * ∑ i : Fin A, M * ∫ v, X i v ∂gaussianWalkLaw A :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hBoundTerm i)) hc
      _ = c * M * walkPotential A f x := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hX i)]
        change c * (M * walkPotential A f x) = c * M * walkPotential A f x
        exact (mul_assoc _ _ _).symm
      _ ≤ c * M * U := mul_le_mul_of_nonneg_left hPot (mul_nonneg hc hM)
      _ = ((k + 1).factorial : ℝ) * U ^ (k + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        dsimp [c, M]
        ring

/-- The exponential tail (5.3), including time zero and all finite horizons. -/
theorem walkPotential_exponential_tail_verified (T : ℕ) (f : ℂ → ℝ) (hf : Measurable f)
    (hfBound : ∀ z, 0 ≤ f z ∧ f z ≤ 1) {U : ℝ} (hU : 0 < U)
    (hPotential : ∀ x, walkPotential T f x ≤ U) (x : ℂ) (a : ℝ) :
    gaussianWalkLaw T {v | 2 * U * a <
        ∑ j : Fin T, f (gaussianWalkPosition x v j.val)} ≤
      ENNReal.ofReal (2 * Real.exp (-a)) := by
  have := gaussianWalkLaw_isProbabilityMeasure T
  exact exponential_tail_of_kac_moments (gaussianWalkLaw T) (walkOccupation f x)
    (measurable_walkOccupation hf x) (Nat.cast_nonneg _) hU (walkOccupation_nonneg_le f hfBound x)
    (fun k => gaussianWalk_kac_moment_bound T hf hfBound hU hPotential k T le_rfl x) a

#print axioms gaussianWalk_kac_moment_bound
#print axioms walkPotential_exponential_tail_verified

end BrownianWinding
