import BrownianWinding.LocalJumpTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace BrownianWinding

universe u

/-- The probability of a single atom of an integer-valued random variable. -/
noncomputable def integerAtom {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℤ) (k : ℤ) : ℝ :=
  μ.real {ω | X ω = k}

/-- The probability that the integer-valued coordinates sum exactly to `v`. -/
noncomputable def sumAtom {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {m : ℕ} (X : Fin m → Ω → ℤ) (v : ℤ) : ℝ :=
  integerAtom μ (fun ω => ∑ i, X i ω) v

/-- The atomwise hypotheses of Lemma 4.1. The atoms at `0`, `-1` and `1`
are unrestricted. -/
structure AtomTailBounds {m : ℕ} (p : Fin m → ℤ → ℝ) (c : Fin m → ℝ)
    (C₀ L : ℝ) : Prop where
  one_le_scale : 1 ≤ L
  coeff_nonneg : ∀ i, 0 ≤ c i
  coeff_le : ∀ i, c i ≤ C₀ * L
  atom_le : ∀ (i : Fin m) (k : ℤ), 2 ≤ |(k : ℝ)| → p i k ≤ C₀ * c i / (k : ℝ)^2
  atom_error : ∀ (i : Fin m) (k : ℤ), 2 ≤ |(k : ℝ)| →
    |p i k - c i / (k : ℝ)^2| ≤
      (C₀ * c i / (k : ℝ)^2) * (1 / |(k : ℝ)| + L^2 / (k : ℝ)^2)

/-- The sum of the absolute values of the coordinates other than `i`. -/
noncomputable def otherAbsSum {m : ℕ} (x : Fin m → ℤ) (i : Fin m) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, |(x j : ℝ)|

private theorem abs_sum_le_sum_abs_intCast {m : ℕ} (s : Finset (Fin m)) (x : Fin m → ℤ) :
    |((∑ i ∈ s, x i : ℤ) : ℝ)| ≤ ∑ i ∈ s, |(x i : ℝ)| := by
  rw [Int.cast_sum]
  exact Finset.abs_sum_le_sum_abs (fun i => (x i : ℝ)) s

/-- In the exact-sum event, a coordinate whose complement has absolute mass
at most one fourth of the target is uniquely determined. -/
theorem oneBigJump_dominant_unique {m : ℕ} (x : Fin m → ℤ) (v : ℤ) (hv : 0 < |(v : ℝ)|)
    (hx : (∑ i, x i) = v) (i j : Fin m)
    (hi : otherAbsSum x i ≤ |(v : ℝ)| / 4) (hj : otherAbsSum x j ≤ |(v : ℝ)| / 4) : i = j := by
  classical
  by_contra hne
  have hsum : |(v : ℝ)| ≤ ∑ k, |(x k : ℝ)| :=
    hx ▸ abs_sum_le_sum_abs_intCast Finset.univ x
  have hadd : |(x i : ℝ)| + otherAbsSum x i = ∑ k, |(x k : ℝ)| := by
    unfold otherAbsSum
    exact Finset.add_sum_erase Finset.univ (fun k => |(x k : ℝ)|) (Finset.mem_univ i)
  have hmem : i ∈ Finset.univ.erase j := by simp [hne]
  have habs : |(x i : ℝ)| ≤ otherAbsSum x j :=
    Finset.single_le_sum (fun k _ => abs_nonneg (x k : ℝ)) hmem
  linarith

/-- If no coordinate is dominant at the exact atom, two distinct coordinates
are large at the two cutoffs used in the remainder bound of Lemma 4.1. -/
theorem oneBigJump_exists_large_pair {m : ℕ} (x : Fin m → ℤ) (v : ℤ)
    (hv : 0 < |(v : ℝ)|) (hx : (∑ i, x i) = v)
    (hrest : ∀ i, |(v : ℝ)| / 4 < otherAbsSum x i) :
    ∃ i j : Fin m, i ≠ j ∧ |(v : ℝ)| ≤ (m : ℝ) * |(x i : ℝ)| ∧
      |(v : ℝ)| < 4 * (m : ℝ) * |(x j : ℝ)| := by
  classical
  have hsum : |(v : ℝ)| ≤ ∑ k, |(x k : ℝ)| :=
    hx ▸ abs_sum_le_sum_abs_intCast Finset.univ x
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
    linarith
  obtain ⟨i, hi, hmaxi⟩ := Finset.exists_max_image Finset.univ (fun k => |(x k : ℝ)|) hne
  have hisize : |(v : ℝ)| ≤ (m : ℝ) * |(x i : ℝ)| := by
    calc
      |(v : ℝ)| ≤ ∑ k, |(x k : ℝ)| := hsum
      _ ≤ ∑ _k : Fin m, |(x i : ℝ)| := Finset.sum_le_sum hmaxi
      _ = _ := by simp
  have herasene : (Finset.univ.erase i).Nonempty := by
    by_contra h
    have hsmall := hrest i
    rw [otherAbsSum, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsmall
    linarith
  obtain ⟨j, hj, hmaxj⟩ := Finset.exists_max_image (Finset.univ.erase i)
    (fun k => |(x k : ℝ)|) herasene
  have hjne := Finset.ne_of_mem_erase hj
  have hjsize : otherAbsSum x i ≤ (m : ℝ) * |(x j : ℝ)| := by
    calc
      otherAbsSum x i ≤ ∑ _k ∈ Finset.univ.erase i, |(x j : ℝ)| := Finset.sum_le_sum hmaxj
      _ ≤ ∑ _k : Fin m, |(x j : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity)
      _ = _ := by simp
  exact ⟨i, j, hjne.symm, hisize, by linarith [hrest i]⟩

/-- Disintegration of an exact integer sum over a countable independent
rest tuple. The restriction can be any set of rest states. -/
theorem exactSum_given_countable_rest {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Countable β]
    {μ : Measure Ω} {X : Ω → ℤ} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hIndep : IndepFun X Y μ)
    (f : β → ℤ) (E : Set β) (v : ℤ) :
    μ {ω | X ω + f (Y ω) = v ∧ Y ω ∈ E} =
      ∑' y : E, μ (X ⁻¹' {v - f y}) * μ (Y ⁻¹' {↑y}) := by
  let events (y : E) := X ⁻¹' {v - f y} ∩ Y ⁻¹' {↑y}
  have hsplit : {ω | X ω + f (Y ω) = v ∧ Y ω ∈ E} = ⋃ y : E, events y := by
    ext ω
    constructor
    · intro hω
      change X ω + f (Y ω) = v ∧ Y ω ∈ E at hω
      exact mem_iUnion.mpr ⟨⟨Y ω, hω.2⟩, eq_sub_of_add_eq hω.1, rfl⟩
    · intro hω
      obtain ⟨y, hy⟩ := mem_iUnion.mp hω
      have hx : X ω = v - f y := hy.1
      have hy' : Y ω = y := hy.2
      change X ω + f (Y ω) = v ∧ Y ω ∈ E
      rw [hy', hx]
      exact ⟨sub_add_cancel _ _, y.property⟩
  have hpair : Pairwise (fun y z => Disjoint (events y) (events z)) := by
    intro y z hyz
    apply Set.disjoint_left.2
    intro ω hωy hωz
    have hy : Y ω = y := hωy.2
    have hz : Y ω = z := hωz.2
    exact hyz (Subtype.ext (hy.symm.trans hz))
  have hmeas (y : E) : MeasurableSet (events y) :=
    (hX (measurableSet_singleton _)).inter (hY (measurableSet_singleton _))
  rw [hsplit, measure_iUnion hpair hmeas]
  exact tsum_congr (fun _ => hIndep.measure_inter_preimage_eq_mul _ _
    (measurableSet_singleton _) (measurableSet_singleton _))

/-- Integral form of the exact-sum disintegration, as used in the
contribution from each dominant coordinate. -/
theorem exactSum_given_countable_rest_integral {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℤ} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hIndep : IndepFun X Y μ)
    (f : β → ℤ) (E : Set β) (v : ℤ) :
    μ.real {ω | X ω + f (Y ω) = v ∧ Y ω ∈ E} =
      ∫ ω in Y ⁻¹' E, integerAtom μ X (v - f (Y ω)) ∂μ := by
  let g (y : β) : ℝ≥0∞ := μ (X ⁻¹' {v - f y})
  have hg : Measurable g := measurable_of_countable g
  have hlin : μ {ω | X ω + f (Y ω) = v ∧ Y ω ∈ E} = ∫⁻ ω in Y ⁻¹' E, g (Y ω) ∂μ := by
    rw [exactSum_given_countable_rest hX hY hIndep f E v,
      ← setLIntegral_map E.to_countable.measurableSet hg hY, lintegral_countable g E.to_countable]
    exact tsum_congr (fun _ => by rw [Measure.map_apply hY (measurableSet_singleton _)])
  rw [Measure.real, hlin]
  exact (integral_toReal (hg.comp hY).aemeasurable (Eventually.of_forall (fun _ =>
    (measure_ne_top μ _).lt_top))).symm

/-- A uniform point-mass bound of the independent coordinate factors out
of the exact-sum event after imposing any restriction on the rest. -/
theorem exactSum_given_countable_rest_le {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Countable β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℤ} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (hIndep : IndepFun X Y μ)
    (f : β → ℤ) (E : Set β) (v : ℤ) {K : ℝ} (hK : 0 ≤ K)
    (hpoint : ∀ y ∈ E, integerAtom μ X (v - f y) ≤ K) :
    μ.real {ω | X ω + f (Y ω) = v ∧ Y ω ∈ E} ≤ K * μ.real (Y ⁻¹' E) := by
  have hset : Y ⁻¹' E = ⋃ y : E, Y ⁻¹' {↑y} := by
    ext ω
    constructor
    · intro hω
      exact mem_iUnion.2 ⟨⟨Y ω, hω⟩, rfl⟩
    · intro hω
      obtain ⟨y, hy⟩ := mem_iUnion.1 hω
      change Y ω = ↑y at hy
      change Y ω ∈ E
      rw [hy]
      exact y.property
  have hpair : Pairwise (fun y z : E => Disjoint (Y ⁻¹' {↑y}) (Y ⁻¹' {↑z})) := by
    intro y z hyz
    apply Set.disjoint_left.2
    intro ω h₁ h₂
    exact hyz (Subtype.ext ((show Y ω = ↑y from h₁).symm.trans h₂))
  have hsum : μ (Y ⁻¹' E) = ∑' y : E, μ (Y ⁻¹' {↑y}) := by
    rw [hset, measure_iUnion hpair (fun _ => hY (measurableSet_singleton _))]
  have hmap : μ {ω | X ω + f (Y ω) = v ∧ Y ω ∈ E} ≤ ENNReal.ofReal K * μ (Y ⁻¹' E) := by
    rw [exactSum_given_countable_rest hX hY hIndep f E v, hsum, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro y
    apply mul_le_mul' _ le_rfl
    have hu : (μ (X ⁻¹' {v - f y})).toReal ≤ K := hpoint y y.property
    calc
      μ (X ⁻¹' {v - f y}) = ENNReal.ofReal ((μ (X ⁻¹' {v - f y})).toReal) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hu
  have hprod : ENNReal.ofReal K * μ (Y ⁻¹' E) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] using
    ENNReal.toReal_mono hprod hmap

/-- The exact-sum points where the `i`th coordinate dominates. -/
noncomputable def dominantAtomSet {Ω : Type*} {m : ℕ} (X : Fin m → Ω → ℤ)
    (v : ℤ) (i : Fin m) : Set Ω :=
  {ω | (∑ k, X k ω) = v ∧ otherAbsSum (fun k => X k ω) i ≤ |(v : ℝ)| / 4}

/-- The exact-sum points with the two large coordinates used to bound the
part left over after the dominant events. -/
noncomputable def twoLargeAtomsSet {Ω : Type*} {m : ℕ} (X : Fin m → Ω → ℤ)
    (v : ℤ) (i j : Fin m) : Set Ω :=
  {ω | (∑ k, X k ω) = v ∧ |(v : ℝ)| ≤ (m : ℝ) * |(X i ω : ℝ)| ∧
    |(v : ℝ)| < 4 * (m : ℝ) * |(X j ω : ℝ)|}

/-- Split the exact atom into the disjoint dominant events, then bound the
remaining probability by a union over distinct pairs. -/
theorem oneBigJump_split_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℤ} (hX : ∀ i, Measurable (X i))
    {v : ℤ} (hv : 0 < |(v : ℝ)|) :
    ∃ R : ℝ, 0 ≤ R ∧
      sumAtom μ X v = (∑ i, μ.real (dominantAtomSet X v i)) + R ∧
      R ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, μ.real (twoLargeAtomsSet X v i j) := by
  classical
  let S : Set Ω := {ω | (∑ k, X k ω) = v}
  let F : Fin m → Set Ω := dominantAtomSet X v
  let R := S \ ⋃ i, F i
  have measurable_tuple (s : Set (Fin m → ℤ)) :
      MeasurableSet ((fun ω i => X i ω) ⁻¹' s) :=
    (Measurable.of_eval hX) s.to_countable.measurableSet
  have hS : MeasurableSet S := measurable_tuple {x | (∑ k, x k) = v}
  have hF (i : Fin m) : MeasurableSet (F i) :=
    measurable_tuple {x | (∑ k, x k) = v ∧ otherAbsSum x i ≤ |(v : ℝ)| / 4}
  have hR : MeasurableSet R := hS.diff (MeasurableSet.iUnion hF)
  have hpair : Pairwise (fun i j => Disjoint (F i) (F j)) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro ω hi hj
    exact hij (oneBigJump_dominant_unique (fun k => X k ω) v hv hi.1 i j hi.2 hj.2)
  have hsub : (⋃ i, F i) ⊆ S := by
    intro ω hω
    obtain ⟨i, hi⟩ := mem_iUnion.mp hω
    exact hi.1
  have hsplit : S = (⋃ i, F i) ∪ R := by
    ext ω
    constructor
    · intro hω
      by_cases h : ω ∈ ⋃ i, F i
      · exact Or.inl h
      · exact Or.inr ⟨hω, h⟩
    · rintro (h | h)
      · exact hsub h
      · exact h.1
  have hd : Disjoint (⋃ i, F i) R := by
    apply Set.disjoint_left.2
    exact fun _ h₁ h₂ => h₂.2 h₁
  have hRsub : R ⊆ ⋃ i, ⋃ j ∈ Finset.univ.erase i, twoLargeAtomsSet X v i j := by
    intro ω hω
    have hx : (∑ k, X k ω) = v := hω.1
    have hrest (i : Fin m) : |(v : ℝ)| / 4 < otherAbsSum (fun k => X k ω) i := by
      apply lt_of_not_ge
      intro h
      exact hω.2 (mem_iUnion.2 ⟨i, hx, h⟩)
    obtain ⟨i, j, hij, hi, hj⟩ := oneBigJump_exists_large_pair (fun k => X k ω) v hv hx hrest
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨by simp [hij.symm], hx, hi, hj⟩⟩⟩
  refine ⟨μ.real R, measureReal_nonneg, ?_, ?_⟩
  · change μ.real S = (∑ i, μ.real (F i)) + μ.real R
    rw [hsplit, measureReal_union hd hR, measureReal_iUnion_fintype hpair hF]
  · calc
      μ.real R ≤ μ.real (⋃ i, ⋃ j ∈ Finset.univ.erase i, twoLargeAtomsSet X v i j) :=
        measureReal_mono hRsub
      _ ≤ ∑ i, μ.real (⋃ j ∈ Finset.univ.erase i, twoLargeAtomsSet X v i j) :=
        measureReal_iUnion_fintype_le _
      _ ≤ _ := Finset.sum_le_sum (fun i _ => measureReal_biUnion_finset_le _ _)


private theorem inverse_square_shift {x n : ℝ} (hn : 0 < n)
    (hxlo : n / 2 ≤ x) (hxhi : x ≤ 3 * n / 2) :
    |1 / x^2 - 1 / n^2| ≤ 10 * |x - n| / n^3 := by
  have hx : 0 < x := by linarith
  have hn₂ : 0 < n^2 := by positivity
  have hx₂ : 0 < x^2 := by positivity
  have hn₃ : 0 < n^3 := by positivity
  have hfactor : 1 / x^2 - 1 / n^2 = (n - x) * (n + x) / (x^2 * n^2) := by
    field_simp; ring
  have hsquare : (n / 2)^2 ≤ x^2 := pow_le_pow_left₀ (by positivity) hxlo _
  have hdenom : n^4 / 4 ≤ x^2 * n^2 := by
    calc
      n^4 / 4 = (n / 2)^2 * n^2 := by ring
      _ ≤ x^2 * n^2 := by gcongr
  have hsum : 0 ≤ n + x := by positivity
  rw [hfactor, abs_div, abs_mul, abs_sub_comm n x, abs_of_nonneg hsum,
    abs_of_pos (mul_pos hx₂ hn₂)]
  calc
    |x - n| * (n + x) / (x^2 * n^2) ≤
        |x - n| * (5 * n / 2) / (x^2 * n^2) := by gcongr; linarith
    _ ≤ |x - n| * (5 * n / 2) / (n^4 / 4) := by gcongr
    _ = 10 * |x - n| / n^3 := by field_simp; ring

/-- The uniform shifted-atom estimate used on each of the disjoint events
in the proof of Lemma 4.1. -/
theorem oneBigJump_pointwise_shift {m : ℕ} {p : Fin m → ℤ → ℝ} {c : Fin m → ℝ}
    {C₀ L : ℝ} (h : AtomTailBounds p c C₀ L) (i : Fin m) (w v : ℤ)
    (hv : 8 ≤ |(v : ℝ)|) (hw : |(w : ℝ) - (v : ℝ)| ≤ |(v : ℝ)| / 4) :
    |p i w - c i / (v : ℝ)^2| ≤
      ((16 * max C₀ 0 + 10) * c i / (v : ℝ)^2) *
        ((|(w : ℝ) - (v : ℝ)| + 1) / |(v : ℝ)| + L^2 / (v : ℝ)^2) := by
  let a := c i
  let A := max C₀ 0
  let q := |(v : ℝ)|
  let r := |(w : ℝ)|
  let d := |(w : ℝ) - (v : ℝ)|
  have hA : 0 ≤ A := le_max_right _ _
  have ha : 0 ≤ a := h.coeff_nonneg i
  have hd : 0 ≤ d := abs_nonneg _
  have hq : 0 < q := by dsimp [q]; linarith
  have hrnear : |r - q| ≤ d := abs_abs_sub_abs_le_abs_sub _ _
  have hrshift : -q / 4 ≤ r - q ∧ r - q ≤ q / 4 := by
    have hshift : d ≤ q / 4 := hw
    obtain ⟨hl, hu⟩ := abs_le.mp (hrnear.trans hshift)
    exact ⟨by linarith, hu⟩
  have hrlo : q / 2 ≤ r := by linarith [hrshift.1]
  have hrhi : r ≤ 3 * q / 2 := by linarith [hrshift.2]
  have hqge : 8 ≤ q := hv
  have hrge : 2 ≤ r := by linarith
  have hr : 0 < r := by linarith
  have hwsq : r^2 = (w : ℝ)^2 := sq_abs _
  have hvsq : q^2 = (v : ℝ)^2 := sq_abs _
  have h1r : 1 / r ≤ 2 / q := by
    apply (div_le_div_iff₀ hr hq).mpr
    linarith
  have h1r₂ : 1 / r^2 ≤ 4 / q^2 := by
    calc
      1 / r^2 = (1 / r)^2 := by rw [div_pow, one_pow]
      _ ≤ (2 / q)^2 := by gcongr
      _ = 4 / q^2 := by rw [div_pow]; norm_num
  have he := h.atom_error i w hrge
  rw [← hwsq] at he
  have he' : |p i w - a / r^2| ≤ 16 * A * a / q^2 * (1 / q + L^2 / q^2) := by
    refine he.trans ?_
    calc
      _ ≤ (A * a * (1 / r^2)) * (1 / r + L^2 * (1 / r^2)) := by
        rw [show A * a * (1 / r^2) = A * a / r^2 by ring,
          show L^2 * (1 / r^2) = L^2 / r^2 by ring]
        gcongr
        exact le_max_left _ _
      _ ≤ (A * a * (4 / q^2)) * (2 / q + L^2 * (4 / q^2)) := by gcongr
      _ ≤ (A * a * (4 / q^2)) * (4 / q + L^2 * (4 / q^2)) := by gcongr; norm_num
      _ = _ := by ring
  have hrecip : |a / r^2 - a / q^2| ≤ 10 * a * d / q^3 := by
    rw [show a / r^2 - a / q^2 = a * (1 / r^2 - 1 / q^2) by ring, abs_mul, abs_of_nonneg ha]
    calc
      _ ≤ a * (10 * |r - q| / q^3) :=
        mul_le_mul_of_nonneg_left (inverse_square_shift hq hrlo hrhi) ha
      _ ≤ a * (10 * d / q^3) := by gcongr
      _ = _ := by ring
  rw [← hvsq]
  change |p i w - a / q^2| ≤ (16 * A + 10) * a / q^2 * ((d + 1) / q + L^2 / q^2)
  calc
    _ ≤ |p i w - a / r^2| + |a / r^2 - a / q^2| := abs_sub_le ..
    _ ≤ 16 * A * a / q^2 * (1 / q + L^2 / q^2) + 10 * a * d / q^3 := add_le_add he' hrecip
    _ ≤ _ := by
      have hnon : 0 ≤ 16 * A * a * d / q^3 + 10 * a / q^2 * (1 / q + L^2 / q^2) := by positivity
      calc
        _ ≤ (16 * A * a / q^2 * (1 / q + L^2 / q^2) + 10 * a * d / q^3) +
            (16 * A * a * d / q^3 + 10 * a / q^2 * (1 / q + L^2 / q^2)) := le_add_of_nonneg_right hnon
        _ = _ := by ring


private theorem indepFun_rest_tuple {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {X : Fin m → Ω → ℤ} (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    (i : Fin m) : IndepFun (X i) (fun ω (j : ↑(Finset.univ.erase i)) => X j ω) μ := by
  let ii : ↑({i} : Finset (Fin m)) := ⟨i, Finset.mem_singleton_self i⟩
  have hDisj : Disjoint ({i} : Finset (Fin m)) (Finset.univ.erase i) := by simp
  exact (hIndep.indepFun_finset {i} (Finset.univ.erase i) hDisj hX).comp
    (measurable_pi_apply ii) measurable_id

/-- The two-large-coordinate estimate, expressed with the one-coordinate
tail bound that is substituted in the proof of Lemma 4.1. -/
theorem twoLargeAtomsSet_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℤ}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    {c : Fin m → ℝ} {C₀ L : ℝ} (h : AtomTailBounds (fun i => integerAtom μ (X i)) c C₀ L)
    {v : ℤ} (hv : max (8 * (m : ℝ)) 8 ≤ |(v : ℝ)|) {i j : Fin m} (hij : i ≠ j) :
    μ.real (twoLargeAtomsSet X v i j) ≤
      (max C₀ 0) * c i * (m : ℝ)^2 / (v : ℝ)^2 *
        μ.real {ω | |(v : ℝ)| / (4 * (m : ℝ)) < |(X j ω : ℝ)|} := by
  let t := Finset.univ.erase i
  let Y (ω : Ω) (a : t) := X a ω
  let f (y : t → ℤ) := ∑ k ∈ t.attach, y k
  let r := |(v : ℝ)|
  let jj : t := ⟨j, by simp [t, hij.symm]⟩
  let E : Set (t → ℤ) :=
    {y | r ≤ (m : ℝ) * |((v - f y : ℤ) : ℝ)| ∧ r < 4 * (m : ℝ) * |(y jj : ℝ)|}
  let A := max C₀ 0
  have hv8 : 8 ≤ r := (le_max_right _ _).trans hv
  have hv8m : 8 * (m : ℝ) ≤ r := (le_max_left _ _).trans hv
  have hmN : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hm : (0 : ℝ) < m := by exact_mod_cast hmN
  have hr : 0 < r := by linarith
  have ha : 0 ≤ A := le_max_right _ _
  have hci : 0 ≤ c i := h.coeff_nonneg i
  have hrest (ω : Ω) : X i ω + f (Y ω) = ∑ k, X k ω := by
    dsimp [f, Y]
    rw [Finset.sum_attach t (fun k => X k ω)]
    exact Finset.add_sum_erase Finset.univ (fun k => X k ω) (Finset.mem_univ i)
  have hset : twoLargeAtomsSet X v i j = {ω | X i ω + f (Y ω) = v ∧ Y ω ∈ E} := by
    ext ω
    simp only [twoLargeAtomsSet, mem_ofPred_eq, hrest]
    constructor
    · rintro ⟨hSum, hLeft, hRight⟩
      have hek : v - f (Y ω) = X i ω := (eq_sub_of_add_eq ((hrest ω).trans hSum)).symm
      refine ⟨hSum, ?_⟩
      change r ≤ (m : ℝ) * |((v - f (Y ω) : ℤ) : ℝ)| ∧ r < 4 * (m : ℝ) * |(X j ω : ℝ)|
      rw [hek]
      exact ⟨hLeft, hRight⟩
    · rintro ⟨hSum, hrestE⟩
      have hek : v - f (Y ω) = X i ω := (eq_sub_of_add_eq ((hrest ω).trans hSum)).symm
      change r ≤ (m : ℝ) * |((v - f (Y ω) : ℤ) : ℝ)| ∧
        r < 4 * (m : ℝ) * |(X j ω : ℝ)| at hrestE
      rw [hek] at hrestE
      exact ⟨hSum, hrestE⟩
  have hpoint (y : t → ℤ) (hy : y ∈ E) :
      integerAtom μ (X i) (v - f y) ≤ A * c i * (m : ℝ)^2 / (v : ℝ)^2 := by
    let a := |((v - f y : ℤ) : ℝ)|
    have hs : r / (m : ℝ) ≤ a := by
      apply (div_le_iff₀ hm).2
      exact (show r ≤ (m : ℝ) * a from hy.1).trans_eq (mul_comm _ _)
    have hq : 8 ≤ r / (m : ℝ) := (le_div_iff₀ hm).2 hv8m
    have hka : 2 ≤ a := by linarith
    have haR : ((v - f y : ℤ) : ℝ)^2 = a^2 := (sq_abs _).symm
    have heR : r^2 = (v : ℝ)^2 := sq_abs _
    calc
      _ ≤ C₀ * c i / ((v - f y : ℤ) : ℝ)^2 := h.atom_le i _ hka
      _ ≤ A * c i / a^2 := by
        rw [haR]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hci) (sq_nonneg _)
      _ ≤ A * c i / (r / (m : ℝ))^2 :=
        div_le_div_of_nonneg_left (mul_nonneg ha hci) (by positivity) (pow_le_pow_left₀ (by positivity) hs _)
      _ = _ := by rw [← heR]; field_simp <;> ring
  have hY : Measurable Y := Measurable.of_eval (fun k => hX k)
  have hind : IndepFun (X i) Y μ := indepFun_rest_tuple hX hIndep i
  have hsub : Y ⁻¹' E ⊆ {ω | r / (4 * (m : ℝ)) < |(X j ω : ℝ)|} := by
    intro ω hω
    change r / (4 * (m : ℝ)) < |(X j ω : ℝ)|
    apply (div_lt_iff₀ (by positivity : 0 < 4 * (m : ℝ))).2
    simpa only [mul_comm |(X j ω : ℝ)| (4 * (m : ℝ))] using hω.2
  rw [hset]
  exact (exactSum_given_countable_rest_le (hX i) hY hind f E v (by positivity) hpoint).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity))


/-- The remainder bound in the proof of Lemma 4.1 after the disjoint
single-coordinate contributions have been removed. -/
theorem oneBigJump_remainder_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℤ}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ)
    {c : Fin m → ℝ} {C₀ L : ℝ} (h : AtomTailBounds (fun i => integerAtom μ (X i)) c C₀ L)
    {v : ℤ} (hv : max (8 * (m : ℝ)) 8 ≤ |(v : ℝ)|) :
    ∃ R : ℝ, 0 ≤ R ∧ sumAtom μ X v = (∑ i, μ.real (dominantAtomSet X v i)) + R ∧
      R ≤ 16 * (max C₀ 0)^2 * (m : ℝ)^3 * (∑ i, c i)^2 / |(v : ℝ)|^3 := by
  let A := max C₀ 0
  let r := |(v : ℝ)|
  let F := 16 * A^2 * (m : ℝ)^3 / r^3
  let C := ∑ i, c i
  have hr8 : 8 ≤ r := (le_max_right _ _).trans hv
  have hrm : 8 * (m : ℝ) ≤ r := (le_max_left _ _).trans hv
  have hr : 0 < r := by linarith
  have hA : 0 ≤ A := le_max_right _ _
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hv_sq : (v : ℝ)^2 = r^2 := (sq_abs _).symm
  obtain ⟨R, hR, hsplit, hpair⟩ := oneBigJump_split_probability (μ := μ) (X := X) (v := v) hX hr
  have hbound (i j : Fin m) (hij : i ≠ j) :
      μ.real (twoLargeAtomsSet X v i j) ≤ F * c i * c j := by
    have hmN : 0 < m := Nat.zero_lt_of_lt i.isLt
    have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmN
    have ht : (2 : ℝ) ≤ r / (4 * (m : ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 4 * (m : ℝ))).2
      linarith
    have hci := h.coeff_nonneg i
    have hcj := h.coeff_nonneg j
    have hatom (k : ℤ) (hk : 2 ≤ |(k : ℝ)|) :
        μ.real {ω | X j ω = k} ≤ (A * c j) / (k : ℝ)^2 := by
      refine (h.atom_le j k hk).trans ?_
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hcj
    have htail := measureReal_abs_tail_le (hX j) (mul_nonneg hA hcj) hatom ht
    calc
      _ ≤ A * c i * (m : ℝ)^2 / (v : ℝ)^2 *
          μ.real {ω | r / (4 * (m : ℝ)) < |(X j ω : ℝ)|} :=
        twoLargeAtomsSet_measureReal_le hX hIndep h hv hij
      _ ≤ A * c i * (m : ℝ)^2 / (v : ℝ)^2 * (4 * (A * c j) / (r / (4 * (m : ℝ)))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
      _ = _ := by rw [hv_sq]; dsimp [F]; field_simp <;> ring
  refine ⟨R, hR, hsplit, hpair.trans ?_⟩
  calc
    _ ≤ ∑ i, ∑ j ∈ Finset.univ.erase i, F * c i * c j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj =>
        hbound i j (Finset.ne_of_mem_erase hj).symm))
    _ ≤ ∑ i, ∑ j, F * c i * c j := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      exact fun j _ _ => mul_nonneg (mul_nonneg hF (h.coeff_nonneg i)) (h.coeff_nonneg j)
    _ = F * C^2 := by
      have inner (i : Fin m) : (∑ j, F * c i * c j) = (F * c i) * C :=
        (Finset.mul_sum Finset.univ (fun j => c j) (F * c i)).symm
      simp_rw [inner]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      dsimp [C]
      ring
    _ = _ := by dsimp [F, C, r]; ring


/-- Probability of an oversized sum of absolute values of the omitted
coordinates at cutoff `|v| / 4`. -/
private theorem large_rest_probability_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℤ} (hX : ∀ j, Measurable (X j))
    {c : Fin m → ℝ} {C₀ L : ℝ} (hc : AtomTailBounds (fun j => integerAtom μ (X j)) c C₀ L)
    (i : Fin m) {r : ℝ} (hr : 0 < r) (hrm : 8 * (m : ℝ) ≤ r) :
    μ.real {ω | r / 4 < otherAbsSum (fun j => X j ω) i} ≤
      16 * max C₀ 0 * (m : ℝ) * (∑ j, c j) / r := by
  let A := max C₀ 0
  let H := r / (4 * (m : ℝ))
  have hmN : 0 < m := Nat.zero_lt_of_lt i.isLt
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmN
  have hH : 2 ≤ H := by
    dsimp [H]
    apply (le_div_iff₀ (by positivity : 0 < 4 * (m : ℝ))).2
    linarith
  have hA : 0 ≤ A := le_max_right _ _
  have hsubset : {ω | r / 4 < otherAbsSum (fun j => X j ω) i} ⊆
      ⋃ j ∈ Finset.univ.erase i, {ω | H < |(X j ω : ℝ)|} := by
    intro ω hω
    by_contra hn
    have hall : ∀ j ∈ Finset.univ.erase i, |(X j ω : ℝ)| ≤ H := by
      intro j hj
      exact le_of_not_gt (fun h => hn (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hj, h⟩⟩))
    have hmax : otherAbsSum (fun j => X j ω) i ≤ r / 4 := by
      calc
        _ ≤ ∑ _j ∈ Finset.univ.erase i, H := Finset.sum_le_sum hall
        _ ≤ ∑ _j : Fin m, H :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by linarith)
        _ = r / 4 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [H]; field_simp <;> ring
    exact (not_lt_of_ge hmax) hω
  have hj (j : Fin m) : μ.real {ω | H < |(X j ω : ℝ)|} ≤ (16 * A * (m : ℝ) / r) * c j := by
    have hcoeff := hc.coeff_nonneg j
    have ha : ∀ k : ℤ, 2 ≤ |(k : ℝ)| → μ.real {ω | X j ω = k} ≤ (A * c j) / (k : ℝ)^2 := by
      intro k hk
      exact (hc.atom_le j k hk).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hcoeff) (sq_nonneg _))
    calc
      _ ≤ 4 * (A * c j) / H := measureReal_abs_tail_le (hX j) (mul_nonneg hA hcoeff) ha hH
      _ = _ := by dsimp [H]; field_simp <;> ring
  calc
    _ ≤ μ.real (⋃ j ∈ Finset.univ.erase i, {ω | H < |(X j ω : ℝ)|}) := measureReal_mono hsubset (measure_ne_top μ _)
    _ ≤ ∑ j ∈ Finset.univ.erase i, μ.real {ω | H < |(X j ω : ℝ)|} :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, (16 * A * (m : ℝ) / r) * c j :=
      Finset.sum_le_sum (fun j _ => hj j)
    _ ≤ ∑ j : Fin m, (16 * A * (m : ℝ) / r) * c j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ =>
        mul_nonneg (by positivity) (hc.coeff_nonneg j))
    _ = _ := by rw [← Finset.mul_sum]; ring


/-- Truncated first moment of the sum of the omitted coordinates on the
small absolute-sum event. -/
private theorem small_rest_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℤ} (hX : ∀ j, Measurable (X j))
    {c : Fin m → ℝ} {C₀ L : ℝ} (hc : AtomTailBounds (fun j => integerAtom μ (X j)) c C₀ L)
    (i : Fin m) {H : ℝ} (hH : 1 ≤ H) :
    let S := {ω | otherAbsSum (fun j => X j ω) i ≤ H}
    let sf (ω : Ω) := |((∑ j ∈ Finset.univ.erase i, X j ω : ℤ) : ℝ)|
    IntegrableOn sf S μ ∧
      (∫ ω in S, sf ω ∂μ) ≤ (m : ℝ) + 2 * max C₀ 0 * (∑ j, c j) * (1 + Real.log H) := by
  classical
  dsimp only
  let A := max C₀ 0
  let T := Finset.univ.erase i
  let S := {ω | otherAbsSum (fun j => X j ω) i ≤ H}
  let sf (ω : Ω) := |((∑ j ∈ T, X j ω : ℤ) : ℝ)|
  let af (j : Fin m) (ω : Ω) := |(X j ω : ℝ)|
  have hA : 0 ≤ A := le_max_right _ _
  have hmap : Measurable (fun ω j => X j ω) := Measurable.of_eval hX
  have hS : MeasurableSet S := hmap
    ({x : Fin m → ℤ | otherAbsSum x i ≤ H}.to_countable.measurableSet)
  have hsf : Measurable sf :=
    (measurable_of_countable (fun x : Fin m → ℤ => |((∑ j ∈ T, x j : ℤ) : ℝ)|)).comp hmap
  have hsfle (ω : Ω) : sf ω ≤ otherAbsSum (fun j => X j ω) i :=
    abs_sum_le_sum_abs_intCast T _
  have hint : IntegrableOn sf S μ := by
    apply μ.integrableOn_of_bounded (measure_ne_top μ _) hsf.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    exact (hsfle ω).trans hω
  refine ⟨hint, ?_⟩
  have hper (j : Fin m) (hj : j ∈ T) : IntegrableOn (af j) S μ ∧
      (∫ ω in S, af j ω ∂μ) ≤ 1 + 2 * A * c j * (1 + Real.log H) := by
    have hsub : S ⊆ {ω | |(X j ω : ℝ)| ≤ H} := by
      intro ω hω
      exact (Finset.single_le_sum (fun k _ => abs_nonneg (X k ω : ℝ)) hj).trans hω
    have hjcoeff := hc.coeff_nonneg j
    have hjatom (k : ℤ) (hk : 2 ≤ |(k : ℝ)|) :
        μ.real {ω | X j ω = k} ≤ A * c j / (k : ℝ)^2 :=
      (hc.atom_le j k hk).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hjcoeff) (sq_nonneg _))
    obtain ⟨htrunc, hbnd⟩ := truncated_abs_moment_le (hX j) (mul_nonneg hA hjcoeff) hjatom hH
    refine ⟨htrunc.mono_set hsub, ?_⟩
    apply (setIntegral_mono_set htrunc (Eventually.of_forall (fun _ => abs_nonneg _))
      (Eventually.of_forall hsub)).trans
    simpa only [mul_assoc] using hbnd
  have hsumint : IntegrableOn (fun ω => ∑ j ∈ T, af j ω) S μ :=
    integrable_finsetSum T (fun j hj => (hper j hj).1)
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH
  calc
    (∫ ω in S, sf ω ∂μ) ≤ ∫ ω in S, ∑ j ∈ T, af j ω ∂μ :=
      setIntegral_mono_on hint hsumint hS (fun ω _ => hsfle ω)
    _ = ∑ j ∈ T, ∫ ω in S, af j ω ∂μ := integral_finsetSum T (fun j hj => (hper j hj).1)
    _ ≤ ∑ j ∈ T, (1 + 2 * A * c j * (1 + Real.log H)) := Finset.sum_le_sum (fun j hj => (hper j hj).2)
    _ ≤ ∑ j : Fin m, (1 + 2 * A * c j * (1 + Real.log H)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => by
        have hj := hc.coeff_nonneg j
        positivity)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      simp [A] <;> ring


/-- Probability of one dominant coordinate compared with its leading atom,
using the truncated first moment of the rest. -/
private theorem dominant_atom_error_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {X : Fin m → Ω → ℤ}
    (hX : ∀ j, Measurable (X j)) (hIndep : iIndepFun X μ)
    {c : Fin m → ℝ} {C₀ L : ℝ} (hc : AtomTailBounds (fun j => integerAtom μ (X j)) c C₀ L)
    (i : Fin m) {v : ℤ} (hv : max (8 * (m : ℝ)) 8 ≤ |(v : ℝ)|) :
    let r := |(v : ℝ)|
    let A := max C₀ 0
    let C := ∑ j, c j
    |μ.real (dominantAtomSet X v i) - c i / (v : ℝ)^2| ≤
      ((16 * A + 10) * c i / (v : ℝ)^2) *
        (((m : ℝ) + 2 * A * C * (1 + Real.log (r / 4)) + 1) / r + L^2 / (v : ℝ)^2) +
      c i / (v : ℝ)^2 * (16 * A * (m : ℝ) * C / r) := by
  classical
  dsimp only
  let r := |(v : ℝ)|
  let H := r / 4
  let A := max C₀ 0
  let C := ∑ j, c j
  let t := Finset.univ.erase i
  let Y (ω : Ω) (j : t) := X j ω
  let f (y : t → ℤ) : ℤ := ∑ j ∈ t.attach, y j
  let E : Set (t → ℤ) := {y | ∑ j ∈ t.attach, |(y j : ℝ)| ≤ H}
  let S : Set Ω := {ω | otherAbsSum (fun j => X j ω) i ≤ H}
  let p (ω : Ω) : ℝ := integerAtom μ (X i) (v - f (Y ω))
  let b := c i / (v : ℝ)^2
  let K := (16 * A + 10) * c i / (v : ℝ)^2
  let scale := K / r
  let offset := K / r + K * (L^2 / (v : ℝ)^2)
  have hr8 : 8 ≤ r := (le_max_right _ _).trans hv
  have hrm : 8 * (m : ℝ) ≤ r := (le_max_left _ _).trans hv
  have hr : 0 < r := by linarith
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hA : 0 ≤ A := le_max_right _ _
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hc.coeff_nonneg j)
  have hci := hc.coeff_nonneg i
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hoffset : 0 ≤ offset := by dsimp [offset]; positivity
  have hrest (ω : Ω) : f (Y ω) = ∑ j ∈ t, X j ω :=
    Finset.sum_attach t (fun j => X j ω)
  have hY : Measurable Y := Measurable.of_eval (fun k => hX k)
  have hYS : Y ⁻¹' E = S := by
    ext ω
    change (∑ j ∈ t.attach, |(Y ω j : ℝ)|) ≤ H ↔ otherAbsSum (fun j => X j ω) i ≤ H
    dsimp [Y, otherAbsSum, t]
    rw [Finset.sum_attach _ (fun j => |(X j ω : ℝ)|)]
  have hS : MeasurableSet S := hYS ▸ hY E.to_countable.measurableSet
  have hSumSet : dominantAtomSet X v i = {ω | X i ω + f (Y ω) = v ∧ Y ω ∈ E} := by
    ext ω
    have hsplit : X i ω + f (Y ω) = ∑ j, X j ω := by
      rw [hrest]
      exact Finset.add_sum_erase Finset.univ (fun j => X j ω) (Finset.mem_univ i)
    have hSE : Y ω ∈ E ↔ ω ∈ S := by rw [← hYS]; rfl
    simp only [dominantAtomSet, mem_ofPred_eq, hsplit, hSE, S, H, r]
  have hprob : μ.real (dominantAtomSet X v i) = ∫ ω in S, p ω ∂μ := by
    rw [hSumSet, exactSum_given_countable_rest_integral (hX i) hY (indepFun_rest_tuple hX hIndep i) f E v, hYS]
  have hpm : Measurable p :=
    (measurable_of_countable (fun y : t → ℤ => integerAtom μ (X i) (v - f y))).comp hY
  have hpInt : IntegrableOn p S μ := by
    apply μ.integrableOn_of_bounded (measure_ne_top μ _) hpm.aestronglyMeasurable (M := 1)
    filter_upwards with ω
    have hp0 : 0 ≤ p ω := measureReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hp0]
    exact measureReal_le_one
  obtain ⟨hRestInt, hRestBnd⟩ := small_rest_integral_le hX hc i hH
  have hRestInt' : IntegrableOn (fun ω => |(f (Y ω) : ℝ)|) S μ := by simpa only [hrest] using hRestInt
  have hRestBnd' : (∫ ω in S, |(f (Y ω) : ℝ)| ∂μ) ≤ (m : ℝ) + 2 * A * C * (1 + Real.log H) := by
    simpa only [hrest] using hRestBnd
  have hpoint (ω : Ω) (hω : ω ∈ S) : |p ω - b| ≤ scale * |(f (Y ω) : ℝ)| + offset := by
    have hloc : |((v - f (Y ω) : ℤ) : ℝ) - (v : ℝ)| = |(f (Y ω) : ℝ)| := by
      push_cast
      rw [show (v : ℝ) - (f (Y ω) : ℝ) - (v : ℝ) = -(f (Y ω) : ℝ) by ring, abs_neg]
    have hsmall : |(f (Y ω) : ℝ)| ≤ H := by
      rw [hrest]
      exact (abs_sum_le_sum_abs_intCast t _).trans hω
    have hp := oneBigJump_pointwise_shift hc i (v - f (Y ω)) v hr8 (hloc.trans_le hsmall)
    rw [hloc] at hp
    refine hp.trans_eq ?_
    dsimp [K, scale, offset, r, A]
    ring
  have hdInt : IntegrableOn (fun ω => p ω - b) S μ := hpInt.sub (integrable_const b)
  have hmajorInt : IntegrableOn (fun ω => scale * |(f (Y ω) : ℝ)| + offset) S μ :=
    (hRestInt'.const_mul scale).add (integrable_const offset)
  have hmass : μ.real S ≤ 1 := measureReal_le_one
  have hcomp : 1 - μ.real S ≤ 16 * A * (m : ℝ) * C / r := by
    have hEqS : Sᶜ = {ω | r / 4 < otherAbsSum (fun j => X j ω) i} := by
      ext ω
      change ¬ otherAbsSum (fun j => X j ω) i ≤ r / 4 ↔ r / 4 < otherAbsSum (fun j => X j ω) i
      exact not_le
    rw [← probReal_univ (μ := μ), ← measureReal_compl hS, hEqS]
    exact large_rest_probability_le hX hc i hr hrm
  have hconst : (∫ _ in S, b ∂μ) = μ.real S * b := setIntegral_const b
  have herr1 : |(∫ ω in S, p ω ∂μ) - (∫ _ in S, b ∂μ)| ≤
      K * (((m : ℝ) + 2 * A * C * (1 + Real.log H) + 1) / r + L^2 / (v : ℝ)^2) := by
    rw [← integral_sub hpInt (integrable_const b)]
    calc
      _ ≤ ∫ ω in S, |p ω - b| ∂μ := by simpa only [← Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ.restrict S) (fun ω => p ω - b))
      _ ≤ ∫ ω in S, scale * |(f (Y ω) : ℝ)| + offset ∂μ :=
        setIntegral_mono_on hdInt.abs hmajorInt hS hpoint
      _ = scale * (∫ ω in S, |(f (Y ω) : ℝ)| ∂μ) + μ.real S * offset := by
        rw [integral_add (hRestInt'.const_mul scale) (integrable_const offset), integral_const_mul,
          setIntegral_const, smul_eq_mul]
      _ ≤ scale * ((m : ℝ) + 2 * A * C * (1 + Real.log H)) + offset :=
        add_le_add (mul_le_mul_of_nonneg_left hRestBnd' hscale) (by simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right hmass hoffset))
      _ = _ := by dsimp [scale, offset]; ring
  have herr2 : |(∫ _ in S, b ∂μ) - b| ≤ b * (16 * A * (m : ℝ) * C / r) := by
    rw [hconst, show μ.real S * b - b = -(b * (1 - μ.real S)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hb (sub_nonneg.mpr hmass))]
    exact mul_le_mul_of_nonneg_left hcomp hb
  rw [hprob]
  exact (abs_sub_le _ (∫ _ in S, b ∂μ) _).trans (add_le_add herr1 herr2)


private theorem atom_estimate_from_dominant_and_remainder
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m : ℕ} (X : Fin m → Ω → ℤ)
    (v : ℤ) {c : Fin m → ℝ}
    {E Kd Kp R : ℝ} (hR : 0 ≤ R)
    (hsplit : sumAtom μ X v = (∑ i, μ.real (dominantAtomSet X v i)) + R)
    (hdom : ∀ i, |μ.real (dominantAtomSet X v i) - c i / (v : ℝ)^2| ≤
      Kd * c i / (v : ℝ)^2 * E)
    (hrem : R ≤ Kp * (m : ℝ)^3 * (∑ i, c i)^2 / |(v : ℝ)|^3) :
    |sumAtom μ X v - (∑ i, c i) / (v : ℝ)^2| ≤
      Kd * (∑ i, c i) / (v : ℝ)^2 * E + Kp * (m : ℝ)^3 * (∑ i, c i)^2 / |(v : ℝ)|^3 := by
  let C := ∑ i, c i
  calc
    _ = |(∑ i, (μ.real (dominantAtomSet X v i) - c i / (v : ℝ)^2)) + R| := by
      rw [hsplit, Finset.sum_sub_distrib, Finset.sum_div]
      congr 1
      ring
    _ ≤ |∑ i, (μ.real (dominantAtomSet X v i) - c i / (v : ℝ)^2)| + R := by
      simpa only [sub_neg_eq_add, sub_zero, zero_sub, zero_add, abs_neg, abs_of_nonneg hR] using
        abs_sub_le (∑ i, (μ.real (dominantAtomSet X v i) - c i / (v : ℝ)^2)) (0 : ℝ) (-R)
    _ ≤ (∑ i, |μ.real (dominantAtomSet X v i) - c i / (v : ℝ)^2|) + R :=
      add_le_add (Finset.abs_sum_le_sum_abs (fun i => μ.real (dominantAtomSet X v i) - c i / (v : ℝ)^2) Finset.univ)
        (le_refl R)
    _ ≤ (∑ i, Kd * c i / (v : ℝ)^2 * E) + Kp * (m : ℝ)^3 * C^2 / |(v : ℝ)|^3 :=
      add_le_add (Finset.sum_le_sum (fun i _ => hdom i)) hrem
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum]


/-- Lemma 4.1, equation (4.1), with the estimate at an exact atom and a
constant uniform in the probability space and in `m`, `L`, `c` and `v`. -/
theorem oneBigJump (C₀ : ℝ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ} (X : Fin m → Ω → ℤ),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
    ∀ (c : Fin m → ℝ) (L : ℝ), AtomTailBounds (fun i => integerAtom μ (X i)) c C₀ L →
    ∀ v : ℤ, max (8 * (m : ℝ)) 8 ≤ |(v : ℝ)| →
      let Cstar := ∑ i, c i
      |sumAtom μ X v - Cstar / (v : ℝ)^2| ≤
        (K * Cstar / (v : ℝ)^2) *
          ((1 + (m : ℝ) + Cstar * Real.log |(v : ℝ)| + (m : ℝ)^3 * Cstar) /
            |(v : ℝ)| + L^2 / (v : ℝ)^2) := by
  let A := max C₀ 0
  let B := 1 + 1 / Real.log 8
  let D := (16 * A + 10) * (1 + 2 * A * B) + 16 * A
  let P := 16 * A^2
  have hA : 0 ≤ A := le_max_right _ _
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨D + P + 1, by positivity, ?_⟩
  intro Ω _ μ _ m X hX hind c L hc v hv
  dsimp only
  let r := |(v : ℝ)|
  let C := ∑ i, c i
  let N := 1 + (m : ℝ) + C * Real.log r + (m : ℝ)^3 * C
  let J := N / r + L^2 / (v : ℝ)^2
  have hr8 : 8 ≤ r := (le_max_right _ _).trans hv
  have hr : 0 < r := by linarith
  have hrL : 0 < Real.log r := hlog8.trans_le (Real.log_le_log (by norm_num) hr8)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun i _ => hc.coeff_nonneg i)
  have hM_non : 0 ≤ (m : ℝ)^3 * C := by positivity
  have hL_non : 0 ≤ C * Real.log r := by positivity
  have hm_non : 0 ≤ (m : ℝ) := by positivity
  have hJ : 0 ≤ J := by dsimp [J, N]; positivity
  have hlog : 1 + Real.log (r / 4) ≤ B * Real.log r := by
    have hlog8_le : Real.log 8 ≤ Real.log r := Real.log_le_log (by norm_num) hr8
    have hterm : 1 ≤ Real.log r / Real.log 8 := (le_div_iff₀ hlog8).2 (by simpa using hlog8_le)
    have hlog' : Real.log (r / 4) ≤ Real.log r := Real.log_le_log (by positivity) (by linarith)
    calc
      _ ≤ Real.log r + Real.log r / Real.log 8 := by linarith only [hterm, hlog']
      _ = _ := by dsimp [B]; ring
  have hlead : 1 + (m : ℝ) + 2 * A * C * (1 + Real.log (r / 4)) ≤ (1 + 2 * A * B) * N := by
    have h₁ : 1 + (m : ℝ) ≤ N := by dsimp [N]; linarith only [hM_non, hL_non]
    have h₂ : C * Real.log r ≤ N := by dsimp [N]; linarith only [hM_non, hm_non]
    calc
      _ ≤ 1 + (m : ℝ) + (2 * A * B) * (C * Real.log r) := by
        have hv' := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 2 * A * C by positivity)
        nlinarith only [hv']
      _ ≤ N + (2 * A * B) * N := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))
      _ = _ := by ring
  have hlead' : ((m : ℝ) + 2 * A * C * (1 + Real.log (r / 4)) + 1) / r + L^2 / (v : ℝ)^2 ≤
      (1 + 2 * A * B) * J := by
    have hnum : ((m : ℝ) + 2 * A * C * (1 + Real.log (r / 4)) + 1) / r ≤
        ((1 + 2 * A * B) * N) / r := div_le_div_of_nonneg_right (by linarith) hr.le
    have hL : L^2 / (v : ℝ)^2 ≤ (1 + 2 * A * B) * (L^2 / (v : ℝ)^2) := by
      have hOne : (1 : ℝ) ≤ 1 + 2 * A * B := le_add_of_nonneg_right (by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne
        (show 0 ≤ L^2 / (v : ℝ)^2 by positivity)
    calc
      _ ≤ ((1 + 2 * A * B) * N) / r + (1 + 2 * A * B) * (L^2 / (v : ℝ)^2) := add_le_add hnum hL
      _ = _ := by dsimp [J]; ring
  have hpairMain : (m : ℝ)^3 * C / r ≤ J := by
    have hN : (m : ℝ)^3 * C ≤ N := by dsimp [N]; linarith only [hm_non, hL_non]
    exact (div_le_div_of_nonneg_right hN hr.le).trans (le_add_of_nonneg_right (by positivity))
  have hdom (i : Fin m) : |μ.real (dominantAtomSet X v i) - c i / (v : ℝ)^2| ≤
      D * c i / (v : ℝ)^2 * J := by
    have hci := hc.coeff_nonneg i
    have hmN : 1 ≤ m := Nat.zero_lt_of_lt i.isLt
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast hmN
    have hm3 : (m : ℝ) ≤ (m : ℝ)^3 := by simpa only [pow_one] using
      (pow_le_pow_right₀ hm (by decide : 1 ≤ 3))
    have hmC : (m : ℝ) * C / r ≤ J :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm3 hC) hr.le).trans hpairMain
    calc
      _ ≤ _ := dominant_atom_error_bound hX hind hc i hv
      _ ≤ ((16 * A + 10) * c i / (v : ℝ)^2) * ((1 + 2 * A * B) * J) +
          (c i / (v : ℝ)^2) * (16 * A * J) := by
        apply add_le_add (mul_le_mul_of_nonneg_left hlead' (by positivity))
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [show 16 * A * (m : ℝ) * C / r = (16 * A) * ((m : ℝ) * C / r) by ring]
        exact mul_le_mul_of_nonneg_left hmC (by positivity)
      _ = _ := by dsimp [D]; ring
  obtain ⟨R, hR, hsplit, hrem⟩ := oneBigJump_remainder_le hX hind hc hv
  have hcomb := atom_estimate_from_dominant_and_remainder X v (E := J) hR hsplit hdom hrem
  refine hcomb.trans ?_
  have hsq : r^2 = (v : ℝ)^2 := sq_abs _
  have hbnd : P * (m : ℝ)^3 * C^2 / r^3 ≤ (P * C / (v : ℝ)^2) * J := by
    rw [← hsq]
    calc
      _ = (P * C / r^2) * ((m : ℝ)^3 * C / r) := by field_simp <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpairMain (by positivity)
  calc
    _ ≤ D * C / (v : ℝ)^2 * J + (P * C / (v : ℝ)^2) * J := add_le_add (le_refl _) hbnd
    _ = (D + P) * C / (v : ℝ)^2 * J := by ring
    _ ≤ (D + P + 1) * C / (v : ℝ)^2 * J := by
      have hK : D + P ≤ D + P + 1 := by linarith
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK hC) (sq_nonneg _)) hJ


private theorem one_le_log_pow {q : ℝ} (hq : 1 ≤ q) (k : ℕ) : 1 ≤ q^k := by
  simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hq k

/-- Corollary 4.3, with uniform big-O in both signs of the target atom and
an absolute error bound that applies when the total coefficient is zero. -/
theorem oneBigJumpAtLogScale (C₀ D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 3 ≤ N ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ} (X : Fin m → Ω → ℤ),
      (∀ i, Measurable (X i)) → iIndepFun X μ →
    ∀ (c : Fin m → ℝ) (L : ℝ), AtomTailBounds (fun i => integerAtom μ (X i)) c C₀ L →
    ∀ (n : ℕ), N ≤ n → ∀ v : ℤ,
      (m : ℝ) ≤ D * Real.log (n : ℝ)^3 → L ≤ D * Real.log (n : ℝ) →
      abs (|(v : ℝ)| - (n : ℝ)) ≤ D * Real.log (n : ℝ)^2 + 1 →
      let Cstar := ∑ i, c i
      Cstar ≤ (max C₀ 0) * (max D 0)^2 * Real.log (n : ℝ)^4 ∧
      |sumAtom μ X v - Cstar / (n : ℝ)^2| ≤ K * Cstar * Real.log (n : ℝ)^13 / (n : ℝ)^3 := by
  obtain ⟨K₀, hK₀, hJump⟩ := oneBigJump.{u} C₀
  let A := max C₀ 0
  let B := max D 0
  let J := A * B^2
  let U := 1 + B + 2 * J + B^3 * J
  let V := 2 * U + 4 * B^2
  have hA : 0 ≤ A := le_max_right _ _
  have hB : 0 ≤ B := le_max_right _ _
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hB₁ : 0 < B + 1 := by positivity
  have hlim := Asymptotics.IsLittleO.def (Real.isLittleO_pow_log_id_atTop (n := 3))
    (show 0 < (1 : ℝ) / (100 * (B + 1)) by positivity)
  have hloginf := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have hall := hlim.natCast_atTop.and hloginf.natCast_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hall
  refine ⟨4 * K₀ * V + 10 * (B + 1), by positivity, max N₀ 32, by omega, ?_⟩
  intro Ω _ μ _ m X hX hIndep c L hc n hn v hm hL hv
  dsimp only
  let q := Real.log (n : ℝ)
  let r := |(v : ℝ)|
  let C := ∑ i, c i
  have hN : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn32n : 32 ≤ n := (le_max_right _ _).trans hn
  have hn32 : (32 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn32n
  have hnpos : (0 : ℝ) < n := by linarith
  have hq : 1 ≤ q := (hN₀ n hN).2
  have hq0 : 0 ≤ q := by linarith
  have hqpow : ∀ {j k : ℕ}, j ≤ k → q^j ≤ q^k := fun hjk => pow_le_pow_right₀ hq hjk
  have hq3 : 0 ≤ q^3 := by positivity
  have hq2 : 0 ≤ q^2 := by positivity
  have hbig0 := (hN₀ n hN).1
  change ‖q^3‖ ≤ (1 / (100 * (B + 1))) * ‖(n : ℝ)‖ at hbig0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq3, abs_of_pos hnpos] at hbig0
  have hbig : (B + 1) * q^3 ≤ (n : ℝ) / 100 := by
    have hf : 0 < 100 * (B + 1) := by positivity
    rw [one_div_mul_eq_div, le_div_iff₀ hf] at hbig0
    nlinarith only [hbig0]
  have hD : D ≤ B := le_max_left _ _
  have hC₀ : C₀ ≤ A := le_max_left _ _
  have hmB : (m : ℝ) ≤ B * q^3 := hm.trans (mul_le_mul_of_nonneg_right hD hq3)
  have hLB : L ≤ B * q := hL.trans (mul_le_mul_of_nonneg_right hD hq0)
  have hL0 : 0 ≤ L := by linarith [hc.one_le_scale]
  have hrnear : |r - (n : ℝ)| ≤ (B + 1) * q^2 := by
    refine hv.trans ?_
    have h₁ := mul_le_mul_of_nonneg_right hD hq2
    have h₂ := one_le_log_pow hq 2
    nlinarith only [h₁, h₂]
  have hrn : |r - (n : ℝ)| ≤ (n : ℝ) / 100 := hrnear.trans <|
    (mul_le_mul_of_nonneg_left (hqpow (by decide : 2 ≤ 3)) hB₁.le).trans hbig
  have hrlo : (n : ℝ) / 2 ≤ r := by linarith [(abs_le.mp hrn).1]
  have hrhi : r ≤ 3 * (n : ℝ) / 2 := by linarith [(abs_le.mp hrn).2]
  have hr : 0 < r := by linarith
  have hmnear : (m : ℝ) ≤ (n : ℝ) / 100 := hmB.trans <|
    (mul_le_mul_of_nonneg_right (by linarith : B ≤ B + 1) hq3).trans hbig
  have hsize : max (8 * (m : ℝ)) 8 ≤ r := max_le (by linarith) (by linarith)
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => hc.coeff_nonneg i)
  have hC : C ≤ J * q^4 := by
    calc
      C ≤ ∑ _i : Fin m, A * L := Finset.sum_le_sum (fun i _ =>
        (hc.coeff_le i).trans (mul_le_mul_of_nonneg_right hC₀ hL0))
      _ = (m : ℝ) * (A * L) := by simp
      _ ≤ (B * q^3) * (A * (B * q)) := by gcongr
      _ = J * q^4 := by dsimp [J]; ring
  have hrlog : Real.log r ≤ 2 * q := by
    calc
      Real.log r ≤ Real.log (2 * (n : ℝ)) :=
        Real.log_le_log hr (by linarith)
      _ = Real.log (2 : ℝ) + q := by
        exact Real.log_mul (by norm_num) hnpos.ne'
      _ ≤ 2 * q := by
        have : Real.log (2 : ℝ) ≤ q := Real.log_le_log (by norm_num) (by linarith)
        linarith
  have hmterm : (m : ℝ) ≤ B * q^13 := hmB.trans <|
    mul_le_mul_of_nonneg_left (hqpow (by decide : 3 ≤ 13)) hB
  have hclog : C * Real.log r ≤ (2 * J) * q^13 := by
    calc
      C * Real.log r ≤ C * (2 * q) := mul_le_mul_of_nonneg_left hrlog hC0
      _ ≤ (J * q^4) * (2 * q) := by gcongr
      _ = (2 * J) * q^5 := by ring
      _ ≤ (2 * J) * q^13 :=
        mul_le_mul_of_nonneg_left (hqpow (by decide : 5 ≤ 13)) (by positivity)
  have hmc : (m : ℝ)^3 * C ≤ (B^3 * J) * q^13 := by
    calc
      (m : ℝ)^3 * C ≤ (B * q^3)^3 * (J * q^4) := by gcongr
      _ = (B^3 * J) * q^13 := by ring
  have hu : 1 + (m : ℝ) + C * Real.log r + (m : ℝ)^3 * C ≤ U * q^13 := by
    have hmin := one_le_log_pow hq 13
    dsimp [U]
    linarith only [hmterm, hclog, hmc, hmin]
  have h1r : 1 / r ≤ 2 / (n : ℝ) := by
    apply (div_le_div_iff₀ hr hnpos).mpr
    linarith
  have h1r2 : 1 / r^2 ≤ 4 / (n : ℝ)^2 := by
    calc
      1 / r^2 = (1 / r)^2 := by rw [div_pow, one_pow]
      _ ≤ (2 / (n : ℝ))^2 := by gcongr
      _ = 4 / (n : ℝ)^2 := by rw [div_pow]; norm_num
  have hLterm : L^2 / r^2 ≤ 4 * B^2 * q^13 / (n : ℝ) := by
    calc
      L^2 / r^2 = L^2 * (1 / r^2) := by ring
      _ ≤ (B * q)^2 * (4 / (n : ℝ)^2) := by gcongr
      _ = 4 * B^2 * (q^2 / (n : ℝ)^2) := by ring
      _ ≤ 4 * B^2 * (q^13 / (n : ℝ)^2) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hqpow (by decide : 2 ≤ 13)) (by positivity)) (by positivity)
      _ ≤ 4 * B^2 * (q^13 / (n : ℝ)) := by
        have hden : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hn32, sq_nonneg ((n : ℝ) - 1)]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hnpos hden)
          (by positivity)
      _ = _ := by ring
  have hmain : (1 + (m : ℝ) + C * Real.log r + (m : ℝ)^3 * C) / r + L^2 / r^2 ≤
      V * q^13 / (n : ℝ) := by
    calc
      _ ≤ (U * q^13) * (2 / (n : ℝ)) + 4 * B^2 * q^13 / (n : ℝ) := by
        apply add_le_add _ hLterm
        rw [div_eq_mul_inv, ← one_div]
        exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans (by gcongr)
      _ = _ := by dsimp [V]; ring
  have hvsq : r^2 = (v : ℝ)^2 := sq_abs _
  have hj := hJump μ X hX hIndep c L hc v hsize
  change |sumAtom μ X v - C / (v : ℝ)^2| ≤
    (K₀ * C / (v : ℝ)^2) *
      ((1 + (m : ℝ) + C * Real.log r + (m : ℝ)^3 * C) / r + L^2 / (v : ℝ)^2) at hj
  rw [← hvsq] at hj
  have hnormalized : |sumAtom μ X v - C / r^2| ≤ 4 * K₀ * V * C * q^13 / (n : ℝ)^3 := by
    refine hj.trans ?_
    calc
      _ ≤ (K₀ * C / r^2) * (V * q^13 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = (K₀ * C) * (1 / r^2) * (V * q^13 / (n : ℝ)) := by ring
      _ ≤ (K₀ * C) * (4 / (n : ℝ)^2) * (V * q^13 / (n : ℝ)) := by gcongr
      _ = _ := by field_simp <;> ring
  have hshift : |C / r^2 - C / (n : ℝ)^2| ≤ 10 * (B + 1) * C * q^13 / (n : ℝ)^3 := by
    rw [show C / r^2 - C / (n : ℝ)^2 = C * (1 / r^2 - 1 / (n : ℝ)^2) by ring,
      abs_mul, abs_of_nonneg hC0]
    calc
      _ ≤ C * (10 * |r - (n : ℝ)| / (n : ℝ)^3) :=
        mul_le_mul_of_nonneg_left (inverse_square_shift hnpos hrlo hrhi) hC0
      _ ≤ C * (10 * ((B + 1) * q^13) / (n : ℝ)^3) := by
        gcongr
        exact hrnear.trans (mul_le_mul_of_nonneg_left (hqpow (by decide : 2 ≤ 13)) hB₁.le)
      _ = _ := by ring
  refine ⟨hC, ?_⟩
  calc
    _ ≤ |sumAtom μ X v - C / r^2| + |C / r^2 - C / (n : ℝ)^2| := abs_sub_le ..
    _ ≤ _ := (add_le_add hnormalized hshift).trans_eq (by ring)

end BrownianWinding
