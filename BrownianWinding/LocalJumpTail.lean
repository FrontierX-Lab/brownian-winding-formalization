import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace BrownianWinding

private theorem inverseSquare_nat_tail {b : ℕ} (hb : 0 < b) :
    (∑' j : ℕ, (1 : ℝ) / ((j : ℝ) + b + 1)^2) ≤ 1 / (b : ℝ) := by
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  intro N
  let f (j : ℕ) : ℝ := 1 / ((j : ℝ) + b)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  calc
    _ ≤ ∑ j ∈ Finset.range N, (f j - f (j + 1)) := by
      apply Finset.sum_le_sum
      intro j _
      have h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg j) hbR
      have h' : 0 < (j : ℝ) + b + 1 := by positivity
      dsimp [f]
      push_cast
      rw [show (j : ℝ) + 1 + b = (j : ℝ) + b + 1 by ring]
      calc
        1 / ((j : ℝ) + b + 1)^2 = 1 / (((j : ℝ) + b + 1) * ((j : ℝ) + b + 1)) := by rw [pow_two]
        _ ≤ 1 / (((j : ℝ) + b) * ((j : ℝ) + b + 1)) :=
          one_div_le_one_div_of_le (mul_pos h h') (mul_le_mul_of_nonneg_right (by linarith) h'.le)
        _ = _ := by field_simp <;> ring
    _ = f 0 - f N := by rw [Finset.sum_range_sub']
    _ ≤ 1 / (b : ℝ) := by dsimp [f]; rw [Nat.cast_zero, zero_add]; exact sub_le_self _ (by positivity)

private theorem measureReal_natAbs_atom_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℤ} {a : ℝ}
    (hAtom : ∀ k : ℤ, 2 ≤ |(k : ℝ)| → μ.real {ω | X ω = k} ≤ a / (k : ℝ)^2)
    {k : ℕ} (hk : 2 ≤ k) :
    μ.real {ω | (X ω).natAbs = k} ≤ 2 * a / (k : ℝ)^2 := by
  have hdecomp : {ω | (X ω).natAbs = k} = {ω | X ω = (k : ℤ)} ∪ {ω | X ω = -(k : ℤ)} := by
    ext ω
    simpa only [mem_ofPred_eq, mem_union, Int.natAbs_natCast] using
      (Int.natAbs_eq_natAbs_iff (a := X ω) (b := (k : ℤ)))
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnon : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hpos := hAtom (k : ℤ) (by simp [abs_of_nonneg hnon, hkR])
  have hneg := hAtom (-(k : ℤ)) (by simp [abs_of_nonneg hnon, hkR])
  rw [hdecomp]
  refine (measureReal_union_le _ _).trans ?_
  simp only [Int.cast_natCast, Int.cast_neg, neg_sq] at hpos hneg
  exact (add_le_add hpos hneg).trans_eq (by ring)

/-- The `a/t` tail bound obtained by summing the atomwise inverse-square bound. -/
theorem measureReal_abs_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℤ} (hX : Measurable X) {a : ℝ}
    (ha : 0 ≤ a) (hAtom : ∀ k : ℤ, 2 ≤ |(k : ℝ)| → μ.real {ω | X ω = k} ≤ a / (k : ℝ)^2)
    {t : ℝ} (ht : 2 ≤ t) :
    μ.real {ω | t < |(X ω : ℝ)|} ≤ 4 * a / t := by
  let b : ℕ := ⌊t⌋₊
  have ht0 : 0 ≤ t := by linarith
  have hb : 2 ≤ b := (Nat.le_floor_iff ht0).2 (by simpa using ht)
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have htf : t < (b : ℝ) + 1 := Nat.lt_floor_add_one t
  let E (j : ℕ) : Set Ω := {ω | (X ω).natAbs = j + b + 1}
  have hdecomp : {ω | t < |(X ω : ℝ)|} = ⋃ j, E j := by
    ext ω
    constructor
    · intro hω
      change t < |(X ω : ℝ)| at hω
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hω
      have hh := (Nat.floor_lt ht0).2 hω
      exact mem_iUnion.2 ⟨(X ω).natAbs - (b + 1), by dsimp [E]; omega⟩
    · intro hω
      obtain ⟨j, hj⟩ := mem_iUnion.1 hω
      change (X ω).natAbs = j + b + 1 at hj
      change t < |(X ω : ℝ)|
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, hj]
      push_cast
      have hnon : 0 ≤ (j : ℝ) := by positivity
      linarith
  have hpair : Pairwise (fun j k => Disjoint (E j) (E k)) := by
    intro j k hjk
    apply Set.disjoint_left.2
    intro ω hj hk
    dsimp [E] at hj hk
    exact hjk (by omega)
  have hmeas (j : ℕ) : MeasurableSet (E j) := by
    exact hX (Set.to_countable {k : ℤ | k.natAbs = j + b + 1}).measurableSet
  rw [hdecomp, Measure.real, measure_iUnion hpair hmeas,
    ENNReal.tsum_toReal_eq (fun j => measure_ne_top μ (E j))]
  have hterm (j : ℕ) : μ.real (E j) ≤ 2 * a * (1 / ((j : ℝ) + b + 1)^2) := by
    have h := measureReal_natAbs_atom_le (μ := μ) (X := X) hAtom (k := j + b + 1) (by omega)
    push_cast at h
    simpa only [E, div_eq_mul_inv, one_mul] using h
  calc
    _ ≤ 2 * a / b := by
      apply Real.tsum_le_of_sum_range_le (fun _ => by exact ENNReal.toReal_nonneg)
      intro N
      calc
        _ ≤ ∑ j ∈ Finset.range N, 2 * a * (1 / ((j : ℝ) + b + 1)^2) :=
          Finset.sum_le_sum (fun j _ => hterm j)
        _ = 2 * a * ∑ j ∈ Finset.range N, 1 / ((j : ℝ) + b + 1)^2 := by
          rw [Finset.mul_sum]
        _ ≤ 2 * a * (∑' j : ℕ, 1 / ((j : ℝ) + b + 1)^2) := by
          gcongr
          have H := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
          have H' := (summable_nat_add_iff (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)^2) (b + 1)).2 H
          have H'' : Summable (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + b + 1)^2) := by
            simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using H'
          exact H''.sum_le_tsum _ (fun _ _ => by positivity)
        _ ≤ 2 * a * (1 / (b : ℝ)) := mul_le_mul_of_nonneg_left
          (inverseSquare_nat_tail (by omega)) (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by linarith : 0 < (b : ℝ)) (by linarith : 0 < t)).2
      have hle : t ≤ 2 * (b : ℝ) := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hle ha]

/-- The logarithmic truncated first moment in the proof of Lemma 4.1.
The contribution of the atoms at `±1` is at most one. -/
theorem truncated_abs_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℤ} (hX : Measurable X) {a : ℝ}
    (ha : 0 ≤ a) (hAtom : ∀ k : ℤ, 2 ≤ |(k : ℝ)| → μ.real {ω | X ω = k} ≤ a / (k : ℝ)^2)
    {t : ℝ} (ht : 1 ≤ t) :
    IntegrableOn (fun ω => |(X ω : ℝ)|) {ω | |(X ω : ℝ)| ≤ t} μ ∧
    (∫ ω in {ω | |(X ω : ℝ)| ≤ t}, |(X ω : ℝ)| ∂μ) ≤ 1 + 2 * a * (1 + Real.log t) := by
  classical
  let N := ⌊t⌋₊
  let S : Set Ω := {ω | |(X ω : ℝ)| ≤ t}
  let E (j : ℕ) : Set Ω := {ω | (X ω).natAbs = j}
  have hE (j : ℕ) : MeasurableSet (E j) :=
    hX (Set.to_countable {k : ℤ | k.natAbs = j}).measurableSet
  have hS : MeasurableSet S := hX (Set.to_countable {k : ℤ | |(k : ℝ)| ≤ t}).measurableSet
  have hmAbs : Measurable (fun ω => |(X ω : ℝ)|) :=
    (measurable_of_countable (fun k : ℤ => |(k : ℝ)|)).comp hX
  have hS_int : IntegrableOn (fun ω => |(X ω : ℝ)|) S μ := by
    apply μ.integrableOn_of_bounded (measure_ne_top μ S) hmAbs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hS] with ω hω
    change |(X ω : ℝ)| ≤ t at hω
    simpa only [Real.norm_eq_abs, abs_abs] using hω
  refine ⟨hS_int, ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hcast (ω : Ω) : ((X ω).natAbs : ℝ) = |(X ω : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hres (ω : Ω) : ω ∈ S ↔ (X ω).natAbs ≤ N := by
    change |(X ω : ℝ)| ≤ t ↔ (X ω).natAbs ≤ N
    rw [← hcast]
    exact (Nat.le_floor_iff ht0).symm
  have hfn (ω : Ω) : S.indicator (fun ω => |(X ω : ℝ)|) ω =
      ∑ i ∈ Finset.range (N + 1), (E i).indicator (fun _ => (i : ℝ)) ω := by
    by_cases hω : ω ∈ S
    · have hN := (hres ω).1 hω
      rw [indicator_of_mem hω, Finset.sum_eq_single (X ω).natAbs]
      · rw [indicator_of_mem (show ω ∈ E (X ω).natAbs from rfl), hcast]
      · intro i _ hi
        exact indicator_of_notMem (fun h => hi h.symm) _
      · intro hf
        exact (hf (Finset.mem_range_succ_iff.2 hN)).elim
    · rw [indicator_of_notMem hω]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      apply indicator_of_notMem
      intro hx
      exact hω ((hres ω).2 (by rwa [show (X ω).natAbs = i from hx, ← Finset.mem_range_succ_iff]))
  have hint (i : ℕ) : Integrable ((E i).indicator (fun _ => (i : ℝ))) μ :=
    (integrable_const _).indicator (hE i)
  have hdecomp : (∫ ω in S, |(X ω : ℝ)| ∂μ) =
      ∑ i ∈ Finset.range (N + 1), μ.real (E i) * (i : ℝ) := by
    rw [← integral_indicator hS]
    simp_rw [hfn]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    exact Finset.sum_congr rfl (fun k _ => by rw [integral_indicator (hE k), setIntegral_const, smul_eq_mul])
  have hterm (i : ℕ) : μ.real (E i) * (i : ℝ) ≤ (if i = 1 then 1 else 0) + 2 * a * (1 / (i : ℝ)) := by
    rcases i with _ | i
    · simp
    rcases i with _ | i
    · simp only [Nat.zero_add, Nat.cast_one, mul_one, if_pos rfl, div_one, if_true]
      exact (measureReal_le_one (μ := μ)).trans (by linarith only [ha])
    · have hp := measureReal_natAbs_atom_le (μ := μ) (X := X) hAtom (k := i + 1 + 1) (by omega)
      have hx : (0 : ℝ) < ↑(i + 1 + 1) := by positivity
      have hc : i + 1 + 1 ≠ 1 := by omega
      simp only [if_neg hc, zero_add]
      calc
        _ ≤ (2 * a / (↑(i + 1 + 1) : ℝ)^2) * ↑(i + 1 + 1) :=
          mul_le_mul_of_nonneg_right hp hx.le
        _ = _ := by field_simp <;> ring
  have hharm : (∑ i ∈ Finset.range (N + 1), (1 : ℝ) / (i : ℝ)) = (harmonic N : ℝ) := by
    rw [Finset.sum_range_succ', harmonic]
    push_cast
    simp only [Nat.cast_zero, div_zero, add_zero, one_div] <;>
      exact Finset.sum_congr rfl (fun i _ => by norm_cast)
  have hsingle : (∑ i ∈ Finset.range (N + 1), (if i = 1 then (1 : ℝ) else 0)) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split <;> norm_num
  rw [hdecomp]
  calc
    _ ≤ ∑ i ∈ Finset.range (N + 1), ((if i = 1 then (1 : ℝ) else 0) + 2 * a * (1 / (i : ℝ))) :=
      Finset.sum_le_sum (fun i _ => hterm i)
    _ ≤ 1 + 2 * a * (harmonic N : ℝ) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hharm]; gcongr
    _ ≤ _ := add_le_add (le_refl (1 : ℝ))
      (mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log t ht) (show 0 ≤ 2 * a by positivity))

end BrownianWinding
