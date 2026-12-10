import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.Finset.Max

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The first time in a finite set where the corresponding event occurs. -/
noncomputable def firstEntranceOn {Ω ι : Type*} [LinearOrder ι]
    (I : Finset ι) (hit : ι → Set Ω) (i : ι) : Set Ω :=
  hit i \ ⋃ j ∈ I.filter (fun j => j < i), hit j

theorem measurableSet_firstEntranceOn {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    (I : Finset ι) {hit : ι → Set Ω} (hHit : ∀ i, MeasurableSet (hit i)) (i : ι) :
    MeasurableSet (firstEntranceOn I hit i) := by
  unfold firstEntranceOn
  exact (hHit i).diff (MeasurableSet.biUnion (I.filter (fun j => j < i)).countable_toSet
    (fun j _ => hHit j))

theorem pairwiseDisjoint_firstEntranceOn {Ω ι : Type*} [LinearOrder ι]
    (I : Finset ι) (hit : ι → Set Ω) :
    PairwiseDisjoint (↑I : Set ι) (firstEntranceOn I hit) := by
  intro i hi j hj hij
  change Disjoint (firstEntranceOn I hit i) (firstEntranceOn I hit j)
  rw [Set.disjoint_left]
  intro w wi wj
  rcases lt_or_gt_of_ne hij with h | h
  · exact wj.2 (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨hi,h⟩, wi.1⟩⟩)
  · exact wi.2 (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨Finset.mem_filter.2 ⟨hj,h⟩, wj.1⟩⟩)

theorem biUnion_firstEntranceOn {Ω ι : Type*} [LinearOrder ι]
    (I : Finset ι) (hit : ι → Set Ω) :
    (⋃ i ∈ I, firstEntranceOn I hit i) = ⋃ i ∈ I, hit i := by
  classical
  ext w
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i, hi, hw⟩
    exact ⟨i, hi, hw.1⟩
  · rintro ⟨i, hi, hw⟩
    let J := I.filter (fun j => w ∈ hit j)
    have hJ : J.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hw⟩⟩
    let j := J.min' hJ
    have hj := Finset.mem_filter.1 (J.min'_mem hJ)
    refine ⟨j, hj.1, hj.2, ?_⟩
    change w ∉ ⋃ k ∈ I.filter (fun k => k < j), hit k
    simp only [Set.mem_iUnion, exists_prop]
    rintro ⟨k, hk, hwk⟩
    exact (not_lt_of_ge (Finset.min'_le _ _ (Finset.mem_filter.2
      ⟨(Finset.mem_filter.1 hk).1, hwk⟩))) (Finset.mem_filter.1 hk).2

/-- Sum lower bounds on the terminal integral for disjoint first entrances. -/
theorem measure_biUnion_mul_le_lintegral_of_firstEntrance {Ω ι : Type*}
    [MeasurableSpace Ω] [LinearOrder ι] (μ : Measure Ω)
    (I : Finset ι) (hit : ι → Set Ω) (hHit : ∀ i, MeasurableSet (hit i))
    (f : Ω → ℝ≥0∞) (L : ℝ≥0∞)
    (hLower : ∀ i ∈ I, μ (firstEntranceOn I hit i) * L ≤
      ∫⁻ w in firstEntranceOn I hit i, f w ∂μ) :
    μ (⋃ i ∈ I, hit i) * L ≤ ∫⁻ w, f w ∂μ := by
  rw [← biUnion_firstEntranceOn, measure_biUnion_finset (pairwiseDisjoint_firstEntranceOn I hit)
    (fun i _ => measurableSet_firstEntranceOn I hHit i), Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ I, ∫⁻ w in firstEntranceOn I hit i, f w ∂μ := Finset.sum_le_sum hLower
    _ = ∫⁻ w in ⋃ i ∈ I, firstEntranceOn I hit i, f w ∂μ :=
      (lintegral_biUnion_finset (pairwiseDisjoint_firstEntranceOn I hit)
        (fun i _ => measurableSet_firstEntranceOn I hHit i) f).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- A uniform bound for finite unions extends to countably many observations. -/
theorem measure_countable_biUnion_mul_le_of_finset {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : Set ι) (hT : T.Countable) (hit : ι → Set Ω)
    (L B : ℝ≥0∞)
    (hBound : ∀ I : Finset ι, (↑I : Set ι) ⊆ T → μ (⋃ i ∈ I, hit i) * L ≤ B) :
    μ (⋃ i ∈ T, hit i) * L ≤ B := by
  classical
  letI : Countable T := hT.to_subtype
  let A (J : Finset T) := ⋃ j ∈ J, hit j.1
  have hUnion : (⋃ i ∈ T, hit i) = ⋃ J : Finset T, A J := by
    ext w
    simp only [A, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, hi, hw⟩
      exact ⟨{⟨i, hi⟩}, ⟨i, hi⟩, Finset.mem_singleton_self _, hw⟩
    · rintro ⟨J, j, _, hw⟩
      exact ⟨j.1, j.2, hw⟩
  have hDirected : Directed (· ⊆ ·) A := by
    intro J K
    refine ⟨J ∪ K, ?_, ?_⟩
    · exact iUnion₂_mono' fun j hj => ⟨j, Finset.mem_union_left _ hj, Subset.rfl⟩
    · exact iUnion₂_mono' fun j hj => ⟨j, Finset.mem_union_right _ hj, Subset.rfl⟩
  rw [hUnion, mul_comm, hDirected.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun J => ?_
  let I := J.image (fun j : T => j.1)
  have hImage : A J = ⋃ i ∈ I, hit i := by
    ext w
    simp only [A, I, Set.mem_iUnion, Finset.mem_image, exists_prop]
    constructor
    · rintro ⟨j, hj, hw⟩
      exact ⟨j.1, ⟨j, hj, rfl⟩, hw⟩
    · rintro ⟨i, ⟨j, hj, rfl⟩, hw⟩
      exact ⟨j, hj, hw⟩
  have hSub : (↑I : Set ι) ⊆ T := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi
    exact j.2
  simpa only [hImage, mul_comm] using hBound I hSub

#print axioms biUnion_firstEntranceOn

#print axioms measure_biUnion_mul_le_lintegral_of_firstEntrance

#print axioms measure_countable_biUnion_mul_le_of_finset

end BrownianWinding
