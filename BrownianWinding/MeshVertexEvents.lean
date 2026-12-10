import BrownianWinding.MeshEstimates
import BrownianWinding.ChordIndexContinuity
import BrownianWinding.AffineChord

namespace BrownianWinding

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem continuous_meshPolygon (n : ℕ) : Continuous (meshPolygon : Vertices n → PlanarPath) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Vertices n × unitInterval => ∑ i : Fin (meshSize n + 1),
    max 0 (1 - |(meshSize n : ℝ) * (p.2 : ℝ) - (i.val : ℝ)|) • p.1 i)
  exact continuous_finset_sum _ fun i _ => by fun_prop

private theorem isClosed_polygonTube_path (r : ℝ) :
    IsClosed {p : PlanarPath × ℂ | ∃ u ∈ pathTrace p.1, dist p.2 u ≤ r} := by
  let A : Set ((PlanarPath × ℂ) × unitInterval) := {q | dist q.1.2 (q.1.1 q.2) ≤ r}
  have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hEq : {p : PlanarPath × ℂ | ∃ u ∈ pathTrace p.1, dist p.2 u ≤ r} = Prod.fst '' A := by
    ext p
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, ht⟩
      exact ⟨(p,t), ht, rfl⟩
    · rintro ⟨⟨p',t⟩, ht, rfl⟩
      exact ⟨p'.1 t, ⟨t,rfl⟩, ht⟩
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ hA

private theorem isClosed_polygonTube_chord (r : ℝ) :
    IsClosed {p : PlanarPath × ℂ | ∃ u ∈ closingChord p.1, dist p.2 u ≤ r} := by
  let A : Set ((PlanarPath × ℂ) × unitInterval) := {q |
    dist q.1.2 ((1 - (q.2 : ℝ)) • q.1.1 0 + (q.2 : ℝ) • q.1.1 1) ≤ r}
  have hA : IsClosed A := isClosed_le (by fun_prop) continuous_const
  have hEq : {p : PlanarPath × ℂ | ∃ u ∈ closingChord p.1, dist p.2 u ≤ r} = Prod.fst '' A := by
    ext p
    change (∃ u ∈ segment ℝ (p.1 0) (p.1 1), dist p.2 u ≤ r) ↔ _
    simp_rw [segment_eq_image]
    constructor
    · rintro ⟨u, ⟨t, ht, rfl⟩, hu⟩
      exact ⟨(p, ⟨t,ht⟩),hu,rfl⟩
    · rintro ⟨⟨p',t⟩, ht, rfl⟩
      exact ⟨_, ⟨(t : ℝ),t.property,rfl⟩, ht⟩
  rw [hEq]
  exact isClosedMap_fst_of_compactSpace _ hA

theorem isClosed_polygonTube_joint (n : ℕ) :
    IsClosed {p : Vertices n × ℂ | p.2 ∈ polygonTube p.1} := by
  let T (p : Vertices n × ℂ) : PlanarPath × ℂ := (meshPolygon p.1,p.2)
  have hT : Continuous T := ((continuous_meshPolygon n).comp continuous_fst).prodMk continuous_snd
  have hEq : {p : Vertices n × ℂ | p.2 ∈ polygonTube p.1} = T ⁻¹'
      ({p : PlanarPath × ℂ | ∃ u ∈ pathTrace p.1, dist p.2 u ≤ tubeRadius n} ∪
        {p : PlanarPath × ℂ | ∃ u ∈ closingChord p.1, dist p.2 u ≤ tubeRadius n}) := by
    ext p
    unfold polygonTube
    simp only [T, mem_preimage, mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨u, hu | hu, hd⟩
      · exact Or.inl ⟨u,hu,hd⟩
      · exact Or.inr ⟨u,hu,hd⟩
    · rintro (⟨u,hu,hd⟩ | ⟨u,hu,hd⟩)
      · exact ⟨u, Or.inl hu, hd⟩
      · exact ⟨u, Or.inr hu, hd⟩
  rw [hEq]
  exact ((isClosed_polygonTube_path _).union (isClosed_polygonTube_chord _)).preimage hT

private theorem isOpen_badWinding_y {n : ℕ} (z : Vertices n) (B : ℝ) :
    IsOpen {y : ℂ | y ∉ polygonTube z ∧ B < |(chordClosedIndex (meshPolygon z) y : ℝ)|} := by
  have hO : IsOpen (polygonTube z)ᶜ :=
    ((isClosed_polygonTube_joint n).preimage (continuous_const.prodMk continuous_id)).isOpen_compl
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  have hOff : y ∉ pathTrace (meshPolygon z) ∧ y ∉ closingChord (meshPolygon z) := by
    constructor <;> intro h
    · exact hy.1 ⟨y, Or.inl h, by simpa [tubeRadius] using (show 0 ≤ tubeRadius n by unfold tubeRadius; positivity)⟩
    · exact hy.1 ⟨y, Or.inr h, by simpa [tubeRadius] using (show 0 ≤ tubeRadius n by unfold tubeRadius; positivity)⟩
  have hY : Continuous (fun y' : ℂ => (meshPolygon z, y')) := continuous_const.prodMk continuous_id
  have hIndex := hY.continuousAt.eventually (chordClosedIndex_eventually_eq (meshPolygon z,y) hOff.1 hOff.2)
  filter_upwards [hO.mem_nhds hy.1, hIndex] with p hP hI
  exact ⟨hP, by simpa only [hI] using hy.2⟩

theorem measurableSet_badWinding {n : ℕ} (B : ℝ) :
    MeasurableSet {z : Vertices n | ∃ y ∉ polygonTube z,
      B < |(chordClosedIndex (meshPolygon z) y : ℝ)|} := by
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense ℂ
  letI : Countable D := hCount.to_subtype
  let A (y : ℂ) : Set (Vertices n) :=
    {z | y ∉ polygonTube z ∧ B < |(chordClosedIndex (meshPolygon z) y : ℝ)|}
  have hEq : {z : Vertices n | ∃ y ∉ polygonTube z,
      B < |(chordClosedIndex (meshPolygon z) y : ℝ)|} = ⋃ y : D, A y := by
    ext z
    rw [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hb⟩
      obtain ⟨y', hD, hy'⟩ := hDense.exists_mem_open (isOpen_badWinding_y z B) ⟨y,hy,hb⟩
      exact ⟨⟨y',hD⟩,hy'⟩
    · rintro ⟨y, hy, hb⟩
      exact ⟨y,hy,hb⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun y => ?_
  have hP := (continuous_meshPolygon n).prodMk (continuous_const (y := (y : ℂ)))
  have hIndex : Measurable (fun z : Vertices n => |(chordClosedIndex (meshPolygon z) y : ℝ)|) := by
    change Measurable ((fun i : ℤ => |(i : ℝ)|) ∘
      ((fun p : PlanarPath × ℂ => chordClosedIndex p.1 p.2) ∘
        (fun z : Vertices n => (meshPolygon z, (y : ℂ)))))
    exact (measurable_of_countable (fun i : ℤ => |(i : ℝ)|)).comp
      (measurable_chordClosedIndex_joint.comp hP.measurable)
  exact (((isClosed_polygonTube_joint n).preimage (continuous_id.prodMk continuous_const)).measurableSet.compl).inter
    (measurableSet_lt measurable_const hIndex)

private theorem isOpen_badOverlap_y {n : ℕ} (κ B : ℝ) (z : Vertices n) :
    IsOpen {y : ℂ | B < (overlapCount κ z y : ℝ)} := by
  classical
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  let I := Finset.univ.filter (fun i : Fin (meshSize n) => y ∈ confinementDisk κ z i)
  have hDisk (i : Fin (meshSize n)) (hi : i ∈ I) : ∀ᶠ y' in 𝓝 y, y' ∈ confinementDisk κ z i :=
    Metric.isOpen_ball.mem_nhds (Finset.mem_filter.mp hi).2
  have hAll : ∀ᶠ y' in 𝓝 y, ∀ i ∈ I, y' ∈ confinementDisk κ z i :=
    (Filter.eventually_all_finset I).2 hDisk
  filter_upwards [hAll] with y' hy'
  have hCount : I.card ≤ overlapCount κ z y' := by
    unfold overlapCount
    exact Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy' i hi⟩
  exact hy.trans_le (by exact_mod_cast hCount)

private theorem measurable_overlapCount {n : ℕ} (κ : ℝ) (y : ℂ) :
    Measurable (fun z : Vertices n => (overlapCount κ z y : ℝ)) := by
  classical
  have hD (i : Fin (meshSize n)) : MeasurableSet {z : Vertices n | y ∈ confinementDisk κ z i} := by
    change MeasurableSet {z : Vertices n | dist y (z i.castSucc) < meshRadius κ n}
    exact (isOpen_lt (continuous_const.dist (continuous_apply _)) continuous_const).measurableSet
  have hE (z : Vertices n) : (overlapCount κ z y : ℝ) =
      ∑ i : Fin (meshSize n), ({z' : Vertices n | y ∈ confinementDisk κ z' i}).indicator 1 z := by
    unfold overlapCount
    have hCount :
        (((Finset.univ : Finset (Fin (meshSize n))).filter
          (fun i => y ∈ confinementDisk κ z i)).card : ℝ) =
        ∑ i ∈ (Finset.univ : Finset (Fin (meshSize n))).filter
          (fun i => y ∈ confinementDisk κ z i), (1 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    simp only [hCount, Finset.sum_filter, Set.indicator, Pi.one_apply, mem_setOf_eq]
  simp_rw [hE]
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (hD i)

theorem measurableSet_badOverlap {n : ℕ} (κ B : ℝ) :
    MeasurableSet {z : Vertices n | ∃ y : ℂ, B < (overlapCount κ z y : ℝ)} := by
  obtain ⟨D, hCount, hDense⟩ := TopologicalSpace.exists_countable_dense ℂ
  letI : Countable D := hCount.to_subtype
  have hEq : {z : Vertices n | ∃ y : ℂ, B < (overlapCount κ z y : ℝ)} =
      ⋃ y : D, {z : Vertices n | B < (overlapCount κ z y : ℝ)} := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨y', hD, hy'⟩ := hDense.exists_mem_open (isOpen_badOverlap_y κ B z) ⟨y,hy⟩
      exact ⟨⟨y',hD⟩,hy'⟩
    · rintro ⟨y, hy⟩
      exact ⟨y,hy⟩
  rw [hEq]
  exact MeasurableSet.iUnion fun y => measurableSet_lt measurable_const (measurable_overlapCount κ y)

end BrownianWinding
