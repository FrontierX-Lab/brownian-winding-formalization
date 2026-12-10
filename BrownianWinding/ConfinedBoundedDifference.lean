import BrownianWinding.GluedInactive
import BrownianWinding.RadiusBound
import BrownianWinding.PathContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace BrownianWinding

open Set MeasureTheory
open scoped BigOperators ENNReal symmDiff

private theorem glueMesh_eq_of_cellTime_end {n : ℕ} (z : Vertices n)
    (u v : Fin (meshSize n) → PlanarPath) (i : Fin (meshSize n))
    (hSame : ∀ j, j ≠ i → u j = v j) (t : unitInterval)
    (hs : cellTime i t = 0 ∨ cellTime i t = 1) :
    glueMesh z u t = glueMesh z v t := by
  change meshPolygon z t + (∑ j : Fin (meshSize n),
    let s := cellTime j t
    u j s - ((1 - (s : ℝ)) • u j 0 + (s : ℝ) • u j 1)) =
    meshPolygon z t + (∑ j : Fin (meshSize n),
    let s := cellTime j t
    v j s - ((1 - (s : ℝ)) • v j 0 + (s : ℝ) • v j 1))
  apply congrArg (meshPolygon z t + ·)
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : j = i
  · subst j
    rcases hs with hs | hs <;> simp [hs]
  · rw [hSame j hij]

private theorem meshCellParameter_cellTime_of_ne_end {n : ℕ}
    (i : Fin (meshSize n)) (t : unitInterval)
    (h₀ : cellTime i t ≠ 0) (h₁ : cellTime i t ≠ 1) :
    meshCellParameter i (cellTime i t) = t := by
  let d : ℝ := (meshSize n : ℝ) * (t : ℝ) - i.val
  have hd₀ : 0 < d := by
    by_contra! h
    apply h₀
    apply Subtype.ext
    change min 1 (max 0 d) = 0
    rw [max_eq_left h, min_eq_right zero_le_one]
  have hd₁ : d < 1 := by
    by_contra! h
    apply h₁
    apply Subtype.ext
    change min 1 (max 0 d) = 1
    rw [min_eq_left (h.trans (le_max_right _ _))]
  have hV : (cellTime i t : ℝ) = d := by
    change min 1 (max 0 d) = d
    rw [max_eq_right hd₀.le, min_eq_right hd₁.le]
  have hT : (meshSize n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  apply Subtype.ext
  change ((i.val : ℝ) + (cellTime i t : ℝ)) / (meshSize n : ℝ) = t
  rw [hV, div_eq_iff hT]
  dsimp [d]
  ring

private theorem glueMesh_trace_subset_off_cell_disk {n : ℕ} {κ : ℝ} (z : Vertices n)
    (u v : Fin (meshSize n) → PlanarPath) (i : Fin (meshSize n))
    (hSame : ∀ j, j ≠ i → u j = v j)
    (hEnds : ∀ j, u j 0 = z j.castSucc ∧ u j 1 = z j.succ)
    (hConf : u i ∈ staysIn (confinementDisk κ z i)) (y : ℂ)
    (hy : y ∉ confinementDisk κ z i) :
    y ∈ pathTrace (glueMesh z u) → y ∈ pathTrace (glueMesh z v) := by
  rintro ⟨t, ht⟩
  by_cases h₀ : cellTime i t = 0
  · exact ⟨t, (glueMesh_eq_of_cellTime_end z u v i hSame t (Or.inl h₀)).symm.trans ht⟩
  by_cases h₁ : cellTime i t = 1
  · exact ⟨t, (glueMesh_eq_of_cellTime_end z u v i hSame t (Or.inr h₁)).symm.trans ht⟩
  have hParam := meshCellParameter_cellTime_of_ne_end i t h₀ h₁
  have hval := glueMesh_meshCellParameter z u hEnds i (cellTime i t)
  rw [hParam, ht] at hval
  have hIn := hConf (cellTime i t)
  rw [← hval] at hIn
  exact (hy hIn).elim

/-- Changing one confined bridge can affect membership in a winding sector
only inside that bridge's own disk. This holds for all three winding conventions. -/
theorem mem_sector_glueMesh_iff_off_cell_disk {n : ℕ} {κ : ℝ} (z : Vertices n)
    (u v : Fin (meshSize n) → PlanarPath) (i : Fin (meshSize n))
    (hSame : ∀ j, j ≠ i → u j = v j)
    (hu : ∀ j, u j 0 = z j.castSucc ∧ u j 1 = z j.succ)
    (hv : ∀ j, v j 0 = z j.castSucc ∧ v j 1 = z j.succ)
    (hCu : u i ∈ staysIn (confinementDisk κ z i))
    (hCv : v i ∈ staysIn (confinementDisk κ z i))
    (y : ℂ) (hy : y ∉ confinementDisk κ z i) (c : Convention) (k : ℤ) :
    y ∈ sector c (glueMesh z u) k ↔ y ∈ sector c (glueMesh z v) k := by
  have hTrace : y ∈ pathTrace (glueMesh z u) ↔ y ∈ pathTrace (glueMesh z v) :=
    ⟨glueMesh_trace_subset_off_cell_disk z u v i hSame hu hCu y hy,
      glueMesh_trace_subset_off_cell_disk z v u i (fun j hj => (hSame j hj).symm) hv hCv y hy⟩
  by_cases ht : y ∈ pathTrace (glueMesh z u)
  · have ht' := hTrace.mp ht
    cases c <;> simp [sector, ht, ht']
  have ht' : y ∉ pathTrace (glueMesh z v) := fun h => ht (hTrace.mpr h)
  have hLocalU := not_mem_pathTrace_of_not_mem_glueMesh hu ht i
  have hLocalV := not_mem_pathTrace_of_not_mem_glueMesh hv ht' i
  have hAngleCell : angularIncrement (u i) y = angularIncrement (v i) y := by
    rw [angularIncrement_eq_arg_add_index _ _ hLocalU, angularIncrement_eq_arg_add_index _ _ hLocalV,
      chordClosedIndex_eq_zero_of_staysIn_ball hCu hy,
      chordClosedIndex_eq_zero_of_staysIn_ball hCv hy, (hu i).1, (hu i).2, (hv i).1, (hv i).2]
  have hn : 0 < meshSize n := Nat.zero_lt_of_lt i.isLt
  have hAngle : angularIncrement (glueMesh z u) y = angularIncrement (glueMesh z v) y := by
    rw [gluedAngularIncrement_eq_sum hn z u hu y ht, gluedAngularIncrement_eq_sum hn z v hv y ht']
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : j = i
    · simpa only [hij] using hAngleCell
    · rw [hSame j hij]
  have hzero : cellTime i 0 = 0 := by
    apply Subtype.ext
    change min 1 (max 0 ((meshSize n : ℝ) * 0 - (i.val : ℝ))) = 0
    rw [mul_zero, zero_sub, max_eq_left (neg_nonpos.mpr (Nat.cast_nonneg _)),
      min_eq_right zero_le_one]
  have hone : cellTime i 1 = 1 := by
    apply Subtype.ext
    change min 1 (max 0 ((meshSize n : ℝ) * 1 - (i.val : ℝ))) = 1
    have hi : (i.val : ℝ) + 1 ≤ (meshSize n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    rw [mul_one]
    have hd : 1 ≤ (meshSize n : ℝ) - (i.val : ℝ) := by linarith
    exact min_eq_left (hd.trans (le_max_right _ _))
  have hU0 := glueMesh_eq_of_cellTime_end z u v i hSame 0 (Or.inl hzero)
  have hU1 := glueMesh_eq_of_cellTime_end z u v i hSame 1 (Or.inr hone)
  have hChord : closingChord (glueMesh z u) = closingChord (glueMesh z v) := by
    unfold closingChord
    rw [hU0, hU1]
  have hIndex : chordClosedIndex (glueMesh z u) y = chordClosedIndex (glueMesh z v) y := by
    unfold chordClosedIndex
    rw [hAngle, hU0, hU1]
  cases c <;> simp [sector, ht, ht', hAngle, hChord, hIndex, hU0]

private theorem confinementDisk_volume_real {n : ℕ} (κ : ℝ) (z : Vertices n)
    (i : Fin (meshSize n)) :
    volume.real (confinementDisk κ z i) = Real.pi * meshRadius κ n ^ 2 := by
  change (volume (Metric.ball (z i.castSucc) (meshRadius κ n))).toReal = _
  have hR : 0 ≤ meshRadius κ n := by unfold meshRadius meshRange; positivity
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
  simp [mul_comm]

private theorem volume_sector_ne_top_of_high (p : PlanarPath) (c : Convention) (k : ℤ)
    (hk : 2 ≤ k.natAbs) : volume (sector c p k) ≠ ∞ := by
  apply ne_top_of_le_ne_top _ (measure_mono (highSector_subset_radiusBall p c k hk))
  rw [Complex.volume_closedBall]
  finiteness

/-- The area oscillation for one coordinate of the confined bridge family
is bounded by the area of its confinement disk. -/
theorem sectorArea_glueMesh_bounded_difference {n : ℕ} {κ : ℝ} (z : Vertices n)
    (u v : Fin (meshSize n) → PlanarPath) (i : Fin (meshSize n))
    (hSame : ∀ j, j ≠ i → u j = v j)
    (hu : ∀ j, u j 0 = z j.castSucc ∧ u j 1 = z j.succ)
    (hv : ∀ j, v j 0 = z j.castSucc ∧ v j 1 = z j.succ)
    (hCu : u i ∈ staysIn (confinementDisk κ z i))
    (hCv : v i ∈ staysIn (confinementDisk κ z i))
    (c : Convention) (k : ℤ) (hk : 2 ≤ k.natAbs) :
    |sectorArea c (glueMesh z u) k - sectorArea c (glueMesh z v) k| ≤
      Real.pi * meshRadius κ n ^ 2 := by
  let A := sector c (glueMesh z u) k
  let B := sector c (glueMesh z v) k
  let D := confinementDisk κ z i
  have hAB : A ∆ B ⊆ D := by
    intro y hy
    by_contra hn
    have heq := mem_sector_glueMesh_iff_off_cell_disk z u v i hSame hu hv hCu hCv y hn c k
    rcases hy with h | h
    · exact h.2 (heq.mp h.1)
    · exact h.2 (heq.mpr h.1)
  have hM (p : PlanarPath) : MeasurableSet (sector c p k) :=
    (measurableSet_sector_joint c k).preimage (measurable_const.prodMk measurable_id)
  have hFin (p : PlanarPath) := volume_sector_ne_top_of_high p c k hk
  have hDfin : volume D ≠ ∞ := by
    change volume (Metric.ball (z i.castSucc) (meshRadius κ n)) ≠ ∞
    rw [Complex.volume_ball]
    finiteness
  change |volume.real A - volume.real B| ≤ _
  calc
    _ ≤ volume.real (A ∆ B) := abs_measureReal_sub_le_measureReal_symmDiff'
      (hM _).nullMeasurableSet (hM _).nullMeasurableSet (hFin _) (hFin _)
    _ ≤ volume.real D := measureReal_mono hAB hDfin
    _ = _ := confinementDisk_volume_real κ z i

private theorem abs_setIntegral_sub_le_of_mem_iff_off {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A B D : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞) (hDfin : μ D ≠ ∞)
    (hMem : ∀ y ∉ D, y ∈ A ↔ y ∈ B)
    (f : X → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ y, |f y| ≤ M) :
    |(∫ y in A, f y ∂μ) - ∫ y in B, f y ∂μ| ≤ M * μ.real D := by
  classical
  have hInt {S : Set X} (hS : MeasurableSet S) (hSfin : μ S ≠ ∞) :
      Integrable (S.indicator f) μ :=
    (μ.integrableOn_of_bounded hSfin hf.aestronglyMeasurable
      (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hBound y)).integrable_indicator hS
  have hIntA := hInt hA hAfin
  have hIntB := hInt hB hBfin
  have hIntD : Integrable (D.indicator (fun _ => M)) μ :=
    (integrableOn_const (C := M) hDfin).integrable_indicator hD
  have hPoint (y : X) : |A.indicator f y - B.indicator f y| ≤ D.indicator (fun _ => M) y := by
    by_cases hy : y ∈ D
    · by_cases hyA : y ∈ A <;> by_cases hyB : y ∈ B
      all_goals simp [hyA, hyB, hy, hM, hBound y]
    · by_cases hyA : y ∈ A
      · have hyB : y ∈ B := (hMem y hy).mp hyA
        simp [hyA, hyB, hy]
      · have hyB : y ∉ B := fun h => hyA ((hMem y hy).mpr h)
        simp [hyA, hyB, hy]
  rw [← integral_indicator hA, ← integral_indicator hB, ← integral_sub hIntA hIntB]
  calc
    _ ≤ ∫ y, |A.indicator f y - B.indicator f y| ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (μ := μ) (fun y => A.indicator f y - B.indicator f y)
    _ ≤ ∫ y, D.indicator (fun _ => M) y ∂μ :=
      integral_mono
        (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hIntA.sub hIntB).norm)
        hIntD hPoint
    _ = _ := by
      rw [integral_indicator_const M hD, smul_eq_mul, mul_comm]

/-- The same disk controls the change in the integral of a bounded spatial test. -/
theorem sectorIntegral_glueMesh_bounded_difference {n : ℕ} {κ : ℝ} (z : Vertices n)
    (u v : Fin (meshSize n) → PlanarPath) (i : Fin (meshSize n))
    (hSame : ∀ j, j ≠ i → u j = v j)
    (hu : ∀ j, u j 0 = z j.castSucc ∧ u j 1 = z j.succ)
    (hv : ∀ j, v j 0 = z j.castSucc ∧ v j 1 = z j.succ)
    (hCu : u i ∈ staysIn (confinementDisk κ z i))
    (hCv : v i ∈ staysIn (confinementDisk κ z i))
    (c : Convention) (k : ℤ) (hk : 2 ≤ k.natAbs)
    (f : ℂ → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ y, |f y| ≤ M) :
    |(∫ y in sector c (glueMesh z u) k, f y) - ∫ y in sector c (glueMesh z v) k, f y| ≤
      M * (Real.pi * meshRadius κ n ^ 2) := by
  have hMeas (p : PlanarPath) : MeasurableSet (sector c p k) :=
    (measurableSet_sector_joint c k).preimage (measurable_const.prodMk measurable_id)
  have hD : MeasurableSet (confinementDisk κ z i) := Metric.isOpen_ball.measurableSet
  have hDfin : volume (confinementDisk κ z i) ≠ ∞ := by
    rw [confinementDisk, Complex.volume_ball]
    finiteness
  rw [← confinementDisk_volume_real κ z i]
  exact abs_setIntegral_sub_le_of_mem_iff_off (μ := volume) (hMeas _) (hMeas _) hD
    (volume_sector_ne_top_of_high _ c k hk) (volume_sector_ne_top_of_high _ c k hk) hDfin
    (fun y hy => mem_sector_glueMesh_iff_off_cell_disk z u v i hSame hu hv hCu hCv y hy c k)
    f hf hM hBound

/-- A bounded test of the normalized sector measure has the scaled disk oscillation. -/
theorem sectorMeasureIntegral_glueMesh_bounded_difference {n : ℕ} {κ : ℝ} (z : Vertices n)
    (u v : Fin (meshSize n) → PlanarPath) (i : Fin (meshSize n))
    (hSame : ∀ j, j ≠ i → u j = v j)
    (hu : ∀ j, u j 0 = z j.castSucc ∧ u j 1 = z j.succ)
    (hv : ∀ j, v j 0 = z j.castSucc ∧ v j 1 = z j.succ)
    (hCu : u i ∈ staysIn (confinementDisk κ z i))
    (hCv : v i ∈ staysIn (confinementDisk κ z i))
    (c : Convention) (k : ℤ) (hk : 2 ≤ k.natAbs)
    (f : ℂ → ℝ) (hf : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ y, |f y| ≤ M) :
    |(∫ y, f y ∂sectorMeasure c (glueMesh z u) k) -
        ∫ y, f y ∂sectorMeasure c (glueMesh z v) k| ≤
      (2 * Real.pi * (k : ℝ) ^ 2) * (M * (Real.pi * meshRadius κ n ^ 2)) := by
  have hscale : 0 ≤ 2 * Real.pi * (k : ℝ) ^ 2 := by positivity
  simp only [sectorMeasure, integral_smul_measure, ENNReal.toReal_ofReal hscale,
    smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hscale]
  exact mul_le_mul_of_nonneg_left
    (sectorIntegral_glueMesh_bounded_difference z u v i hSame hu hv hCu hCv c k hk f hf hM hBound)
    hscale

#print axioms mem_sector_glueMesh_iff_off_cell_disk
#print axioms sectorArea_glueMesh_bounded_difference
#print axioms sectorIntegral_glueMesh_bounded_difference
#print axioms sectorMeasureIntegral_glueMesh_bounded_difference

end BrownianWinding
