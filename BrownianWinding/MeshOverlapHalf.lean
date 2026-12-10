import BrownianWinding.PolygonWindingOffTrace
import BrownianWinding.LoopHalfComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Number of mesh cells in either chronological half of the path. -/
def overlapHalfSize (n : ℕ) : ℕ := (n ^ 10 + 1) / 2

theorem meshSize_eq_overlapHalves (n : ℕ) :
    meshSize n = overlapHalfSize n + overlapHalfSize n := by
  unfold meshSize overlapHalfSize
  omega

/-- The times used to observe either half after its duration is normalized to one. -/
noncomputable def overlapHalfTime (n : ℕ) (i : Fin (overlapHalfSize n + 1)) : unitInterval :=
  ⟨(i.val : ℝ) / overlapHalfSize n, by
    by_cases h : (overlapHalfSize n : ℝ) = 0
    · simp [h]
    · have hp : 0 < (overlapHalfSize n : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h)
      exact ⟨by positivity, (div_le_one hp).2 (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)⟩⟩

def chronologicalHalfIndex (n : ℕ) (i : Fin (overlapHalfSize n + 1)) :
    Fin (meshSize n + 1) :=
  ⟨i.val, by have hi := i.isLt; rw [meshSize_eq_overlapHalves]; omega⟩

private def latterHalfIndex (n : ℕ) (i : Fin (overlapHalfSize n + 1)) :
    Fin (meshSize n + 1) :=
  ⟨overlapHalfSize n + i.val, by rw [meshSize_eq_overlapHalves]; exact Nat.add_lt_add_left i.isLt _⟩

theorem overlapHalfSize_pos {n : ℕ} (hn : 0 < n) : 0 < overlapHalfSize n := by
  have hp : 0 < n ^ 10 := pow_pos hn _
  unfold overlapHalfSize
  omega

theorem firstHalfPath_overlapHalfTime {n : ℕ} (hn : 0 < n) (w : PlanarPath)
    (i : Fin (overlapHalfSize n + 1)) :
    firstHalfPath w (overlapHalfTime n i) = w (meshTime n (chronologicalHalfIndex n i)) := by
  rw [firstHalfPath_apply]
  apply congrArg w
  apply Subtype.ext
  have hsz : (meshSize n : ℝ) = 2 * (overlapHalfSize n : ℝ) := by
    rw [meshSize_eq_overlapHalves, Nat.cast_add, two_mul]
  have hm : (0 : ℝ) < overlapHalfSize n := by exact_mod_cast overlapHalfSize_pos hn
  change ((i.val : ℝ) / overlapHalfSize n) / 2 = (i.val : ℝ) / meshSize n
  rw [hsz]
  field_simp [hm.ne'] <;> ring

private theorem reversedOverlapHalfTime {n : ℕ} (hn : 0 < n) (w : PlanarPath)
    (i : Fin (overlapHalfSize n + 1)) :
    firstHalfPath (reversePlanarPath w) (overlapHalfTime n i) =
      w (meshTime n (latterHalfIndex n i.rev)) := by
  rw [firstHalfPath_overlapHalfTime hn]
  change w (unitInterval.symm (meshTime n (chronologicalHalfIndex n i))) = _
  apply congrArg w
  apply Subtype.ext
  rw [unitInterval.coe_symm_eq]
  have hi : i.val ≤ overlapHalfSize n := Nat.lt_succ_iff.mp i.isLt
  have hir : i.rev.val = overlapHalfSize n - i.val := by rw [Fin.val_rev]; omega
  have hsz : (meshSize n : ℝ) = 2 * (overlapHalfSize n : ℝ) := by
    rw [meshSize_eq_overlapHalves, Nat.cast_add, two_mul]
  have hm : (0 : ℝ) < overlapHalfSize n := by exact_mod_cast overlapHalfSize_pos hn
  change 1 - (i.val : ℝ) / meshSize n = ((overlapHalfSize n + i.rev.val : ℕ) : ℝ) / meshSize n
  rw [hsz, hir, Nat.cast_add, Nat.cast_sub hi]
  field_simp [hm.ne'] <;> ring

/-- A finite walk occupation functional, including time zero and excluding the right endpoint. -/
noncomputable def leftEndpointSum {m : ℕ} (f : ℂ → ℝ) (z : Fin (m + 1) → ℂ) : ℝ :=
  ∑ i : Fin m, f (z i.castSucc)

theorem leftEndpointSum_reverse_le_add_one {m : ℕ} (f : ℂ → ℝ)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (z : Fin (m + 1) → ℂ) :
    leftEndpointSum f z ≤ leftEndpointSum f (fun i => z i.rev) + 1 := by
  have hA := Fin.sum_univ_castSucc (fun i : Fin (m + 1) => f (z i))
  have hB := Fin.sum_univ_succ (fun i : Fin (m + 1) => f (z i))
  have hRev : leftEndpointSum f (fun i => z i.rev) = ∑ i : Fin m, f (z i.succ) := by
    unfold leftEndpointSum
    simp only [Fin.rev_castSucc]
    exact Equiv.sum_comp (Fin.revPerm (n := m)) (fun i : Fin m => f (z i.succ))
  rw [hRev]
  unfold leftEndpointSum
  linarith only [hA, hB, (hf (z 0)).2, (hf (z (Fin.last m))).1]

private theorem leftEndpointSum_mesh_split {n : ℕ} (f : ℂ → ℝ) (z : Vertices n) :
    leftEndpointSum f z =
      leftEndpointSum f (z ∘ chronologicalHalfIndex n) +
      leftEndpointSum f (z ∘ latterHalfIndex n) := by
  let m := overlapHalfSize n
  let F (i : Fin (meshSize n)) := f (z i.castSucc)
  let G (i : Fin (m + m)) := F (i.cast (meshSize_eq_overlapHalves n).symm)
  change (∑ i, F i) = _
  calc
    _ = ∑ i, G i := (Fin.sum_congr' F (meshSize_eq_overlapHalves n).symm).symm
    _ = _ := by rw [Fin.sum_univ_add] <;> rfl

/-- The left endpoint count for the full mesh is at most the two half-path
counts plus one. The one accounts for exchanging the midpoint and terminal point. -/
theorem mesh_leftEndpointSum_le_halfSums {n : ℕ} (hn : 0 < n)
    (f : ℂ → ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (w : PlanarPath) :
    leftEndpointSum f (meshVertices w n) ≤
      leftEndpointSum f (fun i => firstHalfPath w (overlapHalfTime n i)) +
        leftEndpointSum f (fun i => firstHalfPath (reversePlanarPath w) (overlapHalfTime n i)) + 1 := by
  rw [leftEndpointSum_mesh_split f]
  simp_rw [reversedOverlapHalfTime hn]
  simp_rw [firstHalfPath_overlapHalfTime hn]
  let L := leftEndpointSum f (fun i => w (meshTime n (chronologicalHalfIndex n i)))
  let H := leftEndpointSum f (fun i => w (meshTime n (latterHalfIndex n i)))
  let R := leftEndpointSum f (fun i => w (meshTime n (latterHalfIndex n i.rev)))
  change L + H ≤ L + R + 1
  have h : H ≤ R + 1 :=
    leftEndpointSum_reverse_le_add_one f hf (meshVertices w n ∘ latterHalfIndex n)
  exact (add_le_add (le_refl L) h).trans_eq (add_assoc L R 1).symm

theorem measurable_leftEndpointSum_half {n : ℕ} {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable (fun w : PlanarPath => leftEndpointSum f (fun i => w (overlapHalfTime n i))) := by
  unfold leftEndpointSum
  exact Finset.measurable_fun_sum _ (fun i _ => hf.comp (ContinuousMap.measurable_eval _))

/-- A tail for a single half of motion transfers to the full loop with a
factor four in probability and one extra endpoint in the threshold. -/
theorem mesh_leftEndpointSum_loop_tail {n : ℕ} (hn : 0 < n) {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (f : ℂ → ℝ) (hf : Measurable f)
    (h01 : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (a : ℝ) :
    bridgeLaw μ 1 0 0 {w | 2 * a + 1 < leftEndpointSum f (meshVertices w n)} ≤
      4 * μ {w | a < leftEndpointSum f (fun i => firstHalfPath w (overlapHalfTime n i))} := by
  let A : Set PlanarPath := {w | a < leftEndpointSum f (fun i => w (overlapHalfTime n i))}
  let P := bridgeLaw μ 1 0 0
  let L := firstHalfPath
  let R := firstHalfPath ∘ reversePlanarPath
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_leftEndpointSum_half hf)
  have hL : Measurable L := measurable_firstHalfPath
  have hR : Measurable R := hL.comp measurable_reversePlanarPath
  have hSplit : {w | 2 * a + 1 < leftEndpointSum f (meshVertices w n)} ⊆ (L ⁻¹' A) ∪ (R ⁻¹' A) := by
    intro w hw
    by_contra hBoth
    have h₁ : leftEndpointSum f (fun i => L w (overlapHalfTime n i)) ≤ a :=
      le_of_not_gt (fun h => hBoth (Or.inl h))
    have h₂ : leftEndpointSum f (fun i => R w (overlapHalfTime n i)) ≤ a :=
      le_of_not_gt (fun h => hBoth (Or.inr h))
    change 2 * a + 1 < leftEndpointSum f (meshVertices w n) at hw
    have hSum : leftEndpointSum f (meshVertices w n) ≤ a + a + 1 :=
      (mesh_leftEndpointSum_le_halfSums hn f h01 w).trans
        (add_le_add (add_le_add h₁ h₂) (le_refl (1 : ℝ)))
    linarith only [hSum, hw]
  obtain ⟨hLT, hRT⟩ := unitLoop_bothHalves_le_twice_wiener hμ
  have stepL : P (L ⁻¹' A) ≤ 2 * μ (L ⁻¹' A) := by
    rw [← Measure.map_apply (μ := P) hL hA, ← Measure.map_apply (μ := μ) hL hA]
    simpa only [Measure.smul_apply, smul_eq_mul] using hLT A
  have stepR : P (R ⁻¹' A) ≤ 2 * μ (L ⁻¹' A) := by
    rw [← Measure.map_apply (μ := P) hR hA, ← Measure.map_apply (μ := μ) hL hA]
    simpa only [Measure.smul_apply, smul_eq_mul] using hRT A
  calc
    _ ≤ P ((L ⁻¹' A) ∪ (R ⁻¹' A)) := measure_mono hSplit
    _ ≤ P (L ⁻¹' A) + P (R ⁻¹' A) := measure_union_le _ _
    _ ≤ 2 * μ (L ⁻¹' A) + 2 * μ (L ⁻¹' A) := add_le_add stepL stepR
    _ = 4 * μ (L ⁻¹' A) := by rw [← add_mul]; norm_num

/-- Sum of principal angles over a chronological half after time normalization. -/
noncomputable def halfMeshPrincipalAngleSum (n : ℕ) (w : PlanarPath) (y : ℂ) : ℝ :=
  ∑ i : Fin (overlapHalfSize n), Complex.arg
    ((w (overlapHalfTime n i.succ) - y) / (w (overlapHalfTime n i.castSucc) - y))

theorem measurable_halfMeshPrincipalAngleSum (n : ℕ) (y : ℂ) :
    Measurable (fun w : PlanarPath => halfMeshPrincipalAngleSum n w y) := by
  unfold halfMeshPrincipalAngleSum
  exact Finset.measurable_fun_sum _ fun i _ => Complex.measurable_arg.comp
    (((ContinuousMap.measurable_eval (overlapHalfTime n i.succ)).sub_const y).div
      ((ContinuousMap.measurable_eval (overlapHalfTime n i.castSucc)).sub_const y))

/-- The second half changes sign under reversal whenever its edges miss the point. -/
theorem meshPolygonPrincipalAngleSum_eq_half_diff {n : ℕ} (hn : 0 < n) (w : PlanarPath) (y : ℂ)
    (hEdges : ∀ i : Fin (meshSize n), y ∉ segment ℝ
      (meshVertices w n i.castSucc) (meshVertices w n i.succ)) :
    meshPolygonPrincipalAngleSum (meshVertices w n) y =
      halfMeshPrincipalAngleSum n (firstHalfPath w) y -
        halfMeshPrincipalAngleSum n (firstHalfPath (reversePlanarPath w)) y := by
  let M := overlapHalfSize n
  let z := meshVertices w n
  let L (i : Fin M) := Complex.arg
    ((z (chronologicalHalfIndex n i.succ) - y) / (z (chronologicalHalfIndex n i.castSucc) - y))
  let R (i : Fin M) := Complex.arg
    ((z (latterHalfIndex n i.succ) - y) / (z (latterHalfIndex n i.castSucc) - y))
  let F (i : Fin (meshSize n)) := Complex.arg ((z i.succ - y) / (z i.castSucc - y))
  let G (i : Fin (M + M)) := F (i.cast (meshSize_eq_overlapHalves n).symm)
  have hSplit : meshPolygonPrincipalAngleSum z y = (∑ i, L i) + ∑ i, R i := by
    change (∑ i, F i) = _
    calc
      _ = ∑ i, G i := (Fin.sum_congr' F (meshSize_eq_overlapHalves n).symm).symm
      _ = _ := by rw [Fin.sum_univ_add] <;> rfl
  have hLeft : halfMeshPrincipalAngleSum n (firstHalfPath w) y = ∑ i, L i := by
    simp only [halfMeshPrincipalAngleSum, firstHalfPath_overlapHalfTime hn, L, z, meshVertices] <;> rfl
  have hRight : halfMeshPrincipalAngleSum n (firstHalfPath (reversePlanarPath w)) y = -∑ i, R i := by
    unfold halfMeshPrincipalAngleSum
    simp_rw [reversedOverlapHalfTime hn, Fin.rev_succ, Fin.rev_castSucc]
    rw [← Finset.sum_neg_distrib]
    refine (Equiv.sum_comp (Fin.revPerm (n := M)) (fun i : Fin M => Complex.arg
      ((z (latterHalfIndex n i.castSucc) - y) / (z (latterHalfIndex n i.succ) - y)))).trans ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    let j : Fin (meshSize n) := ⟨M + i.val, by
      rw [meshSize_eq_overlapHalves]
      exact Nat.add_lt_add_left i.isLt _⟩
    exact principalArg_reverse_of_not_mem_segment (hEdges j)
  rw [hSplit, hLeft, hRight, sub_neg_eq_add]

/-- A half-path winding tail transfers to full-loop polygons on the edge-avoidance event. -/
theorem meshPolygonPrincipalAngleSum_loop_tail {n : ℕ} (hn : 0 < n) {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (y : ℂ) (a : ℝ) :
    bridgeLaw μ 1 0 0 {w | (∀ i : Fin (meshSize n), y ∉ segment ℝ
      (meshVertices w n i.castSucc) (meshVertices w n i.succ)) ∧
      2 * a < |meshPolygonPrincipalAngleSum (meshVertices w n) y|} ≤
      4 * μ {w | a < |halfMeshPrincipalAngleSum n (firstHalfPath w) y|} := by
  let P := bridgeLaw μ 1 0 0
  let L := firstHalfPath
  let R := firstHalfPath ∘ reversePlanarPath
  let A : Set PlanarPath := {w | a < |halfMeshPrincipalAngleSum n w y|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_halfMeshPrincipalAngleSum n y))
  have hL : Measurable L := measurable_firstHalfPath
  have hR : Measurable R := hL.comp measurable_reversePlanarPath
  have hSub : {w | (∀ i : Fin (meshSize n), y ∉ segment ℝ
      (meshVertices w n i.castSucc) (meshVertices w n i.succ)) ∧
      2 * a < |meshPolygonPrincipalAngleSum (meshVertices w n) y|} ⊆ (L ⁻¹' A) ∪ (R ⁻¹' A) := by
    rintro w ⟨hEdges, hAngle⟩
    by_contra hBoth
    have hLeft : |halfMeshPrincipalAngleSum n (L w) y| ≤ a :=
      le_of_not_gt (fun h => hBoth (Or.inl h))
    have hRight : |halfMeshPrincipalAngleSum n (R w) y| ≤ a :=
      le_of_not_gt (fun h => hBoth (Or.inr h))
    rw [meshPolygonPrincipalAngleSum_eq_half_diff hn w y hEdges] at hAngle
    have hTriangle := (abs_sub (halfMeshPrincipalAngleSum n (L w) y)
      (halfMeshPrincipalAngleSum n (R w) y)).trans (add_le_add hLeft hRight)
    change 2 * a < |halfMeshPrincipalAngleSum n (L w) y - halfMeshPrincipalAngleSum n (R w) y| at hAngle
    exact (not_lt_of_ge (by simpa only [two_mul] using hTriangle)) hAngle
  obtain ⟨hLT, hRT⟩ := unitLoop_bothHalves_le_twice_wiener hμ
  have stepL : P (L ⁻¹' A) ≤ 2 * μ (L ⁻¹' A) := by
    rw [← Measure.map_apply (μ := P) hL hA, ← Measure.map_apply (μ := μ) hL hA]
    simpa only [Measure.smul_apply, smul_eq_mul] using hLT A
  have stepR : P (R ⁻¹' A) ≤ 2 * μ (L ⁻¹' A) := by
    rw [← Measure.map_apply (μ := P) hR hA, ← Measure.map_apply (μ := μ) hL hA]
    simpa only [Measure.smul_apply, smul_eq_mul] using hRT A
  calc
    _ ≤ P ((L ⁻¹' A) ∪ (R ⁻¹' A)) := measure_mono hSub
    _ ≤ P (L ⁻¹' A) + P (R ⁻¹' A) := measure_union_le _ _
    _ ≤ 2 * μ (L ⁻¹' A) + 2 * μ (L ⁻¹' A) := add_le_add stepL stepR
    _ = 4 * μ (L ⁻¹' A) := by rw [← add_mul]; norm_num

end BrownianWinding
