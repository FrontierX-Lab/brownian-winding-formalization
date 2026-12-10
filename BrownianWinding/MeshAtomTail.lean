import BrownianWinding.PointwiseLeaves
import BrownianWinding.BridgeLaw
import BrownianWinding.LocalJump
import Mathlib.Analysis.Complex.ExponentialBounds

namespace BrownianWinding

open MeasureTheory

/-- At every nonzero index the original bridge law already records the
ordinary integer atom of the chord-closed index. -/
theorem meshBridge_integerAtom_eq_bridgeWindingMass {n : ℕ} (μ : Measure PlanarPath)
    (z : Vertices n) (i : Fin (meshSize n)) (y : ℂ) {k : ℤ} (hk : k ≠ 0) :
    integerAtom (meshBridgeLaw μ z i) (fun w => chordClosedIndex w y) k =
      bridgeWindingMass μ (meshStep n) (z i.castSucc) (z i.succ) y k := by
  unfold integerAtom
  rw [chordClosedIndex_nonzero_atom_eq_off_trace y hk]
  rfl

/-- The large-jump atom hypotheses apply to every selected list of mesh cells
outside the polygon tube, with the same constant and logarithmic scale. -/
theorem meshBridge_atomTailBounds (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∃ C₀ > 0, ∀ {n : ℕ} (hn : 3 ≤ n) (z : Vertices n) {y : ℂ}
      (hy : y ∉ polygonTube z) {m : ℕ} (σ : Fin m → Fin (meshSize n)),
      AtomTailBounds
        (fun i k => integerAtom (meshBridgeLaw μ z (σ i)) (fun w => chordClosedIndex w y) k)
        (fun i => bridgeCoefficient (meshStep n) (z (σ i).castSucc) (z (σ i).succ) y)
        C₀ (81 * Real.log (n : ℝ)) := by
  obtain ⟨C₀, hC₀, hExpansion⟩ := bridgeWindingMass_uniform_expansion
  refine ⟨C₀, hC₀, ?_⟩
  intro n hn z y hy m σ
  let L := 81 * Real.log (n : ℝ)
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) :=
      Real.exp_one_lt_d9.le.trans ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans hnR)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hMeshStep (i : Fin (meshSize n)) : 0 < meshStep n := by
    have hT : (0 : ℝ) < (meshSize n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    exact one_div_pos.mpr hT
  let c (i : Fin (meshSize n)) := bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y
  let q (i : Fin (meshSize n)) := logPlus (1 / bridgeU (meshStep n) (z i.castSucc) (z i.succ) y)
  have hc (i : Fin (meshSize n)) : 0 ≤ c i := bridgeCoefficient_nonneg _ _ _ _
  have hq (i : Fin (meshSize n)) : 0 ≤ q i := le_max_left _ _
  have hq₁ (i : Fin (meshSize n)) : 1 + q i ≤ L := by
    have h := logPlus_inv_bridgeU_le_off_polygonTube hn hy i
    change q i ≤ 80 * Real.log (n : ℝ) at h
    dsimp only [L]
    linarith
  have hq₂ (i : Fin (meshSize n)) : 1 + (q i)^2 ≤ L^2 := by
    calc
      _ ≤ (1 + q i)^2 := by nlinarith only [hq i]
      _ ≤ _ := pow_le_pow_left₀ (add_nonneg zero_le_one (hq i)) (hq₁ i) _
  have hBounds (i : Fin (meshSize n)) (k : ℤ) (hk : 2 ≤ k.natAbs) :=
    hExpansion μ hμ (meshStep n) (z i.castSucc) (z i.succ) y k (hMeshStep i)
      (not_mem_meshSegment_of_not_mem_polygonTube hy i) hk
  have hIndex {k : ℤ} (hk : (2 : ℝ) ≤ |(k : ℝ)|) : 2 ≤ k.natAbs := by
    have hk' : (2 : ℝ) ≤ (k.natAbs : ℝ) := by
      simpa only [Nat.cast_natAbs, Int.cast_abs] using hk
    exact_mod_cast hk'
  have hIndexNe {k : ℤ} (hk : (2 : ℝ) ≤ |(k : ℝ)|) : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  refine ⟨hL, fun i => hc (σ i), ?_, ?_, ?_⟩
  · intro i
    exact (hBounds (σ i) 2 (by decide)).2.2.2.trans
      (mul_le_mul_of_nonneg_left (hq₁ (σ i)) hC₀.le)
  · intro i k hk
    rw [meshBridge_integerAtom_eq_bridgeWindingMass μ z (σ i) y (hIndexNe hk)]
    exact (hBounds (σ i) k (hIndex hk)).2.2.1
  · intro i k hk
    rw [meshBridge_integerAtom_eq_bridgeWindingMass μ z (σ i) y (hIndexNe hk)]
    exact (hBounds (σ i) k (hIndex hk)).2.1.trans
      (mul_le_mul_of_nonneg_left (add_le_add_right
        (div_le_div_of_nonneg_right (hq₂ (σ i)) (sq_nonneg _)) _)
        (div_nonneg (mul_nonneg hC₀.le (hc (σ i))) (sq_nonneg _)))

end BrownianWinding

#print axioms BrownianWinding.meshBridge_integerAtom_eq_bridgeWindingMass
#print axioms BrownianWinding.meshBridge_atomTailBounds
