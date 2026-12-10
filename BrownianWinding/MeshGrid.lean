import BrownianWinding.MeshSizes
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.Norm

namespace BrownianWinding

open Set

def meshGridHalfWidth (n : ℕ) : ℤ := 4 * (n : ℤ) ^ 41 + 1

/-- Integer labels of a deterministic translated net for the square of radius n. -/
def meshGrid (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-meshGridHalfWidth n) (meshGridHalfWidth n) ×ˢ
    Finset.Icc (-meshGridHalfWidth n) (meshGridHalfWidth n)

/-- Grid spacing is ε/4; the half-shift in each coordinate excludes the origin. -/
noncomputable def meshGridPoint (n : ℕ) (j : ℤ × ℤ) : ℂ :=
  let δ := tubeRadius n / 4
  ⟨((j.1 : ℝ) + 1 / 2) * δ, ((j.2 : ℝ) + 1 / 2) * δ⟩

theorem meshGridPoint_ne_zero {n : ℕ} (hn : 0 < n) (j : ℤ × ℤ) :
    meshGridPoint n j ≠ 0 := by
  intro hj
  have hd : 0 < tubeRadius n / 4 := by
    unfold tubeRadius
    have hN : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h := congrArg Complex.re hj
  change ((j.1 : ℝ) + 1 / 2) * (tubeRadius n / 4) = 0 at h
  have h' : (j.1 : ℝ) + 1 / 2 = 0 := (mul_eq_zero.mp h).resolve_right hd.ne'
  have hInt : 2 * j.1 = -1 := by
    exact_mod_cast (show (2 : ℝ) * (j.1 : ℝ) = -1 by linarith)
  omega

theorem meshGrid_card_le {n : ℕ} (hn : 0 < n) : (meshGrid n).card ≤ 121 * n ^ 82 := by
  let m := n ^ 41
  have hm : 1 ≤ m := by have := pow_pos hn 41; omega
  have hInt : meshGridHalfWidth n + 1 - -meshGridHalfWidth n =
      (8 * m + 3 : ℕ) := by
    simp only [meshGridHalfWidth, m, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  unfold meshGrid
  rw [Finset.card_product, Int.card_Icc, hInt, Int.toNat_natCast]
  have h : 8 * m + 3 ≤ 11 * m := by omega
  calc
    _ ≤ (11 * m) * (11 * m) := Nat.mul_le_mul h h
    _ = _ := by
      simp only [m, ← pow_add]
      ring

private theorem meshGrid_round {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : |x| ≤ (n : ℝ)) :
    ∃ j : ℤ, j ∈ Finset.Icc (-meshGridHalfWidth n) (meshGridHalfWidth n) ∧
      |x - ((j : ℝ) + 1 / 2) * (tubeRadius n / 4)| ≤ tubeRadius n / 8 := by
  let δ := tubeRadius n / 4
  let a := x / δ
  let j := ⌊a⌋
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < δ := by unfold δ tubeRadius; positivity
  have h₁ := Int.floor_le a
  have h₂ := Int.lt_floor_add_one a
  have habsδ : |a| ≤ 4 * (n : ℝ) ^ 41 := by
    rw [show a = x / δ by rfl, abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).2
    have he : (4 * (n : ℝ) ^ 41) * δ = n := by
      unfold δ tubeRadius
      rw [show (n : ℝ) ^ 41 = (n : ℝ) ^ 40 * n by ring]
      field_simp
    rwa [he]
  have hBound : -(meshGridHalfWidth n : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ meshGridHalfWidth n := by
    unfold meshGridHalfWidth
    push_cast
    exact ⟨by linarith only [h₂, (abs_le.mp habsδ).1], by linarith only [h₁, (abs_le.mp habsδ).2]⟩
  refine ⟨j, Finset.mem_Icc.2 ⟨by exact_mod_cast hBound.1, by exact_mod_cast hBound.2⟩, ?_⟩
  have hEq : x = a * δ := (div_mul_cancel₀ x hd.ne').symm
  have hLow : -(1 / 2 : ℝ) ≤ a - ((j : ℝ) + 1 / 2) := by linarith only [h₁]
  have hHi : a - ((j : ℝ) + 1 / 2) ≤ (1 / 2 : ℝ) := by linarith only [h₂]
  calc
    _ = |a - ((j : ℝ) + 1 / 2)| * δ := by
      rw [hEq, ← sub_mul, abs_mul, abs_of_pos hd]
    _ ≤ (1 / 2 : ℝ) * δ := mul_le_mul_of_nonneg_right (abs_le.2 ⟨hLow, hHi⟩) hd.le
    _ = _ := by unfold δ; ring

theorem exists_meshGridPoint_dist_le {n : ℕ} (hn : 0 < n) {y : ℂ}
    (hr : |y.re| ≤ (n : ℝ)) (hi : |y.im| ≤ (n : ℝ)) :
    ∃ j ∈ meshGrid n, dist y (meshGridPoint n j) ≤ tubeRadius n / 2 := by
  obtain ⟨j, hj, hjd⟩ := meshGrid_round hn hr
  obtain ⟨k, hk, hkd⟩ := meshGrid_round hn hi
  refine ⟨(j,k), Finset.mem_product.2 ⟨hj,hk⟩, ?_⟩
  have hρ : 0 ≤ tubeRadius n := by unfold tubeRadius; positivity
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |y.re - ((j : ℝ) + 1 / 2) * (tubeRadius n / 4)| +
    |y.im - ((k : ℝ) + 1 / 2) * (tubeRadius n / 4)| ≤ _
  linarith only [hjd, hkd, hρ]

/-- A uniform observable disk count can be checked on the finite net. -/
theorem overlapCount_le_of_meshGrid {n : ℕ} (hn : 0 < n) {κ : ℝ}
    (z : Vertices n) (hZ : ∀ i, ‖z i‖ ≤ (n : ℝ) / 2)
    (hRad : meshRadius κ n ≤ (n : ℝ) / 2) (hNet : tubeRadius n / 2 ≤ meshRadius κ n)
    (C : ℕ) (hC : ∀ j ∈ meshGrid n,
      (Finset.univ.filter (fun i : Fin (meshSize n) =>
        dist (z i.castSucc) (meshGridPoint n j) ≤ 2 * meshRadius κ n)).card ≤ C)
    (y : ℂ) : overlapCount κ z y ≤ C := by
  classical
  let S := Finset.univ.filter (fun i : Fin (meshSize n) => y ∈ confinementDisk κ z i)
  change S.card ≤ C
  by_cases hEmpty : S = ∅
  · simp [hEmpty]
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hEmpty
  have hd := (Finset.mem_filter.mp hi).2
  change dist y (z i.castSucc) < meshRadius κ n at hd
  have hy : ‖y‖ ≤ n := by
    have ht := dist_triangle y (z i.castSucc) (0 : ℂ)
    rw [dist_zero_right, dist_zero_right] at ht
    linarith only [ht, hd, hRad, hZ i.castSucc]
  obtain ⟨j, hj, hjd⟩ := exists_meshGridPoint_dist_le hn
    ((Complex.abs_re_le_norm y).trans hy) ((Complex.abs_im_le_norm y).trans hy)
  refine (Finset.card_le_card (t := Finset.univ.filter fun l : Fin (meshSize n) =>
    dist (z l.castSucc) (meshGridPoint n j) ≤ 2 * meshRadius κ n) ?_).trans (hC j hj)
  intro l hl
  have hLocal := (Finset.mem_filter.mp hl).2
  change dist y (z l.castSucc) < meshRadius κ n at hLocal
  have hTriangle := dist_triangle (z l.castSucc) y (meshGridPoint n j)
  rw [dist_comm (z l.castSucc) y] at hTriangle
  exact Finset.mem_filter.2 ⟨Finset.mem_univ l, by linarith only [hTriangle, hLocal, hjd, hNet]⟩

#print axioms meshGrid_card_le
#print axioms exists_meshGridPoint_dist_le
#print axioms overlapCount_le_of_meshGrid

end BrownianWinding
