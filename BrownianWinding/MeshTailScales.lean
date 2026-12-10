import BrownianWinding.MeshSizes
import BrownianWinding.MeshOverlapScales
import BrownianWinding.SectorRateCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace BrownianWinding

open MeasureTheory Set

/-- With a sufficiently large common range parameter, the bridge-exit error
is below one and its sum over all cells is at most the desired power tail. -/
theorem meshExitScale {β κ : ℝ} (hβ : 0 < β) (hκ : 128 * (β + 15) ≤ κ)
    {n : ℕ} (hn : 3 ≤ n) :
    let η := 128 * Real.exp (-(meshRange κ n) ^ 2 / 128)
    0 ≤ η ∧ η < 1 ∧ (meshSize n : ℝ) * η ≤ 128 * (n : ℝ) ^ (-β) := by
  let x : ℝ := n
  have hx3 : 3 ≤ x := by
    change (3 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hLog := Real.log_nonneg hx1
  have hκ0 : 0 ≤ κ := by linarith
  let η := 128 * Real.exp (-(meshRange κ n) ^ 2 / 128)
  have hExp : Real.exp (-(meshRange κ n) ^ 2 / 128) ≤ x ^ (-(β + 15)) := by
    rw [meshRange, Real.sq_sqrt (mul_nonneg hκ0 hLog), Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hκ hLog
    dsimp [x] at h ⊢
    nlinarith only [h]
  have hT : (meshSize n : ℝ) ≤ x ^ (12 : ℕ) := by
    have h := meshSize_add_two_le_pow_twelve hn
    change (meshSize n : ℝ) ≤ (n : ℝ) ^ (12 : ℕ)
    exact_mod_cast (show meshSize n ≤ n ^ 12 by omega)
  have hη : η ≤ 128 * x ^ (-(β + 15)) := mul_le_mul_of_nonneg_left hExp (by norm_num)
  refine ⟨mul_nonneg (by norm_num) (Real.exp_pos _).le, ?_, ?_⟩
  · have hPow : x ^ (-(β + 15)) ≤ x ^ (-5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc
      η ≤ 128 * x ^ (-5 : ℝ) := hη.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))
      _ = 128 / x ^ (5 : ℕ) := by rw [Real.rpow_neg hx0.le, Real.rpow_ofNat, div_eq_mul_inv]
      _ ≤ 128 / (3 : ℝ) ^ 5 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) hx3 5)
      _ < 1 := by norm_num
  · change (meshSize n : ℝ) * η ≤ _
    calc
      _ ≤ x ^ (12 : ℕ) * (128 * x ^ (-(β + 15))) := by
        exact mul_le_mul hT hη (by dsimp [η]; positivity) (by positivity)
      _ = 128 * x ^ (-(β + 3)) := by
        rw [mul_left_comm, ← Real.rpow_natCast x 12, ← Real.rpow_add hx0]
        norm_num only [Nat.cast_ofNat]
        rw [show (12 : ℝ) + -(β + 15) = -(β + 3) by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by norm_num)

/-- The concentration exponent at the paper's rate has the exact power
four and log power twenty-four uniformly for both signed levels. -/
theorem meshConcentrationScale {κ : ℝ} (hκ : 0 < κ) {k : ℤ} (hk : 3 ≤ k.natAbs) :
    (k.natAbs : ℝ) ^ 4 * (Real.log k.natAbs) ^ 24 / (2 * Real.pi ^ 4 * κ ^ 2) ≤
      sectorRate k.natAbs ^ 2 * (meshSize k.natAbs : ℝ) /
        (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * (meshRange κ k.natAbs) ^ 4) := by
  let n := k.natAbs
  let x : ℝ := n
  let L := Real.log x
  have hx3 : 3 ≤ x := by
    change (3 : ℝ) ≤ (k.natAbs : ℝ)
    exact_mod_cast hk
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hT : x ^ (10 : ℕ) ≤ meshSize n := by dsimp [x]; exact_mod_cast (meshSize_bounds n).1
  have hk4 : (k : ℝ) ^ 4 = x ^ 4 := by
    have hx : x = |(k : ℝ)| := by simp [x, n, Nat.cast_natAbs]
    rw [hx, ← abs_pow, abs_of_nonneg (by positivity)]
  have hr4 : meshRange κ n ^ 4 = (κ * L) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, meshRange, Real.sq_sqrt (mul_nonneg hκ.le hL.le)]
  have hR : sectorRate n = L ^ 13 / x := rfl
  change x ^ 4 * L ^ 24 / (2 * Real.pi ^ 4 * κ ^ 2) ≤
    sectorRate n ^ 2 * (meshSize n : ℝ) / (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * meshRange κ n ^ 4)
  rw [hk4, hr4, hR]
  calc
    _ = (L ^ 13 / x) ^ 2 * x ^ (10 : ℕ) / (2 * Real.pi ^ 4 * x ^ 4 * (κ * L) ^ 2) := by
      field_simp [hx0.ne', hL.ne', hκ.ne', Real.pi_ne_zero] <;> ring
    _ ≤ _ := by gcongr

end BrownianWinding
