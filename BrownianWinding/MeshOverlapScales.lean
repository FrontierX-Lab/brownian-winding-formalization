import BrownianWinding.MeshSizes
import Mathlib.Analysis.Real.Sqrt

namespace BrownianWinding


theorem meshSize_add_two_le_pow_twelve {n : ℕ} (hn : 3 ≤ n) :
    meshSize n + 2 ≤ n ^ 12 := by
  obtain ⟨_, hT⟩ := meshSize_bounds n
  have hPow₁ : 1 ≤ n ^ 10 := Nat.succ_le_of_lt (pow_pos (by omega : 0 < n) _)
  have hPow₂ : 4 ≤ n ^ 2 := by
    have := Nat.pow_le_pow_left (show 2 ≤ n by omega) 2
    simpa using this
  calc
    _ ≤ n ^ 10 + 3 := by omega
    _ ≤ n ^ 10 + 3 * n ^ 10 := by omega
    _ = n ^ 10 * 4 := by omega
    _ ≤ n ^ 10 * n ^ 2 := Nat.mul_le_mul_left _ hPow₂
    _ = _ := by rw [← pow_add]

theorem log_meshSize_add_two_le {n : ℕ} (hn : 3 ≤ n) :
    Real.log ((meshSize n : ℝ) + 2) ≤ 12 * Real.log (n : ℝ) := by
  have hT : (meshSize n : ℝ) + 2 ≤ (n : ℝ) ^ 12 := by
    exact_mod_cast meshSize_add_two_le_pow_twelve hn
  refine (Real.log_le_log (by positivity) hT).trans_eq ?_
  simp [Real.log_pow]

theorem meshRange_le_half {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 0 < n)
    (hsize : 4 * κ ≤ (n : ℝ)) : meshRange κ n ≤ (n : ℝ) / 2 := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  unfold meshRange
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hN).trans (sub_le_self _ zero_le_one)
  have hProd := mul_le_mul_of_nonneg_right hsize hN.le
  exact (mul_le_mul_of_nonneg_left hlog hκ).trans (by nlinarith only [hProd])

theorem half_tubeRadius_le_meshRadius {κ : ℝ} (hκ : 1 ≤ κ) {n : ℕ}
    (hn : 3 ≤ n) : tubeRadius n / 2 ≤ meshRadius κ n := by
  have hn₀ : 0 < n := by omega
  have hN : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hN₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hLog : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
    have h₁ := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h₂ : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n by omega))
    norm_num at h₁
    exact h₁.trans h₂
  have hκlog : (1 / 4 : ℝ) ≤ κ * Real.log (n : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hκ (by linarith : 0 ≤ Real.log (n : ℝ))
    nlinarith only [h, hLog]
  have hr : (1 / 2 : ℝ) ≤ meshRange κ n := by
    have h := Real.sqrt_le_sqrt hκlog
    have hs : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [hs] at h
    exact h
  have ht : (0 : ℝ) < meshSize n := by exact_mod_cast meshSize_pos hn₀
  have hT : (meshSize n : ℝ) ≤ (n : ℝ) ^ 12 := by
    have h := meshSize_add_two_le_pow_twelve hn
    exact_mod_cast (show meshSize n ≤ n ^ 12 by omega)
  have hS : Real.sqrt (meshSize n : ℝ) ≤ (n : ℝ) ^ 6 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    convert hT using 1
    ring
  have hSm : 1 / (n : ℝ) ^ 6 ≤ Real.sqrt (meshStep n) := by
    unfold meshStep
    simp only [one_div, Real.sqrt_inv]
    exact inv_anti₀ (Real.sqrt_pos.2 ht) hS
  have hPow : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 40 := pow_le_pow_right₀ hN₁ (by decide)
  have heps : tubeRadius n ≤ 1 / (n : ℝ) ^ 6 := by
    unfold tubeRadius
    exact one_div_le_one_div_of_le (pow_pos hN _) hPow
  calc
    _ ≤ ((1 / 2 : ℝ) * (1 / (n : ℝ) ^ 6)) := by linarith only [heps]
    _ ≤ _ := mul_le_mul hr hSm (by positivity) (by positivity)


end BrownianWinding
