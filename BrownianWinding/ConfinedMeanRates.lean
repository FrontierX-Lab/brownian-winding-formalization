import BrownianWinding.MeshBridgeExit
import BrownianWinding.MeshSizes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- For the high sectors, `log n` is uniformly larger than one. -/
theorem log_three_le_nat_log {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ Real.log (n : ℝ) := by
  have h₃ : (1 : ℝ) ≤ Real.log 3 := by linarith only [Real.log_three_gt_d9]
  exact h₃.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

private theorem one_div_nat_pow_le_one_div {x : ℝ} (hx : 1 ≤ x) {m : ℕ} (hm : 1 ≤ m) :
    1 / x ^ m ≤ 1 / x := by
  have hx₀ : 0 < x := by linarith
  apply one_div_le_one_div_of_le hx₀
  simpa only [pow_one] using pow_le_pow_right₀ hx hm

/-- A lower bound on the sector rate supplies a uniform finite-level absorption. -/
theorem one_div_le_sectorRate {n : ℕ} (hn : 3 ≤ n) :
    1 / (n : ℝ) ≤ sectorRate n := by
  unfold sectorRate
  exact div_le_div_of_nonneg_right (one_le_pow₀ (log_three_le_nat_log hn)) (Nat.cast_nonneg _)

/-- The two tube remainders from (6.7) are bounded by the sector rate. -/
theorem confinedTubeRates_le_sectorRate {n : ℕ} (hn : 3 ≤ n) :
    (1 / (n : ℝ) ^ 33) * Real.sqrt (Real.log n) ≤ sectorRate n ∧
    (1 / (n : ℝ) ^ 25) * (Real.log n) ^ (3 / 2 : ℝ) ≤ sectorRate n := by
  let x : ℝ := n
  let L := Real.log x
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hL : 1 ≤ L := log_three_le_nat_log hn
  have hReal {p : ℝ} (hp : p ≤ 13) : L ^ p ≤ L ^ (13 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by simpa only [Nat.cast_ofNat] using hp)
  constructor
  · rw [Real.sqrt_eq_rpow]
    change (1 / x ^ 33) * L ^ (1 / 2 : ℝ) ≤ L ^ (13 : ℕ) / x
    rw [div_eq_mul_one_div (L ^ (13 : ℕ)) x, mul_comm (L ^ (13 : ℕ)) (1 / x)]
    exact mul_le_mul (one_div_nat_pow_le_one_div hx (by decide)) (hReal (by norm_num))
      (Real.rpow_nonneg (by linarith) _) (by positivity)
  · change (1 / x ^ 25) * L ^ (3 / 2 : ℝ) ≤ L ^ (13 : ℕ) / x
    rw [div_eq_mul_one_div (L ^ (13 : ℕ)) x, mul_comm (L ^ (13 : ℕ)) (1 / x)]
    exact mul_le_mul (one_div_nat_pow_le_one_div hx (by decide)) (hReal (by norm_num))
      (Real.rpow_nonneg (by linarith) _) (by positivity)

/-- A named version of the existing exit proof with its actual witness `128`.
The original existential theorem can be recovered from this specialization. -/
theorem meshBridgeExit_le_128 (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} {κ B : ℝ} {z : Vertices n} (hz : GoodMesh κ B z)
    (i : Fin (meshSize n)) :
    meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤
      ENNReal.ofReal (128 * Real.exp (-(meshRange κ n) ^ 2 / 128)) := by
  let R := meshRange κ n
  have hh : 0 < meshStep n := by
    unfold meshStep
    exact div_pos one_pos (by exact_mod_cast Nat.zero_lt_of_lt i.isLt)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have h1 := bridgeExit_le_wienerSup μ hh (z i.castSucc) (z i.succ) (hz.2.1 i)
  have h2 := wiener_sup_tail μ hμ (by positivity : 0 ≤ R / 4)
  have h3 : ENNReal.ofReal (4 * Real.exp (-(R / 4) ^ 2 / 8)) ≤
      ENNReal.ofReal (128 * Real.exp (-R ^ 2 / 128)) := by
    apply ENNReal.ofReal_le_ofReal
    rw [show -(R / 4) ^ 2 / 8 = -R ^ 2 / 128 by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le
  exact h1.trans (h2.trans h3)

/-- With κ at least 2048, both exit remainders are bounded by the sector rate.
The threshold is independent of the good-mesh overlap constant. -/
theorem confinedMean_exit_scale {κ : ℝ} (hκ : 2048 ≤ κ) {n : ℕ} (hn : 3 ≤ n) :
    let η := 128 * Real.exp (-(meshRange κ n) ^ 2 / 128)
    0 ≤ η ∧ η < 1 ∧ η ≤ 128 * sectorRate n ∧
      (n : ℝ) ^ 2 * meshRange κ n ^ 2 * η ≤ (128 * κ) * sectorRate n := by
  intro η
  let x : ℝ := n
  let L := Real.log x
  have hx₃ : 3 ≤ x := by
    change (3 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hL : 1 ≤ L := log_three_le_nat_log hn
  have hκ₀ : 0 ≤ κ := by linarith
  have hR : meshRange κ n ^ 2 = κ * L := by
    unfold meshRange
    exact Real.sq_sqrt (mul_nonneg hκ₀ (by linarith))
  have hη₀ : 0 ≤ η := by dsimp [η]; positivity
  have hInv : Real.exp (-(meshRange κ n) ^ 2 / 128) ≤ 1 / x ^ 16 := by
    rw [hR, show (1 : ℝ) / x ^ 16 = x ^ (-(16 : ℝ)) by
      rw [Real.rpow_neg hx₀.le, Real.rpow_ofNat, one_div], Real.rpow_def_of_pos hx₀]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hκ (show 0 ≤ L from by linarith)
    change -(κ * L) / 128 ≤ L * (-16)
    linarith only [h]
  have hη : η ≤ 128 * (1 / x ^ 16) := mul_le_mul_of_nonneg_left hInv (by norm_num)
  refine ⟨hη₀, ?_, ?_, ?_⟩
  · have hComp : 1 / x ^ 16 ≤ 1 / (3 : ℝ) ^ 16 :=
      one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) hx₃ _)
    exact hη.trans_lt ((mul_le_mul_of_nonneg_left hComp (by norm_num)).trans_lt (by norm_num))
  · exact hη.trans (mul_le_mul_of_nonneg_left
      ((one_div_nat_pow_le_one_div hx (by decide : 1 ≤ 16)).trans (one_div_le_sectorRate hn))
      (by norm_num))
  · have hLogPow : L ≤ L ^ (13 : ℕ) := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (by decide : 1 ≤ 13)
    change x ^ 2 * meshRange κ n ^ 2 * η ≤ (128 * κ) * (L ^ (13 : ℕ) / x)
    rw [hR]
    calc
      _ ≤ (x ^ 2 * (κ * L)) * (128 * (1 / x ^ 16)) := by
        exact mul_le_mul_of_nonneg_left hη (by positivity)
      _ = (128 * κ) * (L * (1 / x ^ 14)) := by field_simp [hx₀.ne'] <;> ring
      _ ≤ (128 * κ) * (L * (1 / x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (one_div_nat_pow_le_one_div hx (by decide)) (by linarith)) (by positivity)
      _ ≤ _ := by
        rw [mul_one_div L x]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLogPow hx₀.le) (by positivity)

end BrownianWinding
