import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Topology

namespace BrownianWinding

/-- A uniform second-order remainder for the reciprocal square at either sign of the
winding level. The shift can encode the principal angle or the increment convention. -/
theorem reciprocalSquare_shift_error {x s : ℝ} (hx : 3 ≤ |x|) (hs : |s| ≤ 1) :
    |1 / (x + s) ^ 2 - 1 / x ^ 2 + 2 * s / x ^ 3| ≤ 9 / |x| ^ 4 := by
  have hxpos : 0 < |x| := by linarith
  have htri : |x| ≤ |x + s| + |s| := by
    simpa only [add_assoc, add_neg_cancel, add_zero, abs_neg] using abs_add_le (x + s) (-s)
  have hlower : 2 * |x| / 3 ≤ |x + s| := by linarith
  have hx0 : x ≠ 0 := abs_pos.mp hxpos
  have hy0 : x + s ≠ 0 := abs_pos.mp (by linarith)
  have hnum : |s| ^ 2 * |3 * x + 2 * s| ≤ 4 * |x| := by
    have hshift : |s| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg s, mul_nonneg (abs_nonneg s) (sub_nonneg.mpr hs)]
    have hlinear : |3 * x + 2 * s| ≤ 4 * |x| := by
      calc
        |3 * x + 2 * s| ≤ |3 * x| + |2 * s| := abs_add_le _ _
        _ = 3 * |x| + 2 * |s| := by rw [abs_mul, abs_mul]; norm_num
        _ ≤ 4 * |x| := by linarith
    calc
      _ ≤ 1 * |3 * x + 2 * s| := mul_le_mul_of_nonneg_right hshift (abs_nonneg _)
      _ ≤ 4 * |x| := by simpa only [one_mul] using hlinear
  have hden : |x| ^ 3 * (2 * |x| / 3) ^ 2 ≤ |x| ^ 3 * |x + s| ^ 2 := by
    gcongr
  have heq :
      1 / (x + s) ^ 2 - 1 / x ^ 2 + 2 * s / x ^ 3 =
        s ^ 2 * (3 * x + 2 * s) / (x ^ 3 * (x + s) ^ 2) := by
    field_simp
    ring
  rw [heq, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  calc
    _ ≤ (4 * |x|) / (|x| ^ 3 * |x + s| ^ 2) := by gcongr
    _ ≤ (4 * |x|) / (|x| ^ 3 * (2 * |x| / 3) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by
      field_simp
      ring

private noncomputable def inverseSquareTailApprox (x : ℝ) : ℝ := 1 / x + 1 / (2 * x ^ 2)

private theorem inverseSquare_midpoint_error {x : ℝ} (hx : 0 < x) :
    1 / x ^ 2 - (inverseSquareTailApprox x - inverseSquareTailApprox (x + 1)) =
      1 / (2 * x ^ 2 * (x + 1) ^ 2) := by
  have hx0 : x ≠ 0 := hx.ne'
  have hx1 : x + 1 ≠ 0 := (by positivity : 0 < x + 1).ne'
  unfold inverseSquareTailApprox
  field_simp
  ring

private theorem inverseFourth_le_cubeDifference {x : ℝ} (hx : 1 ≤ x) :
    1 / x ^ 4 ≤ 2 * (1 / x ^ 3 - 1 / (x + 1) ^ 3) := by
  have hxpos : 0 < x := by positivity
  have hx' : 0 < x + 1 := by positivity
  have hrw : 2 * (1 / x ^ 3 - 1 / (x + 1) ^ 3) =
      (2 * ((x + 1) ^ 3 - x ^ 3)) / (x ^ 3 * (x + 1) ^ 3) := by
    field_simp
  rw [hrw, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : (x + 1) ^ 3 ≤ 2 * ((x + 1) ^ 3 - x ^ 3) * x := by
    nlinarith [pow_nonneg (sub_nonneg.mpr hx) 3, sq_nonneg (x - 1)]
  convert mul_le_mul_of_nonneg_left hpoly (pow_nonneg hxpos.le 3) using 1 <;> ring

private theorem pseries_shift {p : ℕ} (hp : 1 < p) (N : ℕ) :
    Summable (fun m : ℕ => 1 / ((m + N : ℕ) : ℝ) ^ p) :=
  (summable_nat_add_iff N).2 (Real.summable_one_div_nat_pow.2 hp)

private theorem sum_range_differences (f : ℕ → ℝ) (M : ℕ) :
    (∑ m ∈ Finset.range M, (f m - f (m + 1))) = f 0 - f M := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih]; ring

private theorem shiftedInv_tendsto_zero (N : ℕ) :
    Tendsto (fun m : ℕ => 1 / ((m + N : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa only [one_div, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat N)))

private theorem shiftedTailApprox_tendsto_zero (N : ℕ) :
    Tendsto (fun m : ℕ => inverseSquareTailApprox ((m + N : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hs := ((pseries_shift (by decide : 1 < 2) N).mul_left (1 / 2 : ℝ)).tendsto_atTop_zero
  convert (shiftedInv_tendsto_zero N).add hs using 1
  · ext m
    unfold inverseSquareTailApprox
    ring
  · simp

/-- A summable fourth-power remainder costs at most twice the inverse cube of the starting
index. This comparison avoids using Euler–Maclaurin for the cumulative sector mean. -/
theorem tsum_inverseFourth_shift_le (N : ℕ) (hN : 1 ≤ N) :
    (∑' m : ℕ, 1 / ((m + N : ℕ) : ℝ) ^ 4) ≤ 2 / (N : ℝ) ^ 3 := by
  let f : ℕ → ℝ := fun m => 2 * (1 / ((m + N : ℕ) : ℝ) ^ 3)
  have hf := ((pseries_shift (by decide : 1 < 3) N).mul_left (2 : ℝ)).tendsto_atTop_zero
  have hsum := (pseries_shift (by decide : 1 < 4) N).hasSum.tendsto_sum_nat
  have hlim : Tendsto (fun M : ℕ => f 0 - f M) atTop (𝓝 (2 / (N : ℝ) ^ 3)) := by
    have hconst : Tendsto (fun _ : ℕ => f 0) atTop (𝓝 (f 0)) := tendsto_const_nhds
    simpa [f, div_eq_mul_inv] using hconst.sub hf
  apply le_of_tendsto_of_tendsto' hsum hlim
  intro M
  rw [← sum_range_differences f]
  apply Finset.sum_le_sum
  intro m _
  have hxm : 1 ≤ ((m + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + N by omega)
  convert inverseFourth_le_cubeDifference hxm using 1
  simp only [f, Nat.cast_add, Nat.cast_one]
  ring

/-- Explicit first correction to the scaled sum of the inverse-square tail. -/
theorem inverseSquareTail_scaled_error (N : ℕ) (hN : 1 ≤ N) :
    |(N : ℝ) * (∑' m : ℕ, 1 / ((m + N : ℕ) : ℝ) ^ 2) -
        1 - 1 / (2 * (N : ℝ))| ≤ 1 / (N : ℝ) ^ 2 := by
  let f : ℕ → ℝ := fun m => inverseSquareTailApprox ((m + N : ℕ) : ℝ)
  let a : ℕ → ℝ := fun m => 1 / ((m + N : ℕ) : ℝ) ^ 2
  let b : ℕ → ℝ := fun m => 1 / ((m + N : ℕ) : ℝ) ^ 4
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpoint (m : ℕ) : 0 ≤ a m - (f m - f (m + 1)) ∧
      a m - (f m - f (m + 1)) ≤ (1 / 2 : ℝ) * b m := by
    let x : ℝ := ((m + N : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hcast : (((m + 1 + N : ℕ) : ℝ)) = x + 1 := by
      simp only [x, Nat.cast_add, Nat.cast_one]
      ring
    have heq : a m - (f m - f (m + 1)) = 1 / (2 * x ^ 2 * (x + 1) ^ 2) := by
      unfold a f
      rw [hcast]
      exact inverseSquare_midpoint_error hx
    rw [heq]
    refine ⟨by positivity, ?_⟩
    change 1 / (2 * x ^ 2 * (x + 1) ^ 2) ≤ (1 / 2 : ℝ) * (1 / x ^ 4)
    rw [show (1 / 2 : ℝ) * (1 / x ^ 4) = 1 / (2 * (x ^ 2 * x ^ 2)) by
      rw [one_div_mul_one_div, ← pow_add]]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (by linarith) 2) (by positivity)
  have ha : Summable a := pseries_shift (by decide) N
  have hb : Summable b := pseries_shift (by decide) N
  have hlimit : Tendsto (fun M : ℕ => (∑ m ∈ Finset.range M, a m) - (f 0 - f M))
      atTop (𝓝 ((∑' m, a m) - f 0)) := by
    have hconst : Tendsto (fun _ : ℕ => f 0) atTop (𝓝 (f 0)) := tendsto_const_nhds
    simpa only [sub_zero] using ha.hasSum.tendsto_sum_nat.sub
      (hconst.sub (shiftedTailApprox_tendsto_zero N))
  have hlimb : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (1 / 2 : ℝ) * b m)
      atTop (𝓝 ((1 / 2 : ℝ) * ∑' m, b m)) := by
    exact (hb.hasSum.mul_left _).tendsto_sum_nat
  have hlo : 0 ≤ (∑' m, a m) - f 0 := by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlimit
    intro M
    rw [← sum_range_differences f, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun m _ => (hpoint m).1
  have hhi : (∑' m, a m) - f 0 ≤ (1 / 2 : ℝ) * ∑' m, b m := by
    apply le_of_tendsto_of_tendsto' hlimit hlimb
    intro M
    rw [← sum_range_differences f, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun m _ => (hpoint m).2
  have hbnd : (∑' m, a m) - f 0 ≤ 1 / (N : ℝ) ^ 3 := by
    calc
      _ ≤ (1 / 2 : ℝ) * ∑' m, b m := hhi
      _ ≤ (1 / 2 : ℝ) * (2 / (N : ℝ) ^ 3) := by gcongr; exact tsum_inverseFourth_shift_le N hN
      _ = _ := by ring
  change |(N : ℝ) * (∑' m, a m) - 1 - 1 / (2 * (N : ℝ))| ≤ _
  rw [show (N : ℝ) * (∑' m, a m) - 1 - 1 / (2 * (N : ℝ)) =
      (N : ℝ) * ((∑' m, a m) - f 0) by
    simp only [f, inverseSquareTailApprox, Nat.zero_add]
    field_simp
    ring]
  rw [abs_of_nonneg (mul_nonneg hn.le hlo)]
  calc
    _ ≤ (N : ℝ) * (1 / (N : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hbnd hn.le
    _ = _ := by field_simp

/-- Transfer a fourth-order error on each unscaled level into the second-order error
on the cumulative normalized mean. The input sequence includes the factor 2π. -/
theorem cumulative_mean_error_of_level_mean_error
    (mean : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) (C : ℝ) (hC : 0 ≤ C)
    (hmean : ∀ k : ℕ, N ≤ k →
      |mean k - 1 / (k : ℝ) ^ 2| ≤ C / (k : ℝ) ^ 4) :
    |(N : ℝ) * (∑' m : ℕ, mean (m + N)) -
        1 - 1 / (2 * (N : ℝ))| ≤ (2 * C + 1) / (N : ℝ) ^ 2 := by
  let a : ℕ → ℝ := fun m => mean (m + N)
  let b : ℕ → ℝ := fun m => 1 / ((m + N : ℕ) : ℝ) ^ 2
  let c : ℕ → ℝ := fun m => 1 / ((m + N : ℕ) : ℝ) ^ 4
  let d : ℕ → ℝ := fun m => a m - b m
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb : Summable b := pseries_shift (by decide) N
  have hc : Summable c := pseries_shift (by decide) N
  have hpoint (m : ℕ) : ‖d m‖ ≤ C * c m := by
    simpa only [d, a, b, c, Real.norm_eq_abs, mul_one_div] using
      hmean (m + N) (by omega)
  have hd : Summable d := Summable.of_norm_bounded (hc.mul_left C) hpoint
  have ha : Summable a := by
    convert hd.add hb using 1
    ext m
    simp only [d, sub_add_cancel]
  have heq : (∑' m, a m) - (∑' m, b m) = ∑' m, d m := (ha.tsum_sub hb).symm
  have hdiff : |(∑' m, a m) - (∑' m, b m)| ≤ C * (2 / (N : ℝ) ^ 3) := by
    rw [heq]
    calc
      _ ≤ C * (∑' m, c m) := by
        simpa only [Real.norm_eq_abs] using tsum_of_norm_bounded
          (hc.hasSum.mul_left C) hpoint
      _ ≤ _ := mul_le_mul_of_nonneg_left (tsum_inverseFourth_shift_le N hN) hC
  change |(N : ℝ) * (∑' m, a m) - 1 - 1 / (2 * (N : ℝ))| ≤ _
  rw [show (N : ℝ) * (∑' m, a m) - 1 - 1 / (2 * (N : ℝ)) =
      (N : ℝ) * ((∑' m, a m) - (∑' m, b m)) +
      ((N : ℝ) * (∑' m, b m) - 1 - 1 / (2 * (N : ℝ))) by ring]
  calc
    _ ≤ |(N : ℝ) * ((∑' m, a m) - (∑' m, b m))| +
        |(N : ℝ) * (∑' m, b m) - 1 - 1 / (2 * (N : ℝ))| := abs_add_le _ _
    _ ≤ (N : ℝ) * (C * (2 / (N : ℝ) ^ 3)) + 1 / (N : ℝ) ^ 2 := by
      rw [abs_mul, abs_of_nonneg hn.le]
      exact add_le_add (mul_le_mul_of_nonneg_left hdiff hn.le)
        (inverseSquareTail_scaled_error N hN)
    _ = _ := by field_simp

#print axioms reciprocalSquare_shift_error
#print axioms inverseSquareTail_scaled_error
#print axioms cumulative_mean_error_of_level_mean_error

/-- The logarithmically weighted cubic tail from Corollary 1.5. The constant
is independent of the cutoff, and the shifted series is summable. -/
theorem logPowerCubicTail_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      Summable (fun m : ℕ => (Real.log ((m + N : ℕ) : ℝ))^13 / ((m + N : ℕ) : ℝ)^3) ∧
      (∑' m : ℕ, (Real.log ((m + N : ℕ) : ℝ))^13 / ((m + N : ℕ) : ℝ)^3) ≤
        C * (Real.log (N : ℝ))^13 / (N : ℝ)^2 := by
  let c := Real.log 3
  let K := 3 * (Nat.factorial 13 : ℝ) / c^13
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2 * K, by positivity, ?_⟩
  intro N hN
  let a := Real.log (N : ℝ)
  let x (m : ℕ) := ((m + N : ℕ) : ℝ)
  let f (m : ℕ) := (Real.log (x m))^13 / (x m)^3
  let g (m : ℕ) := 1 / (x m)^2
  let B := K * a^13 / (N : ℝ)
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have ha : c ≤ a := Real.log_le_log (by norm_num) hN3
  have ha0 : 0 < a := hc.trans_le ha
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hx (m : ℕ) : (N : ℝ) ≤ x m := by
    dsimp [x]
    exact_mod_cast (Nat.le_add_left N m)
  have hx0 (m : ℕ) : 0 < x m := hNpos.trans_le (hx m)
  have hf0 (m : ℕ) : 0 ≤ f m := by
    have hlog : 0 ≤ Real.log (x m) := Real.log_nonneg (by linarith [hx m])
    dsimp [f]
    positivity
  have hpoint (m : ℕ) : f m ≤ B * g m := by
    let b := Real.log (x m / (N : ℝ))
    have hu : 0 < x m / (N : ℝ) := div_pos (hx0 m) hNpos
    have hb : 0 ≤ b := Real.log_nonneg ((le_div_iff₀ hNpos).2 (by simpa using hx m))
    have hlog : Real.log (x m) = a + b := by
      dsimp [a, b]
      rw [Real.log_div (hx0 m).ne' hNpos.ne']
      ring
    have hfac : 1 ≤ a / c := (le_div_iff₀ hc).2 (by simpa using ha)
    have hsum : a + b ≤ (a / c) * (c + b) := by
      have hmul : b ≤ (a / c) * b := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac hb
      rw [mul_add, div_mul_cancel₀ _ hc.ne']
      linarith only [hmul]
    have hbase : (c + b)^13 ≤ (Nat.factorial 13 : ℝ) * (3 * (x m / (N : ℝ))) := by
      have hexp := (div_le_iff₀ (by positivity : 0 < (Nat.factorial 13 : ℝ))).1
        (Real.pow_div_factorial_le_exp (x := c + b) (show 0 ≤ c + b by positivity) 13)
      have hcexp : Real.exp (c + b) = 3 * (x m / (N : ℝ)) := by
        rw [Real.exp_add, show Real.exp c = 3 from Real.exp_log (by norm_num),
          show Real.exp b = x m / (N : ℝ) from Real.exp_log hu]
      rw [hcexp] at hexp
      exact hexp.trans_eq (mul_comm _ _)
    have hpow : (Real.log (x m))^13 ≤ (a / c)^13 * ((Nat.factorial 13 : ℝ) * (3 * (x m / (N : ℝ)))) := by
      rw [hlog]
      calc
        _ ≤ ((a / c) * (c + b))^13 := pow_le_pow_left₀ (by positivity) hsum _
        _ = (a / c)^13 * (c + b)^13 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)
    calc
      f m ≤ ((a / c)^13 * ((Nat.factorial 13 : ℝ) * (3 * (x m / (N : ℝ))))) / (x m)^3 :=
        div_le_div_of_nonneg_right hpow (by positivity)
      _ = B * g m := by
        dsimp [B, K, g]
        have hm0 := (hx0 m).ne'
        field_simp <;> ring
  have hg : Summable g := pseries_shift (by decide : 1 < 2) N
  have hBg : Summable (fun m => B * g m) := hg.mul_left B
  have hf : Summable f := Summable.of_nonneg_of_le hf0 hpoint hBg
  have hinv := inverseSquareTail_scaled_error N (by omega)
  change |(N : ℝ) * (∑' m : ℕ, g m) - 1 - 1 / (2 * (N : ℝ))| ≤ 1 / (N : ℝ)^2 at hinv
  have hsum : (∑' m : ℕ, g m) ≤ 2 / (N : ℝ) := by
    apply (le_div_iff₀ hNpos).2
    have hhalf : 1 / (2 * (N : ℝ)) ≤ 1 / (2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hsq : 1 / (N : ℝ)^2 ≤ 1 / (2 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg ((N : ℝ) - 3)])
    linarith only [(abs_le.mp hinv).2, hhalf, hsq]
  refine ⟨hf, ?_⟩
  calc
    (∑' m : ℕ, f m) ≤ ∑' m : ℕ, B * g m := hf.tsum_le_tsum hpoint hBg
    _ = B * ∑' m : ℕ, g m := tsum_mul_left
    _ ≤ B * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hsum hB
    _ = _ := by dsimp [B, a]; field_simp <;> ring

end BrownianWinding
