import BrownianWinding.GeometryCore
import BrownianWinding.MeshSizes

namespace BrownianWinding

open MeasureTheory

private theorem logPlus_mul_le_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logPlus (x * y) ≤ logPlus x + logPlus y := by
  unfold logPlus
  rw [Real.log_mul hx.ne' hy.ne']
  exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The logarithmic area functional from Lemma 3.3 is monotone.
The value at zero is the continuous extension. -/
theorem mul_one_add_logPlus_ratio_mono {a x y : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * (1 + logPlus (a / x)) ≤ y * (1 + logPlus (a / y)) := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp only [zero_mul]
    exact mul_nonneg hxy (by unfold logPlus; linarith [le_max_left 0 (Real.log (a / y))])
  have hy : 0 < y := hx'.trans_le hxy
  have harg : a / x = (a / y) * (y / x) := by
    field_simp [hx'.ne', hy.ne']
  have hyx : 1 ≤ y / x := (one_le_div hx').mpr hxy
  have hlog : 0 ≤ Real.log (y / x) := Real.log_nonneg hyx
  have hMul : x * Real.log (y / x) ≤ y - x := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx')) hx
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ hx'.ne'] at h
  have hG : logPlus (a / x) ≤ logPlus (a / y) + Real.log (y / x) := by
    rw [harg]
    refine (logPlus_mul_le_of_pos (div_pos ha hy) (div_pos hy hx')).trans_eq ?_
    rw [show logPlus (y / x) = Real.log (y / x) by exact max_eq_right hlog]
  have hMono : x * (logPlus (a / x) + 1) ≤ x * (logPlus (a / y) + Real.log (y / x) + 1) :=
    mul_le_mul_of_nonneg_left (add_le_add_left hG 1) hx
  have hrest : x * logPlus (a / y) ≤ y * logPlus (a / y) :=
    mul_le_mul_of_nonneg_right hxy (le_max_left 0 (Real.log (a / y)))
  calc
    _ = x * (logPlus (a / x) + 1) := by ring
    _ ≤ x * (logPlus (a / y) + Real.log (y / x) + 1) := hMono
    _ ≤ _ := by linarith only [hrest, hMul]

/-- The two tube-volume remainders in (6.7) follow from the good-mesh
geometric bound, with constants uniform in the signs and the vertices. -/
theorem meshTube_error_bounds (B : ℝ) (hB : 0 < B) :
    ∃ C > 0, ∀ (k : ℤ), 3 ≤ k.natAbs → ∀ κ : ℝ, ∀ z : Vertices k.natAbs,
      GoodMesh κ B z →
      let α := (volume (polygonTube z)).toReal
      (k : ℝ) ^ 2 * α ≤ C * (1 / (k.natAbs : ℝ) ^ 33) * Real.sqrt (Real.log k.natAbs) ∧
      (meshSize k.natAbs : ℝ) * α *
        (1 + logPlus (Real.pi * meshStep k.natAbs / α)) ≤
        C * (1 / (k.natAbs : ℝ) ^ 25) * (Real.log k.natAbs) ^ (3 / 2 : ℝ) := by
  let ℓ₀ := Real.log 3
  have hℓ₀ : 0 < ℓ₀ := Real.log_pos (by norm_num)
  let D := Real.pi / (B * Real.sqrt ℓ₀)
  have hD : 0 < D := by dsimp [D]; positivity
  let Q := 35 + (1 + logPlus D) / ℓ₀
  have hDlog : 0 ≤ logPlus D := le_max_left _ _
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let C := B + 2 * B * Q
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro k hk κ z hz
  let n : ℝ := (k.natAbs : ℝ)
  let ℓ := Real.log n
  let T : ℝ := (meshSize k.natAbs : ℝ)
  let α := (volume (polygonTube z)).toReal
  let U := B * (1 / n ^ 35) * Real.sqrt ℓ
  have hn₃ : 3 ≤ n := by
    change (3 : ℝ) ≤ (k.natAbs : ℝ)
    exact_mod_cast hk
  have hn : 0 < n := by linarith
  have hn₁ : 1 ≤ n := by linarith
  have hℓ : ℓ₀ ≤ ℓ := Real.log_le_log (by norm_num) hn₃
  have hℓp := hℓ₀.trans_le hℓ
  have hTp : 0 < T := by
    change (0 : ℝ) < (meshSize k.natAbs : ℝ)
    exact_mod_cast meshSize_pos (show 0 < k.natAbs by omega)
  have hT : 1 ≤ T := by
    change (1 : ℝ) ≤ (meshSize k.natAbs : ℝ)
    exact_mod_cast (show 1 ≤ meshSize k.natAbs from meshSize_pos (by omega))
  have hTupper : T ≤ 2 * n ^ 10 := by
    have hTs := (meshSize_bounds k.natAbs).2
    have hcast : T ≤ n ^ 10 + 1 := by
      change (meshSize k.natAbs : ℝ) ≤ (k.natAbs : ℝ) ^ 10 + 1
      exact_mod_cast hTs
    have hpow : 1 ≤ n ^ 10 := one_le_pow₀ hn₁
    linarith
  have hα : 0 ≤ α := ENNReal.toReal_nonneg
  have hαU : α ≤ U := hz.2.2.2.2.2
  have hU : 0 < U := by dsimp [U]; positivity
  have hnAbs : n = |(k : ℝ)| := by simp only [n, Nat.cast_natAbs, Int.cast_abs]
  have hC_B : B ≤ C := le_add_of_nonneg_right (by positivity)
  constructor
  · change (k : ℝ) ^ 2 * α ≤ C * (1 / n ^ 33) * Real.sqrt ℓ
    have hnSq : (k : ℝ) ^ 2 = n ^ 2 := by rw [hnAbs, sq_abs]
    rw [hnSq]
    calc
      _ ≤ n ^ 2 * U := mul_le_mul_of_nonneg_left hαU (sq_nonneg _)
      _ = B * (1 / n ^ 33) * Real.sqrt ℓ := by
        dsimp [U]
        field_simp [hn.ne']
      _ ≤ _ := by gcongr
  · let A := Real.pi * meshStep k.natAbs
    have hA : 0 < A := mul_pos Real.pi_pos (div_pos one_pos hTp)
    have hAπ : A ≤ Real.pi := by
      change Real.pi * (1 / T) ≤ Real.pi
      exact (mul_le_mul_of_nonneg_left ((div_le_one hTp).2 hT) Real.pi_pos.le).trans_eq (mul_one _)
    have hDen : B * Real.sqrt ℓ₀ ≤ B * Real.sqrt ℓ :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hℓ) hB.le
    have hAU : A / U ≤ D * n ^ 35 := by
      have he : A / U = (A / (B * Real.sqrt ℓ)) * n ^ 35 := by
        dsimp [U]
        field_simp [hB.ne', (Real.sqrt_pos.mpr hℓp).ne', hn.ne']
      rw [he]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [D]
      exact (div_le_div_of_nonneg_right hAπ (by positivity)).trans
        (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hDen)
    have hlogA : 1 + logPlus (A / U) ≤ Q * ℓ := by
      have hmono : logPlus (A / U) ≤ logPlus (D * n ^ 35) := by
        unfold logPlus
        exact max_le_max le_rfl (Real.log_le_log (div_pos hA hU) hAU)
      have hpow : logPlus (n ^ 35) = 35 * ℓ := by
        rw [logPlus, Real.log_pow]
        exact max_eq_right (by dsimp [ℓ]; positivity)
      have hprod := logPlus_mul_le_of_pos hD (pow_pos hn 35)
      have hscale : (1 + logPlus D) ≤ (1 + logPlus D) / ℓ₀ * ℓ := by
        have := mul_le_mul_of_nonneg_left hℓ (show 0 ≤ (1 + logPlus D) / ℓ₀ from by positivity)
        rwa [div_mul_cancel₀ _ hℓ₀.ne'] at this
      rw [hpow] at hprod
      dsimp [Q]
      linarith only [hmono, hprod, hscale]
    have hTU : T * U ≤ 2 * B * (1 / n ^ 25) * Real.sqrt ℓ := by
      refine (mul_le_mul_of_nonneg_right hTupper hU.le).trans_eq ?_
      dsimp [U]
      field_simp [hn.ne']
    have hCU : 2 * B * Q ≤ C := le_add_of_nonneg_left hB.le
    change T * α * (1 + logPlus (A / α)) ≤ C * (1 / n ^ 25) * ℓ ^ (3 / 2 : ℝ)
    calc
      _ = T * (α * (1 + logPlus (A / α))) := by ring
      _ ≤ T * (U * (1 + logPlus (A / U))) :=
        mul_le_mul_of_nonneg_left (mul_one_add_logPlus_ratio_mono hA hα hαU) hTp.le
      _ = (T * U) * (1 + logPlus (A / U)) := by ring
      _ ≤ (2 * B * (1 / n ^ 25) * Real.sqrt ℓ) * (Q * ℓ) :=
        mul_le_mul hTU hlogA (by
          have : 0 ≤ logPlus (A / U) := le_max_left _ _
          positivity) (by positivity)
      _ = (2 * B * Q) * (1 / n ^ 25) * ℓ ^ (3 / 2 : ℝ) := by
        have hrl : Real.sqrt ℓ * ℓ = ℓ ^ (3 / 2 : ℝ) := by
          calc
            _ = ℓ ^ (1 / 2 : ℝ) * ℓ ^ (1 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_one]
            _ = _ := by rw [← Real.rpow_add hℓp]; norm_num
        calc
          _ = (2 * B * Q) * (1 / n ^ 25) * (Real.sqrt ℓ * ℓ) := by ring
          _ = _ := by rw [hrl]
      _ ≤ _ := by gcongr

end BrownianWinding
