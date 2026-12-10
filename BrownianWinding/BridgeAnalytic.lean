import BrownianWinding.BridgeEstimates

noncomputable section

open MeasureTheory Set

namespace BrownianWinding

/-- Finiteness of the second moment in the weighted Bessel integral. -/
private theorem integrableOn_weighted_besselKernel {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => (1 + s ^ 2) * Real.exp (-u * Real.cosh s)) (Ioi (0 : ℝ)) := by
  have hA : 0 < 1 + 16 / u ^ 2 := by positivity
  have hInt := (integrableOn_exp_mul_Ioi (show -(u / 2) < 0 by linarith) 0).const_mul
    (1 + 16 / u ^ 2)
  apply hInt.mono'
  · exact (by fun_prop : Continuous (fun s : ℝ =>
      (1 + s ^ 2) * Real.exp (-u * Real.cosh s))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt (show 0 < s from hs)
    have hsc : s ≤ Real.cosh s := (Real.self_le_sinh_iff.mpr hs0).trans (by
      rw [Real.sinh_eq, Real.cosh_eq]
      linarith only [Real.exp_pos (-s)])
    have he : Real.exp (-u * Real.cosh s) ≤ Real.exp (-u * s) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hsc (by linarith))
    have h4 : u * s / 4 ≤ Real.exp (u * s / 4) := by linarith [Real.add_one_le_exp (u * s / 4)]
    have hs4 : (u * s / 4) ^ 2 ≤ Real.exp (u * s / 4) ^ 2 := by gcongr
    rw [pow_two (Real.exp (u * s / 4)), ← Real.exp_add, show u * s / 4 + u * s / 4 = u * s / 2 by ring] at hs4
    have hE : 1 ≤ Real.exp (u * s / 2) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
    have hP : 1 + s ^ 2 ≤ (1 + 16 / u ^ 2) * Real.exp (u * s / 2) := by
      have hsq : s ^ 2 ≤ (16 / u ^ 2) * Real.exp (u * s / 2) := calc
        _ = (16 / u ^ 2) * (u * s / 4) ^ 2 := by field_simp <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs4 (by positivity)
      linarith only [hE, hsq]
    rw [Real.norm_of_nonneg (show 0 ≤ (1 + s ^ 2) * Real.exp (-u * Real.cosh s) by positivity)]
    calc
      _ ≤ (1 + s ^ 2) * Real.exp (-u * s) := mul_le_mul_of_nonneg_left he (by positivity)
      _ ≤ ((1 + 16 / u ^ 2) * Real.exp (u * s / 2)) * Real.exp (-u * s) :=
        mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add, show u * s / 2 + -u * s = -(u / 2) * s by ring]

private theorem integrableOn_besselKernel_of_weight {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun s => Real.exp (-u * Real.cosh s)) (Ioi (0 : ℝ)) := by
  apply (integrableOn_weighted_besselKernel hu).mono'
  · exact (by fun_prop : Continuous (fun s : ℝ => Real.exp (-u * Real.cosh s))).aestronglyMeasurable
  · filter_upwards with s
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ = 1 * Real.exp (-u * Real.cosh s) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg s]) (Real.exp_pos _).le

/-- The inverse-square error from shifting a large level by at most one half. -/
private theorem inverseSquare_halfShift_bound {k a : ℝ} (hk : 2 ≤ |k|) (ha : |a| ≤ 1 / 2) :
    |1 / (k + a) ^ 2 - 1 / k ^ 2| ≤ 8 / |k| ^ 3 := by
  have hka : |k| / 2 ≤ |k + a| := by
    have htri := abs_sub (k + a) a
    rw [add_sub_cancel_right] at htri
    linarith
  have hkpos : 0 < |k| := by linarith
  have hkapos : 0 < |k + a| := by linarith
  have hk0 : k ≠ 0 := abs_pos.1 hkpos
  have hka0 : k + a ≠ 0 := abs_pos.1 hkapos
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
  have hka2 : 0 < (k + a) ^ 2 := sq_pos_of_ne_zero hka0
  have hden : |k| ^ 2 / 4 ≤ (k + a) ^ 2 := by
    have hs : (|k| / 2) ^ 2 ≤ |k + a| ^ 2 := by gcongr
    rw [div_pow, sq_abs (k + a)] at hs
    norm_num at hs
    simpa only [sq_abs] using hs
  have hfrac : 1 / (k + a) ^ 2 - 1 / k ^ 2 = (k ^ 2 - (k + a) ^ 2) / ((k + a) ^ 2 * k ^ 2) := by
    field_simp
  have hnum : |k ^ 2 - (k + a) ^ 2| ≤ 2 * |k| := by
    calc
      _ = |2 * k * a + a ^ 2| := by rw [show k ^ 2 - (k + a) ^ 2 = -(2 * k * a + a ^ 2) by ring, abs_neg]
      _ ≤ |2 * k * a| + |a ^ 2| := by
        simpa only [sub_neg_eq_add, abs_neg] using (abs_sub (2 * k * a) (-a ^ 2))
      _ = 2 * |k| * |a| + |a| ^ 2 := by simp [abs_mul, abs_pow]
      _ ≤ 2 * |k| * (1 / 2) + (1 / 2) ^ 2 := by gcongr
      _ ≤ _ := by linarith
  rw [hfrac, abs_div, abs_of_pos (mul_pos hka2 hk2)]
  apply (div_le_div_iff₀ (mul_pos hka2 hk2) (by positivity)).2
  calc
    _ ≤ (2 * |k|) * |k| ^ 3 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 8 * ((|k| ^ 2 / 4) * k ^ 2) := by rw [← sq_abs k]; ring
    _ ≤ _ := by gcongr

/-- The analytic kernel mass in (2.2), before identifying it with the bridge law. -/
def bridgeKernelMass (u φ k : ℝ) : ℝ :=
  2 * Real.exp (-u * Real.cos φ) *
    ∫ s in Ioi (0 : ℝ), Real.exp (-u * Real.cosh s) * windingKernel (2 * Real.pi * k + φ) s

private theorem combine_two_inverse_errors (r C c l : ℝ) (hr : r ≠ 0) :
    C * c * (1 + l ^ 2) / r ^ 4 + C * c / r ^ 3 = C * c / r ^ 2 * (1 / r + (1 + l ^ 2) / r ^ 2) := by
  field_simp <;> ring

/-- All four uniform inequalities in (2.5)–(2.7) for the analytic kernel mass. -/
theorem bridgeKernelMass_uniform_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ (u φ k : ℝ), 0 < u → |φ| ≤ Real.pi → 2 ≤ |k| →
      let p := bridgeKernelMass u φ k
      let c := Real.exp (-u * Real.cos φ) * besselKZero u / (2 * Real.pi ^ 2)
      let l := logPlus (1 / u)
      |p - c / (k + φ / (2 * Real.pi)) ^ 2| ≤ C * c * (1 + l ^ 2) / k ^ 4 ∧
      |p - c / k ^ 2| ≤ C * c / k ^ 2 * (1 / |k| + (1 + l ^ 2) / k ^ 2) ∧
      p ≤ C * c / k ^ 2 ∧ c ≤ C * (1 + l) := by
  obtain ⟨Cw, hCw, hweight⟩ := besselKZero_weighted_bound
  let D : ℝ := 512
  let A := 4 * Real.pi ^ 2 * D * Cw / Real.pi ^ 4
  let B := 3 / (2 * Real.pi ^ 2)
  let C := A + 8 + 128 + B
  have hA : 0 < A := by dsimp [A, D]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u φ k hu hφ hk
  let θ := 2 * Real.pi * k + φ
  let a := φ / (2 * Real.pi)
  let l := logPlus (1 / u)
  let F (s : ℝ) := Real.exp (-u * Real.cosh s)
  let e := Real.exp (-u * Real.cos φ)
  let K := besselKZero u
  let c := e * K / (2 * Real.pi ^ 2)
  let p := bridgeKernelMass u φ k
  have hK : 0 ≤ K := besselKZero_nonneg u
  have he : 0 < e := Real.exp_pos _
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hpi := Real.pi_pos
  have hkabs : 0 < |k| := by linarith
  have hk0 : k ≠ 0 := abs_pos.1 hkabs
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk0
  have hk4 : 0 < k ^ 4 := by positivity
  have ha : |a| ≤ 1 / 2 := by
    dsimp [a]
    rw [abs_div, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    apply (div_le_iff₀ (show 0 < 2 * Real.pi by positivity)).2
    linarith only [hφ]
  have htri := abs_sub θ φ
  rw [show θ - φ = (2 * Real.pi) * k by dsimp [θ]; ring,
    abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)] at htri
  have h3 : 3 * Real.pi ≤ |θ| := by
    nlinarith only [htri, hφ, mul_nonneg hpi.le (sub_nonneg.mpr hk)]
  have hcut : Real.pi * |k| ≤ |θ| := by
    nlinarith only [htri, hφ, mul_nonneg hpi.le (show 0 ≤ |k| - 1 by linarith)]
  have hθ0 : θ ≠ 0 := abs_pos.1 (by linarith)
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ0
  have hθ4 : 0 < θ ^ 4 := by positivity
  have hθa : θ = 2 * Real.pi * (k + a) := by dsimp [θ, a]; field_simp <;> ring
  have ha0 : k + a ≠ 0 := by intro hz; apply hθ0; rw [hθa,hz,mul_zero]
  have hcut2 : Real.pi ^ 2 * k ^ 2 ≤ θ ^ 2 := by
    have hs : (Real.pi * |k|) ^ 2 ≤ |θ| ^ 2 := by gcongr
    simpa only [mul_pow, sq_abs] using hs
  have hcut4 : Real.pi ^ 4 * k ^ 4 ≤ θ ^ 4 := by
    have hs : (Real.pi ^ 2 * k ^ 2) ^ 2 ≤ (θ ^ 2) ^ 2 := by gcongr
    convert hs using 1 <;> ring
  have hF : IntegrableOn F (Ioi (0 : ℝ)) := integrableOn_besselKernel_of_weight hu
  have hFpos (s : ℝ) : 0 < F s := Real.exp_pos _
  have hI : IntegrableOn (fun s => F s * windingKernel θ s) (Ioi (0 : ℝ)) := by
    apply (hF.const_mul (32 / θ ^ 2)).mono'
    · have hm : Measurable (fun s => F s * windingKernel θ s) := by
        unfold F windingKernel
        fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards with s
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hFpos s), mul_comm (32 / θ ^ 2)]
      exact mul_le_mul_of_nonneg_left (windingKernel_bounds h3 s).1 (hFpos s).le
  have htailInt : (∫ s in Ioi (0 : ℝ), F s * windingKernel θ s) ≤ (32 / θ ^ 2) * K := by
    change _ ≤ (32 / θ ^ 2) * (∫ s in Ioi (0 : ℝ), F s)
    rw [← integral_const_mul]
    apply integral_mono_ae hI (hF.const_mul (32 / θ ^ 2))
    filter_upwards with s
    rw [mul_comm (32 / θ ^ 2)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (windingKernel_bounds h3 s).1) (hFpos s).le
  have htail : p ≤ 128 * c / k ^ 2 := by
    change 2 * e * (∫ s in Ioi (0 : ℝ), F s * windingKernel θ s) ≤ _
    calc
      _ ≤ 2 * e * (32 / θ ^ 2 * K) := mul_le_mul_of_nonneg_left htailInt (by positivity)
      _ = (128 * Real.pi ^ 2 * c) / θ ^ 2 := by dsimp [c]; field_simp <;> ring
      _ ≤ (128 * Real.pi ^ 2 * c) / (Real.pi ^ 2 * k ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hcut2
      _ = _ := by field_simp <;> ring
  have hsmall : |(∫ s in Ioi (0 : ℝ), F s * windingKernel θ s) - K / θ ^ 2| ≤
      D / θ ^ 4 * Cw * (1 + l ^ 2) * K := by
    have hwF : IntegrableOn (fun s => (1 + s ^ 2) * F s) (Ioi (0 : ℝ)) := integrableOn_weighted_besselKernel hu
    have hOff : IntegrableOn (fun s => F s / θ ^ 2) (Ioi (0 : ℝ)) := hF.div_const _
    change |(∫ s in Ioi (0 : ℝ), F s * windingKernel θ s) - (∫ s in Ioi (0 : ℝ), F s) / θ ^ 2| ≤ _
    rw [← integral_div, ← integral_sub hI hOff]
    calc
      _ ≤ ∫ s in Ioi (0 : ℝ), |F s * windingKernel θ s - F s / θ ^ 2| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioi (0 : ℝ), (D / θ ^ 4) * ((1 + s ^ 2) * F s) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun s => abs_nonneg _) (hwF.const_mul _)
        filter_upwards with s
        have heq : F s * windingKernel θ s - F s / θ ^ 2 = F s * (windingKernel θ s - 1 / θ ^ 2) := by ring
        rw [heq, abs_mul, abs_of_pos (hFpos s)]
        calc
          _ ≤ F s * (D * (1 + s ^ 2) / θ ^ 4) :=
            mul_le_mul_of_nonneg_left (windingKernel_bounds h3 s).2 (hFpos s).le
          _ = _ := by ring
      _ ≤ _ := by
        rw [integral_const_mul]
        calc
          _ ≤ D / θ ^ 4 * (Cw * (1 + l ^ 2) * K) :=
            mul_le_mul_of_nonneg_left (hweight u hu) (by dsimp [D]; positivity)
          _ = _ := by ring
  have hshift : |p - c / (k + a) ^ 2| ≤ A * c * (1 + l ^ 2) / k ^ 4 := by
    have heq : c / (k + a) ^ 2 = 2 * e * (K / θ ^ 2) := by rw [hθa]; dsimp [c]; field_simp <;> ring
    let I := ∫ s in Ioi (0 : ℝ), F s * windingKernel θ s
    change |2 * e * I - c / (k + a) ^ 2| ≤ _
    rw [heq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * e)]
    calc
      _ ≤ 2 * e * (D / θ ^ 4 * Cw * (1 + l ^ 2) * K) :=
        mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = (4 * Real.pi ^ 2 * D * Cw * c * (1 + l ^ 2)) / θ ^ 4 := by dsimp [c]; field_simp <;> ring
      _ ≤ (4 * Real.pi ^ 2 * D * Cw * c * (1 + l ^ 2)) / (Real.pi ^ 4 * k ^ 4) :=
        div_le_div_of_nonneg_left (by dsimp [D]; positivity) (by positivity) hcut4
      _ = _ := by dsimp [A]; ring
  have hfine : |c / (k + a) ^ 2 - c / k ^ 2| ≤ 8 * c / |k| ^ 3 := by
    have heq : c / (k + a) ^ 2 - c / k ^ 2 = c * (1 / (k + a) ^ 2 - 1 / k ^ 2) := by ring
    rw [heq, abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left (inverseSquare_halfShift_bound hk ha) hc).trans_eq (by ring)
  have hlo : 0 ≤ l := le_max_left _ _
  have hc_bound : c ≤ B * (1 + l) := by
    have hexp : e ≤ Real.exp u := by
      dsimp [e]
      apply Real.exp_le_exp.2
      nlinarith only [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos φ) hu.le]
    have hnum := (mul_le_mul_of_nonneg_right hexp hK).trans (exp_mul_besselKZero_le hu)
    calc
      c ≤ (3 + l) / (2 * Real.pi ^ 2) :=
        (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * Real.pi ^ 2)).2 hnum
      _ ≤ (3 * (1 + l)) / (2 * Real.pi ^ 2) := by gcongr; linarith only [hlo]
      _ = _ := by dsimp [B]; ring
  change |p - c / (k + a) ^ 2| ≤ C * c * (1 + l ^ 2) / k ^ 4 ∧
    |p - c / k ^ 2| ≤ C * c / k ^ 2 * (1 / |k| + (1 + l ^ 2) / k ^ 2) ∧
    p ≤ C * c / k ^ 2 ∧ c ≤ C * (1 + l)
  have hAC : A ≤ C := by dsimp [C]; linarith only [hB]
  have h8C : (8 : ℝ) ≤ C := by dsimp [C]; linarith only [hA,hB]
  have hBC : B ≤ C := by dsimp [C]; linarith only [hA]
  have h128C : (128 : ℝ) ≤ C := by dsimp [C]; linarith only [hA,hB]
  refine ⟨hshift.trans (by gcongr), ?_, htail.trans (by gcongr), hc_bound.trans (by gcongr)⟩
  calc
    _ ≤ |p - c / (k + a) ^ 2| + |c / (k + a) ^ 2 - c / k ^ 2| := abs_sub_le _ _ _
    _ ≤ A * c * (1 + l ^ 2) / k ^ 4 + 8 * c / |k| ^ 3 := add_le_add hshift hfine
    _ ≤ C * c * (1 + l ^ 2) / k ^ 4 + C * c / |k| ^ 3 := by gcongr
    _ = _ := by
      have hk_exp : k ^ 4 = |k| ^ 4 := by
        rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, ← sq_abs k]
        ring
      calc
        _ = C * c * (1 + l ^ 2) / |k| ^ 4 + C * c / |k| ^ 3 := by rw [hk_exp]
        _ = C * c / |k| ^ 2 * (1 / |k| + (1 + l ^ 2) / |k| ^ 2) :=
          combine_two_inverse_errors |k| C c l hkabs.ne'
        _ = _ := by rw [sq_abs k]

end BrownianWinding
