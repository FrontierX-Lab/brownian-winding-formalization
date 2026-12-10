import BrownianWinding.Paths
import Mathlib.Analysis.Complex.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Set

/-- The continuous straight path between the two endpoints. -/
noncomputable def affineChordPath (x z : ℂ) : PlanarPath :=
  ⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • z, by fun_prop⟩

@[simp] theorem affineChordPath_zero (x z : ℂ) : affineChordPath x z 0 = x := by
  simp [affineChordPath]

@[simp] theorem affineChordPath_one (x z : ℂ) : affineChordPath x z 1 = z := by
  simp [affineChordPath]

/-- The argument change of a straight chord avoiding the observation point
is the principal argument of the endpoint ratio. -/
theorem angularIncrement_affineChordPath (x z y : ℂ)
    (hy : y ∉ pathTrace (affineChordPath x z)) :
    angularIncrement (affineChordPath x z) y = Complex.arg ((z - y) / (x - y)) := by
  let w := affineChordPath x z
  have hne (t : unitInterval) : w t - y ≠ 0 := sub_ne_zero.mpr fun ht => hy ⟨t, ht⟩
  have ha : x - y ≠ 0 := by simpa [w] using hne 0
  let ρ := (z - y) / (x - y)
  let q (t : unitInterval) := (w t - y) / (x - y)
  have hqzero : q 0 = 1 := by dsimp [q, w]; simp [ha]
  have hqone : q 1 = ρ := by dsimp [q, ρ, w]; simp
  have hq_eq (t : unitInterval) : q t = (1 - (t : ℝ)) • (1 : ℂ) + (t : ℝ) • ρ := by
    dsimp only [q, w, ρ, affineChordPath, ContinuousMap.coe_mk]
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [ha]
    ring
  have hρ : ρ ∈ Complex.slitPlane := by
    by_contra! hbad
    rw [Complex.mem_slitPlane_iff] at hbad
    have hre : ρ.re ≤ 0 := le_of_not_gt (fun hr => hbad (Or.inl hr))
    have him : ρ.im = 0 := not_ne_iff.mp (fun hi => hbad (Or.inr hi))
    let d := 1 - ρ.re
    have hd : 0 < d := by dsimp [d]; linarith
    have hd₁ : 1 ≤ d := by dsimp [d]; linarith
    let t : unitInterval := ⟨1 / d, ⟨by positivity, (div_le_one hd).2 hd₁⟩⟩
    have hqt : q t = 0 := by
      rw [hq_eq]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_one, zero_mul, sub_zero, Complex.zero_re]
        change 1 - 1 / d + 1 / d * ρ.re = 0
        field_simp [hd.ne']
        dsimp [d]
        ring
      · simp [Complex.real_smul, Complex.mul_im, him]
    exact (div_ne_zero (hne t) ha) hqt
  have hqc : Continuous q := (w.continuous.sub continuous_const).div_const _
  have hqSlit (t : unitInterval) : q t ∈ Complex.slitPlane := by
    rw [hq_eq]
    exact Complex.starConvex_one_slitPlane hρ (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
  have hLog : Continuous (fun t => Complex.log (q t)) := hqc.clog hqSlit
  let L : PlanarPath := ⟨fun t => Complex.log (q t) + Complex.log (x - y),
    hLog.add continuous_const⟩
  have hL : L = logLift w y hy := by
    unfold logLift
    apply (Complex.isCoveringMap_exp.eq_liftPath_iff' _).2
    constructor
    · funext t
      apply Subtype.ext
      change Complex.exp (Complex.log (q t) + Complex.log (x - y)) = w t - y
      rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hne t) ha), Complex.exp_log ha]
      exact div_mul_cancel₀ _ ha
    · change Complex.log (q 0) + Complex.log (x - y) = Complex.log (w 0 - y)
      simp [hqzero, w]
  change angularIncrement w y = Complex.arg ρ
  rw [angularIncrement, dif_pos hy, ← hL]
  change ((Complex.log (q 1) + Complex.log (x - y)) -
    (Complex.log (q 0) + Complex.log (x - y))).im = Complex.arg ρ
  rw [hqzero, hqone, Complex.log_one, zero_add, add_sub_cancel_right, Complex.log_im]

#print axioms angularIncrement_affineChordPath

end BrownianWinding
