import BrownianWinding.GluedAngular
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Set

/-- An entire path confined to an open disk has chord-closed index zero
about each point outside that disk. Rotate by the center-to-point vector
so that a continuous logarithm uses the right half-plane. -/
theorem chordClosedIndex_eq_zero_of_staysIn_ball {w : PlanarPath} {c y : ℂ} {r : ℝ}
    (hw : ∀ t, w t ∈ Metric.ball c r) (hy : y ∉ Metric.ball c r) :
    chordClosedIndex w y = 0 := by
  let d := c - y
  have hy' : r ≤ ‖d‖ := by
    change ¬dist y c < r at hy
    simpa only [d, ← dist_eq_norm, dist_comm c y] using le_of_not_gt hy
  have hw' (t : unitInterval) : ‖w t - c‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hw t
  have hd0 : 0 < ‖d‖ := ((norm_nonneg (w 0 - c)).trans_lt (hw' 0)).trans_le hy'
  have hd : d ≠ 0 := norm_pos_iff.mp hd0
  have hoff : y ∉ pathTrace w := by
    rintro ⟨t, ht⟩
    exact hy (ht ▸ hw t)
  let g (t : unitInterval) := (w t - y) / d
  have hg_cont : Continuous g := (w.continuous.sub continuous_const).div_const _
  have hg_re (t : unitInterval) : 0 < (g t).re := by
    let e := (w t - c) / d
    have hsmall : ‖e‖ < 1 := by
      dsimp [e]
      rw [norm_div, div_lt_one hd0]
      exact (hw' t).trans_le hy'
    have hg_eq : g t = 1 + e := by
      dsimp [g, e]
      field_simp [hd] <;> simp [d] <;> ring
    have he_re := (Complex.abs_re_le_norm e).trans_lt hsmall
    rw [hg_eq, Complex.add_re, Complex.one_re]
    linarith [(abs_lt.mp he_re).1]
  have hg_nonzero (t : unitInterval) : g t ≠ 0 := by
    intro hzero
    have hh := hg_re t
    rw [hzero, Complex.zero_re] at hh
    exact (lt_irrefl 0) hh
  have hcont : Continuous (fun t => Complex.log (g t)) := by
    apply continuous_iff_continuousAt.2
    intro t
    exact ((Complex.differentiableAt_log (Complex.mem_slitPlane_iff.2
      (Or.inl (hg_re t)))).continuousAt).comp hg_cont.continuousAt
  let L : PlanarPath := ⟨fun t => Complex.log (g t) + Complex.log d, hcont.add continuous_const⟩
  have hexp (t : unitInterval) : Complex.exp (L t) = w t - y := by
    change Complex.exp (Complex.log (g t) + Complex.log d) = w t - y
    rw [Complex.exp_add, Complex.exp_log (hg_nonzero t), Complex.exp_log hd]
    exact div_mul_cancel₀ _ hd
  have hL := angularIncrement_eq_of_log_lift w y hoff L hexp
  have hArg (t : unitInterval) : |Complex.arg (g t)| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hg_re t))
  have htheta : -Real.pi < angularIncrement w y ∧ angularIncrement w y < Real.pi := by
    rw [hL, Complex.sub_im]
    change -Real.pi < (Complex.log (g 1) + Complex.log d).im - (Complex.log (g 0) + Complex.log d).im ∧ _
    simp only [L, ContinuousMap.coe_mk, Complex.add_im, Complex.log_im]
    constructor <;> linarith only [(abs_lt.mp (hArg 0)).1, (abs_lt.mp (hArg 0)).2,
      (abs_lt.mp (hArg 1)).1, (abs_lt.mp (hArg 1)).2]
  have hphase := angularIncrement_eq_arg_add_index w y hoff
  have hArglo := Complex.neg_pi_lt_arg ((w 1 - y) / (w 0 - y))
  have hArghi := Complex.arg_le_pi ((w 1 - y) / (w 0 - y))
  have hπ : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  by_contra hnz
  have hcases : chordClosedIndex w y ≤ -1 ∨ 1 ≤ chordClosedIndex w y := by omega
  rcases hcases with hk | hk
  · have hk' : (chordClosedIndex w y : ℝ) ≤ -1 := by exact_mod_cast hk
    have hturn := mul_le_mul_of_nonneg_right hk' hπ
    linarith only [hphase, htheta.1, hArghi, hturn]
  · have hk' : (1 : ℝ) ≤ (chordClosedIndex w y : ℝ) := by exact_mod_cast hk
    have hturn := mul_le_mul_of_nonneg_right hk' hπ
    linarith only [hphase, htheta.2, hArglo, hturn]

open Classical in
/-- Only bridges whose confinement disk contains the observation point can
contribute a nonzero term in the sum of bridge indices. -/
theorem sum_bridgeIndices_eq_active_sum {n : ℕ} {κ : ℝ} (z : Vertices n)
    (w : Fin (meshSize n) → PlanarPath)
    (hConfined : ∀ i, w i ∈ staysIn (confinementDisk κ z i)) (y : ℂ) :
    (∑ i : Fin (meshSize n), chordClosedIndex (w i) y) =
      ∑ i : Fin (meshSize n), if y ∈ confinementDisk κ z i then chordClosedIndex (w i) y else 0 := by
  classical
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hy : y ∈ confinementDisk κ z i
  · simp [hy]
  · rw [if_neg hy]
    exact chordClosedIndex_eq_zero_of_staysIn_ball (hConfined i) hy

end BrownianWinding

#print axioms BrownianWinding.chordClosedIndex_eq_zero_of_staysIn_ball
#print axioms BrownianWinding.sum_bridgeIndices_eq_active_sum
