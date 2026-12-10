import BrownianWinding.AffineChord
import BrownianWinding.GluedAngular
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

namespace BrownianWinding

open Set
open scoped BigOperators

/-- A continuous path avoiding the observation point stays in a strict annulus. -/
theorem exists_annulus_of_not_mem_pathTrace (w : PlanarPath) {y : ℂ}
    (hy : y ∉ pathTrace w) :
    ∃ ε > 0, ∃ M > 0, ∀ t : unitInterval, ε < ‖w t - y‖ ∧ ‖w t - y‖ < M := by
  let r (t : unitInterval) : ℝ := ‖w t - y‖
  have hr : Continuous r := (w.continuous.sub continuous_const).norm
  obtain ⟨s, _, hs⟩ := isCompact_univ.exists_isMinOn univ_nonempty hr.continuousOn
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hr.continuousOn
  have hs₀ : 0 < r s := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => hy ⟨s, he⟩))
  have ht₀ : 0 ≤ r t := norm_nonneg _
  refine ⟨r s / 2, half_pos hs₀, r t + 1, by linarith only [ht₀], ?_⟩
  intro u
  exact ⟨(half_lt_self hs₀).trans_le (hs (mem_univ u)),
    (ht (mem_univ u)).trans_lt (lt_add_one (r t))⟩

/-- Nearby observations on a continuous logarithmic lift use the principal branch. -/
theorem exists_local_log_eq_lift_sub {w : PlanarPath} {y : ℂ} (L : PlanarPath)
    (hL : ∀ t, Complex.exp (L t) = w t - y) :
    ∃ δ > 0, ∀ {s t : unitInterval}, dist t s < δ →
      Complex.log ((w t - y) / (w s - y)) = L t - L s := by
  have hIm : Continuous (fun t : unitInterval => (L t).im) := Complex.continuous_im.comp L.continuous
  obtain ⟨δ, hδ, hLocal⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hIm) Real.pi Real.pi_pos
  refine ⟨δ, hδ, ?_⟩
  intro s t hst
  have hImBound : |(L t - L s).im| < Real.pi := by
    simpa only [Real.dist_eq, Complex.sub_im] using hLocal hst
  rw [← hL t, ← hL s, ← Complex.exp_sub]
  exact Complex.log_exp (abs_lt.mp hImBound).1 (abs_lt.mp hImBound).2.le

/-- Adjacent principal arguments telescope to the lift at every prefix of a fine grid. -/
theorem exists_principalArg_sum_eq_lift_sub_of_fine {w : PlanarPath} {y : ℂ} (L : PlanarPath)
    (hL : ∀ t, Complex.exp (L t) = w t - y) :
    ∃ δ > 0, ∀ (t : ℕ → unitInterval) (m : ℕ),
      (∀ j < m, dist (t (j + 1)) (t j) < δ) →
      (∑ j ∈ Finset.range m, Complex.arg ((w (t (j + 1)) - y) / (w (t j) - y))) =
        (L (t m) - L (t 0)).im := by
  obtain ⟨δ, hδ, hLocal⟩ := exists_local_log_eq_lift_sub L hL
  refine ⟨δ, hδ, ?_⟩
  intro t m hFine
  calc
    _ = ∑ j ∈ Finset.range m, ((L (t (j + 1))).im - (L (t j)).im) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [← Complex.log_im, hLocal (hFine j (Finset.mem_range.mp hj)), Complex.sub_im]
    _ = (L (t m) - L (t 0)).im := by
      rw [Finset.sum_range_sub (fun j => (L (t j)).im), Complex.sub_im]

/-- Short chords of an avoiding path also avoid the observation point. -/
theorem exists_affineChord_avoids_of_fine (w : PlanarPath) {y : ℂ} (hy : y ∉ pathTrace w) :
    ∃ δ > 0, ∀ {s t : unitInterval}, dist t s < δ →
      y ∉ pathTrace (affineChordPath (w s) (w t)) := by
  obtain ⟨ε, hε, _, _, hBound⟩ := exists_annulus_of_not_mem_pathTrace w hy
  obtain ⟨δ, hδ, hLocal⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous w.continuous) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s t hst
  rintro ⟨u, hu⟩
  have hSub : affineChordPath (w s) (w t) u - w s = (u : ℝ) • (w t - w s) := by
    change (1 - (u : ℝ)) • w s + (u : ℝ) • w t - w s = _
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hdist : ‖w s - y‖ ≤ ‖w t - w s‖ := by
    rw [norm_sub_rev (w s) y, ← hu, hSub, norm_smul, Real.norm_of_nonneg u.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) u.2.2
  have hClose : ‖w t - w s‖ < ε := by simpa only [dist_eq_norm] using hLocal hst
  exact (not_lt_of_ge (hdist.trans hClose.le)) (hBound s).1

/-- On fine chords the existing affine-chord angle agrees with the path lift. -/
theorem exists_affineChord_angle_eq_lift_sub_of_fine (w : PlanarPath) {y : ℂ}
    (hy : y ∉ pathTrace w) :
    ∃ δ > 0, ∀ {s t : unitInterval}, dist t s < δ →
      angularIncrement (affineChordPath (w s) (w t)) y =
        (logLift w y hy t - logLift w y hy s).im := by
  obtain ⟨δ₁, hδ₁, hLog⟩ := exists_local_log_eq_lift_sub (logLift w y hy) (exp_logLift w y hy)
  obtain ⟨δ₂, hδ₂, hChord⟩ := exists_affineChord_avoids_of_fine w hy
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  intro s t hst
  have hTrace := hChord (hst.trans_le (min_le_right δ₁ δ₂))
  rw [angularIncrement_affineChordPath (w s) (w t) y hTrace,
    ← Complex.log_im, hLog (hst.trans_le (min_le_left δ₁ δ₂))]

/-- The time `j / n` of the uniform partition, held at the last time past `n`. -/
noncomputable def unitTimeGrid (n j : ℕ) : unitInterval :=
  ⟨((min j n : ℕ) : ℝ) / n, ⟨by positivity,
    div_le_one_of_le₀ (by exact_mod_cast min_le_right j n) (by positivity)⟩⟩

@[simp] theorem unitTimeGrid_zero (n : ℕ) : unitTimeGrid n 0 = 0 := by
  apply Subtype.ext
  simp [unitTimeGrid]

theorem unitTimeGrid_last {n : ℕ} (hn : 0 < n) : unitTimeGrid n n = 1 := by
  apply Subtype.ext
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [unitTimeGrid, hn₀]

theorem dist_unitTimeGrid_succ {n j : ℕ} (hj : j < n) :
    dist (unitTimeGrid n (j + 1)) (unitTimeGrid n j) = 1 / (n : ℝ) := by
  change |((min (j + 1) n : ℕ) : ℝ) / n - ((min j n : ℕ) : ℝ) / n| = _
  rw [min_eq_left (Nat.succ_le_of_lt hj), min_eq_left hj.le, ← sub_div, Nat.cast_succ]
  rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]

/-- A sufficiently fine uniform grid has the correct lifted increment at any stopping index. -/
theorem exists_uniformGrid_stopped_principalArg_sum_eq_lift (w : PlanarPath) {y : ℂ}
    (hy : y ∉ pathTrace w) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ m ≤ n,
      (∑ j ∈ Finset.range m,
        Complex.arg ((w (unitTimeGrid n (j + 1)) - y) / (w (unitTimeGrid n j) - y))) =
        (logLift w y hy (unitTimeGrid n m) - logLift w y hy 0).im := by
  obtain ⟨δ, hδ, hFine⟩ := exists_principalArg_sum_eq_lift_sub_of_fine
    (logLift w y hy) (exp_logLift w y hy)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
  refine ⟨K + 1, Nat.succ_pos _, ?_⟩
  intro n hn m hm
  have hDen : (K : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hStep : 1 / (n : ℝ) < δ :=
    (one_div_le_one_div_of_le (by positivity : 0 < (K : ℝ) + 1) hDen).trans_lt hK
  have h := hFine (unitTimeGrid n) m
    (fun j hj => (dist_unitTimeGrid_succ (hj.trans_le hm)).trans_lt hStep)
  simpa only [unitTimeGrid_zero] using h

/-- Consequently full uniform sums eventually equal the continuous lifted angle. -/
theorem exists_uniformGrid_principalArg_sum_eq_angularIncrement (w : PlanarPath) {y : ℂ}
    (hy : y ∉ pathTrace w) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      (∑ j ∈ Finset.range n,
        Complex.arg ((w (unitTimeGrid n (j + 1)) - y) / (w (unitTimeGrid n j) - y))) =
        angularIncrement w y := by
  obtain ⟨N, hN, hFine⟩ := exists_uniformGrid_stopped_principalArg_sum_eq_lift w hy
  refine ⟨N, hN, ?_⟩
  intro n hn
  rw [hFine n hn n le_rfl, unitTimeGrid_last (hN.trans_le hn),
    angularIncrement_eq_of_log_lift w y hy (logLift w y hy) (exp_logLift w y hy)]

/-- The first grid index outside the closed radial annulus, capped at the last vertex. -/
noncomputable def annularGridStop (w : PlanarPath) (y : ℂ) (ε M : ℝ) (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ j, j = n ∨ ¬ (ε ≤ ‖w (unitTimeGrid n j) - y‖ ∧
    ‖w (unitTimeGrid n j) - y‖ ≤ M) from ⟨n, Or.inl rfl⟩)

theorem annularGridStop_le (w : PlanarPath) (y : ℂ) (ε M : ℝ) (n : ℕ) :
    annularGridStop w y ε M n ≤ n := by
  classical
  unfold annularGridStop
  exact Nat.find_min' _ (Or.inl rfl)

theorem radius_mem_annulus_of_lt_annularGridStop (w : PlanarPath) (y : ℂ) (ε M : ℝ)
    {n j : ℕ} (hj : j < annularGridStop w y ε M n) :
    ε ≤ ‖w (unitTimeGrid n j) - y‖ ∧ ‖w (unitTimeGrid n j) - y‖ ≤ M := by
  classical
  unfold annularGridStop at hj
  by_contra hOutside
  exact (Nat.find_min _ hj) (Or.inr hOutside)

theorem annularGridStop_eq_last_or_exit (w : PlanarPath) (y : ℂ) (ε M : ℝ) (n : ℕ) :
    let τ := annularGridStop w y ε M n
    τ = n ∨ ¬ (ε ≤ ‖w (unitTimeGrid n τ) - y‖ ∧ ‖w (unitTimeGrid n τ) - y‖ ≤ M) := by
  classical
  unfold annularGridStop
  exact Nat.find_spec (show ∃ j : ℕ, j = n ∨ ¬ (ε ≤ ‖w (unitTimeGrid n j) - y‖ ∧
    ‖w (unitTimeGrid n j) - y‖ ≤ M) from ⟨n, Or.inl rfl⟩)

/-- The decision to advance a grid step depends only on the path at the grid prefix. -/
theorem lt_annularGridStop_iff (w : PlanarPath) (y : ℂ) (ε M : ℝ) (n j : ℕ) :
    j < annularGridStop w y ε M n ↔
      j < n ∧ ∀ i ≤ j, ε ≤ ‖w (unitTimeGrid n i) - y‖ ∧ ‖w (unitTimeGrid n i) - y‖ ≤ M := by
  constructor
  · intro hj
    exact ⟨hj.trans_le (annularGridStop_le w y ε M n), fun i hi =>
      radius_mem_annulus_of_lt_annularGridStop w y ε M (hi.trans_lt hj)⟩
  · rintro ⟨hj, hPrefix⟩
    by_contra! hStop
    rcases annularGridStop_eq_last_or_exit w y ε M n with hLast | hExit
    · exact (not_le_of_gt hj) (hLast ▸ hStop)
    · exact hExit (hPrefix _ hStop)

theorem annularGridStop_eq_last_of_forall_mem (w : PlanarPath) (y : ℂ) (ε M : ℝ) (n : ℕ)
    (hIn : ∀ t : unitInterval, ε ≤ ‖w t - y‖ ∧ ‖w t - y‖ ≤ M) :
    annularGridStop w y ε M n = n := by
  rcases annularGridStop_eq_last_or_exit w y ε M n with hEq | hExit
  · exact hEq
  · exact False.elim (hExit (hIn _))

/-- The annularly stopped grid computes the continuous lift at its stopping time. -/
theorem exists_annularGridStop_principalArg_sum_eq_lift (w : PlanarPath) {y : ℂ}
    (hy : y ∉ pathTrace w) (ε M : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      let τ := annularGridStop w y ε M n
      (∑ j ∈ Finset.range τ,
        Complex.arg ((w (unitTimeGrid n (j + 1)) - y) / (w (unitTimeGrid n j) - y))) =
        (logLift w y hy (unitTimeGrid n τ) - logLift w y hy 0).im := by
  obtain ⟨N, hN, hFine⟩ := exists_uniformGrid_stopped_principalArg_sum_eq_lift w hy
  exact ⟨N, hN, fun n hn => hFine n hn _ (annularGridStop_le w y ε M n)⟩

/-- The stopped observable has the terminal lifted angle on paths staying in the annulus. -/
theorem eventually_annularGridStop_angle_eq_angularIncrement (w : PlanarPath) {y : ℂ}
    (hy : y ∉ pathTrace w) (ε M : ℝ)
    (hIn : ∀ t : unitInterval, ε ≤ ‖w t - y‖ ∧ ‖w t - y‖ ≤ M) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑ j ∈ Finset.range (annularGridStop w y ε M n),
        Complex.arg ((w (unitTimeGrid n (j + 1)) - y) / (w (unitTimeGrid n j) - y))) =
        angularIncrement w y := by
  obtain ⟨N, _, hFine⟩ := exists_uniformGrid_principalArg_sum_eq_angularIncrement w hy
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  rw [annularGridStop_eq_last_of_forall_mem w y ε M n hIn]
  exact hFine n hn

end BrownianWinding

#print axioms BrownianWinding.exists_annulus_of_not_mem_pathTrace
#print axioms BrownianWinding.exists_local_log_eq_lift_sub
#print axioms BrownianWinding.exists_affineChord_avoids_of_fine
#print axioms BrownianWinding.exists_affineChord_angle_eq_lift_sub_of_fine
#print axioms BrownianWinding.exists_uniformGrid_stopped_principalArg_sum_eq_lift
#print axioms BrownianWinding.exists_uniformGrid_principalArg_sum_eq_angularIncrement
#print axioms BrownianWinding.radius_mem_annulus_of_lt_annularGridStop
#print axioms BrownianWinding.lt_annularGridStop_iff
#print axioms BrownianWinding.annularGridStop_eq_last_of_forall_mem
#print axioms BrownianWinding.exists_annularGridStop_principalArg_sum_eq_lift
#print axioms BrownianWinding.eventually_annularGridStop_angle_eq_angularIncrement
