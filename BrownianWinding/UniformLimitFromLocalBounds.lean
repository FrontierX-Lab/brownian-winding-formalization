import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

namespace BrownianWinding

open Filter
open scoped Topology

/-- Summable uniform distances between successive approximants give uniform
convergence. Vanishing local oscillations of the approximants make the limit
continuous, even when the approximants themselves have jumps. -/
theorem exists_continuous_tendstoUniformly_of_local_bounds {X : Type*}
    [TopologicalSpace X] (f : ℕ → X → ℝ) (r : ℕ → ℝ) (hr : Summable r)
    (hStep : ∀ᶠ n in atTop, ∀ t, dist (f n t) (f (n + 1) t) ≤ r n)
    (hLocal : ∀ t, ∀ᶠ n in atTop, ∀ᶠ s in 𝓝 t, dist (f n s) (f n t) ≤ r n) :
    ∃ u : X → ℝ, Continuous u ∧ TendstoUniformly f u atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hStep
  have hShift (n : ℕ) (hn : N ≤ n) (t : X) (k : ℕ) :
      dist (f (k + n) t) (f (k.succ + n) t) ≤ r (k + n) := by
    rw [show k.succ + n = k + n + 1 by omega]
    exact hN (k + n) (by omega) t
  have hCauchy (t : X) : CauchySeq (fun k => f (k + N) t) :=
    cauchySeq_of_dist_le_of_summable (fun k => r (k + N)) (hShift N le_rfl t)
      ((summable_nat_add_iff N).2 hr)
  choose u hu using fun t : X => cauchySeq_tendsto_of_complete (hCauchy t)
  have hu' (t : X) : Tendsto (fun n => f n t) atTop (𝓝 (u t)) :=
    (tendsto_add_atTop_iff_nat (f := fun n => f n t) N).1 (hu t)
  have hTail (n : ℕ) (hn : N ≤ n) (t : X) :
      dist (f n t) (u t) ≤ ∑' k, r (k + n) := by
    have hLim : Tendsto (fun k => f (k + n) t) atTop (𝓝 (u t)) :=
      (hu' t).comp (tendsto_add_atTop_nat n)
    simpa only [zero_add] using
      dist_le_tsum_of_dist_le_of_tendsto₀ (fun k => r (k + n)) (hShift n hn t)
        ((summable_nat_add_iff n).2 hr) hLim
  have hUniform : TendstoUniformly f u atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    have hSmall : ∀ᶠ n in atTop, ∑' k, r (k + n) < ε :=
      (tendsto_sum_nat_add r).eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop N, hSmall] with n hn hnSmall
    intro t
    rw [dist_comm]
    exact (hTail n hn t).trans_lt hnSmall
  refine ⟨u, continuous_iff_continuousAt.2 ?_, hUniform⟩
  intro t
  refine Metric.continuousAt_iff'.2 fun ε hε => ?_
  have hε₃ : 0 < ε / 3 := by linarith
  have hClose := Metric.tendstoUniformly_iff.1 hUniform (ε / 3) hε₃
  have hSmall : ∀ᶠ n in atTop, r n < ε / 3 :=
    hr.tendsto_atTop_zero.eventually (gt_mem_nhds hε₃)
  obtain ⟨n, hnClose, hnSmall, hnLocal⟩ := (hClose.and (hSmall.and (hLocal t))).exists
  filter_upwards [hnLocal] with s hs
  have hRight : dist (f n t) (u t) < ε / 3 := by
    rw [dist_comm]
    exact hnClose t
  linarith only [dist_triangle (u s) (f n s) (u t),
    dist_triangle (f n s) (f n t) (u t), hnClose s, hRight, hs, hnSmall]

#print axioms exists_continuous_tendstoUniformly_of_local_bounds

end BrownianWinding
