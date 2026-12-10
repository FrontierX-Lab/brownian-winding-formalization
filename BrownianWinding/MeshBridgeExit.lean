import BrownianWinding.BridgeExit
import BrownianWinding.External.WienerSupremum

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

theorem wiener_sup_tail (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {a : ℝ} (ha : 0 ≤ a) :
    μ {w | a ≤ ‖w‖} ≤ ENNReal.ofReal (4 * Real.exp (-a ^ 2 / 8)) := by
  let reEvent : Set PlanarPath := {w | ∃ t : unitInterval, a / 2 ≤ |(w t).re|}
  let imEvent : Set PlanarPath := {w | ∃ t : unitInterval, a / 2 ≤ |(w t).im|}
  have hin : {w : PlanarPath | a ≤ ‖w‖} ⊆ reEvent ∪ imEvent := by
    intro w hw
    change a ≤ ‖w‖ at hw
    obtain ⟨t, ht⟩ : ∃ t, a ≤ ‖w t‖ := by
      by_contra hn
      exact (not_lt_of_ge hw) ((ContinuousMap.norm_lt_iff_of_nonempty w).2
        fun t => lt_of_not_ge fun ht => hn ⟨t, ht⟩)
    by_cases hr : a / 2 ≤ |(w t).re|
    · exact Or.inl ⟨t, hr⟩
    · exact Or.inr ⟨t, by linarith [Complex.norm_le_abs_re_add_abs_im (w t)]⟩
  have hR : μ reEvent ≤ ENNReal.ofReal (2 * Real.exp (-(a / 2) ^ 2 / 2)) := by
    simpa only [reEvent, Bool.false_eq_true, ite_false] using
      External.wiener_coordinate_sup_tail μ hμ false (by positivity : 0 ≤ a / 2)
  have hI : μ imEvent ≤ ENNReal.ofReal (2 * Real.exp (-(a / 2) ^ 2 / 2)) := by
    simpa only [imEvent, ite_true] using
      External.wiener_coordinate_sup_tail μ hμ true (by positivity : 0 ≤ a / 2)
  refine (measure_mono hin).trans ((measure_union_le _ _).trans
    ((add_le_add hR hI).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [show -(a / 2) ^ 2 / 2 = -a ^ 2 / 8 by ring]
  ring

/-- The uniform short-bridge confinement estimate (6.1). -/
theorem meshBridgeExit (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∃ C > 0, ∀ {n : ℕ}, 3 ≤ n → ∀ {κ : ℝ}, 0 < κ → ∀ {B : ℝ} {z : Vertices n},
      GoodMesh κ B z → ∀ i : Fin (meshSize n),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤
          ENNReal.ofReal (C * Real.exp (-(meshRange κ n) ^ 2 / C)) := by
  refine ⟨128, by norm_num, ?_⟩
  intro n hn κ hκ B z hz i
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

end BrownianWinding
