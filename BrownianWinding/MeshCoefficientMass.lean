import BrownianWinding.BridgeConfinementMass
import BrownianWinding.MeshCore

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- Equation (6.6) for a full unit-time mesh. -/
theorem meshCoefficient_massOutside_le {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {n : ℕ} (hn : 3 ≤ n) (κ : ℝ) (z : Vertices n)
    {η : ℝ} (hη : 0 ≤ η)
    (hExit : ∀ i : Fin (meshSize n),
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) :
    (∑ i : Fin (meshSize n), ∫ y in (confinementDisk κ z i)ᶜ,
      bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y) ≤ η / (2 * Real.pi) := by
  have hT : 0 < meshSize n := by
    have hp : 0 < n ^ 10 := pow_pos (by omega : 0 < n) _
    have hdiv : 0 < (n ^ 10 + 1) / 2 := by omega
    exact Nat.mul_pos (by decide) hdiv
  have hTr : (0 : ℝ) < (meshSize n : ℝ) := by exact_mod_cast hT
  have hstep : 0 < meshStep n := div_pos one_pos hTr
  have hs : (∑ _i : Fin (meshSize n), meshStep n) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, meshStep]
    exact mul_one_div_cancel hTr.ne'
  have hBound := sum_bridgeCoefficient_integral_outside_confinement_le hμ
    (Finset.univ : Finset (Fin (meshSize n))) (fun _ => meshStep n)
    (fun i => z i.castSucc) (fun i => z i.succ) (confinementDisk κ z) η
    (fun _ _ => hstep)
    (fun _ _ => Metric.isOpen_ball.measurableSet)
    (fun i _ => by
      change (meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ).toReal ≤ η
      simpa only [ENNReal.toReal_ofReal hη] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hExit i))
  rwa [hs, one_mul] at hBound

#print axioms meshCoefficient_massOutside_le

end BrownianWinding
