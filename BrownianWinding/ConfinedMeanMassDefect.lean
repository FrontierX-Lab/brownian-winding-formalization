import BrownianWinding.MeshCoefficientMass
import BrownianWinding.MeshMassGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- The full collection of unit-mesh bridge coefficients integrates to `1 / (2π)`. -/
theorem meshCoefficient_mass_total {n : ℕ} (hn : 0 < n) (z : Vertices n) :
    (∑ i : Fin (meshSize n), ∫ y : ℂ, bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y) =
      1 / (2 * Real.pi) := by
  have hSize : 0 < (meshSize n : ℝ) := by exact_mod_cast meshSize_pos hn
  have hstep : 0 < meshStep n := div_pos one_pos hSize
  calc
    _ = ∑ _ : Fin (meshSize n), meshStep n / (2 * Real.pi) :=
      Finset.sum_congr rfl (fun i _ => integral_bridgeCoefficient hstep _ _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_div_assoc, meshStep, mul_one_div_cancel hSize.ne']

/-- Exact mass split into active coefficients and the coefficients outside their own disks. -/
theorem activeCoefficient_mass_add_outside {n : ℕ} (hn : 0 < n) (κ : ℝ) (z : Vertices n) :
    (∫ y : ℂ, activeCoefficient κ z y) +
      (∑ i : Fin (meshSize n), ∫ y in (confinementDisk κ z i)ᶜ,
        bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y) = 1 / (2 * Real.pi) := by
  classical
  let c (i : Fin (meshSize n)) := bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ)
  let g (i : Fin (meshSize n)) := (confinementDisk κ z i).indicator (c i)
  have hSize : 0 < (meshSize n : ℝ) := by exact_mod_cast meshSize_pos hn
  have hstep : 0 < meshStep n := div_pos one_pos hSize
  have hc (i : Fin (meshSize n)) : Integrable (c i) := integrable_bridgeCoefficient hstep _ _
  have hDisk (i : Fin (meshSize n)) : MeasurableSet (confinementDisk κ z i) :=
    Metric.isOpen_ball.measurableSet
  have hg (i : Fin (meshSize n)) : Integrable (g i) := (hc i).indicator (hDisk i)
  have hf : activeCoefficient κ z = (fun y => ∑ i : Fin (meshSize n), g i y) := by
    funext y
    simp only [activeCoefficient, g, c, Set.indicator]
  rw [hf, integral_finsetSum _ (fun i _ => hg i), ← Finset.sum_add_distrib]
  calc
    _ = ∑ i : Fin (meshSize n), ∫ y : ℂ, c i y := by
      apply Finset.sum_congr rfl
      intro i _
      change (∫ y : ℂ, (confinementDisk κ z i).indicator (c i) y) +
        (∫ y in (confinementDisk κ z i)ᶜ, c i y) = _
      rw [integral_indicator (hDisk i), integral_add_compl (hDisk i) (hc i)]
    _ = 1 / (2 * Real.pi) := meshCoefficient_mass_total hn z

/-- The normalized loss of the leading coefficient is at most the bridge exit
error plus the coefficient mass of the exceptional tube. -/
theorem confinedCoefficient_normalized_mass_defect :
    ∃ D > 0, ∀ {μ : Measure PlanarPath}, IsPlanarWienerLaw μ →
      ∀ {n : ℕ}, 3 ≤ n → ∀ (κ : ℝ) (z : Vertices n) {η : ℝ}, 0 ≤ η →
      (∀ i : Fin (meshSize n),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) →
      let α := (volume (polygonTube z)).toReal
      |2 * Real.pi * (∫ y in (polygonTube z)ᶜ, activeCoefficient κ z y) - 1| ≤
        η + 2 * Real.pi * D * ((meshSize n : ℝ) * α *
          (1 + logPlus (Real.pi * meshStep n / α))) := by
  obtain ⟨D, hD, hSmall⟩ := bridgeCoefficient_small_set_bound
  refine ⟨D, hD, ?_⟩
  intro μ hμ n hn κ z η hη hExit α
  classical
  have hn₀ : 0 < n := by omega
  let T := polygonTube z
  let A := activeCoefficient κ z
  let c (i : Fin (meshSize n)) := bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ)
  let O := ∑ i : Fin (meshSize n), ∫ y in (confinementDisk κ z i)ᶜ, c i y
  have hSize : 0 < (meshSize n : ℝ) := by exact_mod_cast meshSize_pos hn₀
  have hstep : 0 < meshStep n := div_pos one_pos hSize
  have hT : MeasurableSet T := measurableSet_polygonTube z
  have hA : Integrable A := (integral_activeCoefficient_le hn₀ κ z).1
  have hC (i : Fin (meshSize n)) : Integrable (c i) := integrable_bridgeCoefficient hstep _ _
  have hPoint (y : ℂ) : 0 ≤ A y ∧ A y ≤ ∑ i, c i y := by
    unfold A activeCoefficient
    constructor
    · apply Finset.sum_nonneg
      intro i _
      split_ifs
      · exact bridgeCoefficient_nonneg _ _ _ _
      · exact le_rfl
    · apply Finset.sum_le_sum
      intro i _
      split_ifs
      · exact le_rfl
      · exact bridgeCoefficient_nonneg _ _ _ _
  have hTube₀ : 0 ≤ ∫ y in T, A y := integral_nonneg fun y => (hPoint y).1
  have hOut₀ : 0 ≤ O := by
    unfold O
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun y => bridgeCoefficient_nonneg _ _ _ _
  have hOut : O ≤ η / (2 * Real.pi) := meshCoefficient_massOutside_le hμ hn κ z hη hExit
  have hTube : (∫ y in T, A y) ≤ D * ((meshSize n : ℝ) * α *
      (1 + logPlus (Real.pi * meshStep n / α))) := by
    refine (integral_mono hA.integrableOn (integrable_finsetSum _ (fun i _ => hC i)).integrableOn
      (fun y => (hPoint y).2)).trans ?_
    convert hSmall (meshStep n) (meshSize n) (fun i => z i.castSucc) (fun i => z i.succ)
      T hstep hT (volume_polygonTube_ne_top z) using 1 <;> ring
  have hMass := activeCoefficient_mass_add_outside hn₀ κ z
  change (∫ y : ℂ, A y) + O = _ at hMass
  have hSplit : (∫ y in T, A y) + (∫ y in Tᶜ, A y) + O = 1 / (2 * Real.pi) := by
    rwa [integral_add_compl hT hA]
  have hScaled := congrArg (fun a : ℝ => 2 * Real.pi * a) hSplit
  have hπ : 0 < 2 * Real.pi := by positivity
  rw [mul_one_div_cancel hπ.ne'] at hScaled
  change |2 * Real.pi * (∫ y in Tᶜ, A y) - 1| ≤ _
  rw [show 2 * Real.pi * (∫ y in Tᶜ, A y) - 1 =
    -(2 * Real.pi * ((∫ y in T, A y) + O)) by nlinarith only [hScaled], abs_neg,
    abs_of_nonneg (mul_nonneg hπ.le (add_nonneg hTube₀ hOut₀))]
  have hOutScaled : 2 * Real.pi * O ≤ η :=
    (mul_le_mul_of_nonneg_left hOut hπ.le).trans_eq (by field_simp [hπ.ne'])
  rw [mul_add, add_comm]
  exact add_le_add hOutScaled ((mul_le_mul_of_nonneg_left hTube hπ.le).trans_eq (by ring))

end BrownianWinding
