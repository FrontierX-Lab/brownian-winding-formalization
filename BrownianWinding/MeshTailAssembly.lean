import BrownianWinding.MeshTailScales
import BrownianWinding.MeshTailTransfer

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- Assemble (7.2) from good-event and conditional-mean bounds at the same
range parameter and the uniform short-bridge exit estimate with constant 128. -/
theorem singleLevelTail_of_joint_mesh_estimates (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ)
    (hMesh : ∀ (c : Convention) (loop : Bool) (β : ℝ), 0 < β →
      ∃ κ K M : ℝ, 128 * (β + 15) ≤ κ ∧ 0 < K ∧ 0 < M ∧
      ∀ k : ℤ, 3 ≤ k.natAbs →
        ∃ B : ℝ, ∃ E : Set (Vertices k.natAbs), MeasurableSet E ∧
          (if loop then bridgeLaw μ 1 0 0 else μ)
            ((fun w => meshVertices w k.natAbs) ⁻¹' E)ᶜ ≤
              ENNReal.ofReal (K * (k.natAbs : ℝ) ^ (-β)) ∧
          (∀ z ∈ E, GoodMesh κ B z) ∧
          (∀ z ∈ E, |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k - 1| ≤
            M * sectorRate k.natAbs))
    (hExit : ∀ {n : ℕ}, 3 ≤ n → ∀ {κ : ℝ}, 0 < κ → ∀ {B : ℝ} {z : Vertices n},
      GoodMesh κ B z → ∀ i : Fin (meshSize n),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤
          ENNReal.ofReal (128 * Real.exp (-(meshRange κ n) ^ 2 / 128))) :
    ∀ (c : Convention) (loop : Bool) (β : ℝ), 0 < β → ∃ C > 0, ∀ n : ℤ,
      3 ≤ n.natAbs →
      let P := if loop then bridgeLaw μ 1 0 0 else μ
      P {w | C * sectorRate n.natAbs < |areaError c 1 n w|} ≤
        ENNReal.ofReal (C * (n.natAbs : ℝ) ^ (-β) +
          2 * Real.exp (-(n.natAbs : ℝ) ^ 4 * (Real.log n.natAbs) ^ 24 / C)) := by
  intro c loop β hβ
  obtain ⟨κ, K, M, hκ, hK, hM, hMesh⟩ := hMesh c loop β hβ
  have hκ₀ : 0 < κ := by linarith
  let D : ℝ := 2 * Real.pi ^ 4 * κ ^ 2
  let C : ℝ := M + 1 + K + 128 + D
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro k hk P
  obtain ⟨B, E, hE, hBad, hGood, hMean⟩ := hMesh k hk
  let n := k.natAbs
  let x : ℝ := n
  let b := sectorRate n
  let η := 128 * Real.exp (-(meshRange κ n) ^ 2 / 128)
  have hx : 1 < x := by
    change (1 : ℝ) < (k.natAbs : ℝ)
    exact_mod_cast (show 1 < n by omega)
  have hLog := Real.log_pos hx
  have hb : 0 < b := by
    change 0 < Real.log x ^ 13 / x
    positivity
  have ⟨hη, hη₁, hSum⟩ := meshExitScale hβ hκ hk
  change (meshSize n : ℝ) * η ≤ 128 * x ^ (-β) at hSum
  have hTransfer := singleLevelTail_of_good_event μ hμ loop hk c hκ₀ E hE hGood
    (b := M * b) (a := b) (η := η) (mul_nonneg hM.le hb.le) hb hη hη₁ hMean
    (fun z hz i => hExit hk hκ₀ (hGood z hz) i)
  let A : ℝ := x ^ 4 * (Real.log x) ^ 24
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hScale := meshConcentrationScale hκ₀ hk
  have hCD : D ≤ C := by dsimp [C]; linarith
  have hLogExp :
      -(b ^ 2 * (meshSize n : ℝ)) /
          (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * (meshRange κ n) ^ 4) ≤ -A / C := by
    calc
      _ = -(b ^ 2 * (meshSize n : ℝ) /
          (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * (meshRange κ n) ^ 4)) := by rw [neg_div]
      _ ≤ -(A / D) := neg_le_neg hScale
      _ ≤ -A / C := by rw [neg_div]; exact neg_le_neg (div_le_div_of_nonneg_left hA hD hCD)
  have hEvent : {w | C * sectorRate n < |areaError c 1 k w|} ⊆
      {w | M * b + b < |areaError c 1 k w|} := by
    intro w hw
    have hStep : M * b + b ≤ C * b := by
      rw [← add_one_mul]
      apply mul_le_mul_of_nonneg_right _ hb.le
      dsimp [C]
      linarith
    exact hStep.trans_lt hw
  have hExp : Real.exp (-(b ^ 2 * (meshSize n : ℝ)) /
        (2 * Real.pi ^ 4 * (k : ℝ) ^ 4 * (meshRange κ n) ^ 4)) ≤ Real.exp (-A / C) :=
    Real.exp_le_exp.mpr hLogExp
  have hPoly : K * x ^ (-β) + 128 * x ^ (-β) ≤ C * x ^ (-β) := by
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    dsimp [C]
    linarith
  have hExponent : -(k.natAbs : ℝ) ^ 4 * (Real.log k.natAbs) ^ 24 / C = -A / C := by
    dsimp [A, x, n]
    ring
  refine (measure_mono hEvent).trans (hTransfer.trans ?_)
  refine (add_le_add hBad le_rfl).trans ?_
  rw [hExponent]
  rw [← ENNReal.ofReal_add (by positivity : 0 ≤ K * x ^ (-β)) (by dsimp [η]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  linarith only [hSum, hExp, hPoly]

end BrownianWinding
