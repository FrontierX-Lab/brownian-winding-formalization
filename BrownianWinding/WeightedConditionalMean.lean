import BrownianWinding.ConfinedMeanIntegrated
import BrownianWinding.ConfinedMeanMassDefect
import BrownianWinding.ConfinedConditionalMean
import BrownianWinding.WeightedMeshOccupationMean
import BrownianWinding.WeightedSectorFubini

namespace BrownianWinding

open scoped BoundedContinuousFunction

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- The actual conditional mean of the normalized weighted high sector under
the product of the confined short-bridge laws. -/
noncomputable def confinedWeightedMean {n : ℕ} (μ : Measure PlanarPath) (κ : ℝ)
    (z : Vertices n) (c : Convention) (k : ℤ) (f : ℂ →ᵇ ℝ) : ℝ :=
  ∫ w, (∫ y, f y ∂sectorMeasure c (glueMesh z w) k) ∂confinedProductLaw μ κ z

private theorem activeCoefficient_nonneg_le_full {n : ℕ} (κ : ℝ) (z : Vertices n) (y : ℂ) :
    0 ≤ activeCoefficient κ z y ∧ activeCoefficient κ z y ≤ fullMeshCoefficient z y := by
  classical
  unfold activeCoefficient fullMeshCoefficient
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

private theorem integral_full_sub_activeCoefficient {n : ℕ} (hn : 0 < n) (κ : ℝ)
    (z : Vertices n) :
    (∫ y : ℂ, (fullMeshCoefficient z y - activeCoefficient κ z y)) =
      ∑ i : Fin (meshSize n), ∫ y in (confinementDisk κ z i)ᶜ,
        bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y := by
  have hh : 0 < meshStep n := div_pos one_pos (by exact_mod_cast meshSize_pos hn)
  rw [integral_sub (integrable_fullMeshCoefficient hn z) (integral_activeCoefficient_le hn κ z).1]
  have hFull : (∫ y : ℂ, fullMeshCoefficient z y) = 1 / (2 * Real.pi) := by
    unfold fullMeshCoefficient
    rw [integral_finsetSum _ (fun i _ => integrable_bridgeCoefficient hh _ _)]
    exact meshCoefficient_mass_total hn z
  rw [hFull]
  linarith only [activeCoefficient_mass_add_outside hn κ z]

/-- Weighted form of the conditional comparison in §8. The constants are
uniform in the mesh, sign, convention, and bounded continuous test. -/
theorem confinedWeightedMean_close_to_expectedOccupation (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (B : ℝ) (hB : 0 < B) (κ : ℝ) (hκ : 2048 ≤ κ) :
    ∃ C > 0, ∃ N : ℕ, 3 ≤ N ∧
      ∀ (k : ℤ), N ≤ k.natAbs → ∀ z : Vertices k.natAbs, GoodMesh κ B z →
      ∀ c : Convention, ∀ f : ℂ →ᵇ ℝ,
        |confinedWeightedMean μ κ z c k f - meshExpectedOccupation μ z f| ≤
          ‖f‖ * (C * sectorRate k.natAbs) := by
  have hκ₀ : 0 < κ := by linarith
  obtain ⟨C, hC, N, hN, hPointwise⟩ := pointwiseConfinedSector μ hμ κ B hκ₀ hB
  obtain ⟨D, hD, hTube⟩ := meshTube_error_bounds B hB
  obtain ⟨E, hE, hSmall⟩ := bridgeCoefficient_small_set_bound
  let K := C + 2 * Real.pi ^ 2 * (128 * κ) + 2 * Real.pi * D +
    2 * Real.pi * (E * D) + 128
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, N, hN, ?_⟩
  intro k hk z hz c f
  let n := k.natAbs
  let b := sectorRate n
  let T := polygonTube z
  let α := (volume T).toReal
  let A := activeCoefficient κ z
  let F := fullMeshCoefficient z
  let q (y : ℂ) := (overlapCount κ z y : ℝ)
  let R := meshRange κ n
  let s := (k : ℝ) ^ 2
  let η := 128 * Real.exp (-R ^ 2 / 128)
  let ν (i : Fin (meshSize n)) := confinedBridgeLaw μ κ z i
  let P := Measure.pi ν
  let p (y : ℂ) := P.real {w | y ∈ sector c (glueMesh z w) k}
  have hn₃ : 3 ≤ n := hN.trans hk
  have hn₂ : 2 ≤ n := by omega
  have hn : 0 < n := by omega
  have hh : 0 < meshStep n := div_pos one_pos (by exact_mod_cast meshSize_pos hn)
  have hs : 0 < s := sq_pos_of_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have hb : 0 ≤ b := (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ)).trans (one_div_le_sectorRate hn₃)
  obtain ⟨hη₀, hη₁, hηRate, hηWeighted⟩ := confinedMean_exit_scale hκ hn₃
  have hExit (i : Fin (meshSize n)) :
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η :=
    meshBridgeExit_le_128 μ hμ hz i
  have hPos (i : Fin (meshSize n)) :
      meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0 :=
    confinement_mass_ne_zero μ hμ κ z i hη₁ (hExit i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => probability_confinedBridgeLaw μ hμ κ z i (hPos i)
  have hSupp : ∀ᵐ w ∂P, ∀ i, w i ∈ confinedBridgePaths κ z i :=
    ae_confinedProductLaw_mem_bridgePaths μ hμ κ z hPos
  have hRad : ∀ᵐ w ∂P, pathRadius (glueMesh z w) ≤ R + meshRadius κ n :=
    hSupp.mono (fun w hw => pathRadius_glueMesh_le_range_add_radius hn hz w hw)
  have hFubini : confinedWeightedMean μ κ z c k f = (2 * Real.pi * s) * ∫ y : ℂ, f y * p y :=
    integral_sectorMeasure_eq_integral_real_mem P (glueMesh z) (measurable_glueMesh z) c hn₂ hRad f
  have hp : Integrable p := integrable_sector_probability_of_ae_pathRadius_le P
    (glueMesh z) (measurable_glueMesh z) c hn₂ hRad
  have hActive := integral_activeCoefficient_le hn κ z
  have hOverlap := integral_overlapCount hn κ z
  have hFull := integrable_fullMeshCoefficient hn z
  have hA₀ (y : ℂ) : 0 ≤ A y := (activeCoefficient_nonneg_le_full κ z y).1
  have hAF (y : ℂ) : A y ≤ F y := (activeCoefficient_nonneg_le_full κ z y).2
  have hf (y : ℂ) : |f y| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y
  have hT : MeasurableSet T := measurableSet_polygonTube z
  have hTf : (volume : Measure ℂ) T ≠ ∞ := volume_polygonTube_ne_top z
  have hLocal (y : ℂ) (hy : y ∉ T) : |s * p y - A y| ≤ (C * b) * A y + s * η * q y := by
    have h := hPointwise k hk z hz η hη₀ hExit hPos y hy c
    change |p y - A y / s| ≤ (C * b) * A y / s + q y * η at h
    calc
      _ = |s * (p y - A y / s)| := by congr 1; field_simp [hs.ne'] <;> ring
      _ = s * |p y - A y / s| := by rw [abs_mul, abs_of_nonneg hs.le]
      _ ≤ s * ((C * b) * A y / s + q y * η) := mul_le_mul_of_nonneg_left h hs.le
      _ = _ := by field_simp [hs.ne'] <;> ring
  have hDensity := weighted_density_integral_error_le volume T hT hTf p A q f
    hp hActive.1 hOverlap.1 (fun _ => ENNReal.toReal_nonneg) (fun _ => measureReal_le_one)
    hA₀ (fun _ => Nat.cast_nonneg _) f.continuous.measurable (norm_nonneg f) hf
    hs.le (mul_nonneg hC.le hb) hη₀ hLocal
  have hDisk := weighted_coefficient_defect_le volume (∅ : Set ℂ) MeasurableSet.empty
    F A f hFull hActive.1 hA₀ hAF f.continuous.measurable (norm_nonneg f) hf
  simp only [compl_empty, Measure.restrict_univ, setIntegral_empty, add_zero] at hDisk
  have hDiskBound : |(∫ y : ℂ, f y * F y) - ∫ y : ℂ, f y * A y| ≤ ‖f‖ * (η / (2 * Real.pi)) := by
    refine hDisk.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
    change (∫ y : ℂ, (fullMeshCoefficient z y - activeCoefficient κ z y)) ≤ _
    rw [integral_full_sub_activeCoefficient hn κ z]
    exact meshCoefficient_massOutside_le hμ hn₃ κ z hη₀ hExit
  have hTubeMass : (∫ y in T, A y) ≤
      E * ((meshSize n : ℝ) * α * (1 + logPlus (Real.pi * meshStep n / α))) := by
    calc
      _ ≤ ∫ y in T, F y := integral_mono hActive.1.integrableOn hFull.integrableOn hAF
      _ ≤ E * (meshSize n : ℝ) * α * (1 + logPlus (Real.pi * meshStep n / α)) :=
        hSmall (meshStep n) (meshSize n) (fun i => z i.castSucc) (fun i => z i.succ) T hh hT hTf
      _ = _ := by ring
  obtain ⟨hα, hTubeRate⟩ := hTube k hn₃ κ z hz
  obtain ⟨hαRate, hTubeRate'⟩ := confinedTubeRates_le_sectorRate hn₃
  have hαBound : s * α ≤ D * b := hα.trans (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hαRate hD.le)
  have hTubeBound : (∫ y in T, A y) ≤ E * (D * b) :=
    hTubeMass.trans (mul_le_mul_of_nonneg_left
      (hTubeRate.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTubeRate' hD.le)) hE.le)
  have hsquare : s = (n : ℝ) ^ 2 := by
    dsimp only [s]
    rw [show (n : ℝ) = |(k : ℝ)| by simp only [n, Nat.cast_natAbs, Int.cast_abs], sq_abs]
  have hOverlapBound : s * η * (∫ y : ℂ, q y) ≤ Real.pi * ((128 * κ) * b) := by
    rw [show (∫ y : ℂ, q y) = Real.pi * R ^ 2 from hOverlap.2, hsquare]
    calc
      _ = Real.pi * ((n : ℝ) ^ 2 * R ^ 2 * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hηWeighted Real.pi_pos.le
  have hLeading : (C * b) * (∫ y : ℂ, A y) ≤ C * b / (2 * Real.pi) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hActive.2 (mul_nonneg hC.le hb)
  have hCompare :
      |s * (∫ y : ℂ, f y * p y) - ∫ y : ℂ, f y * F y| ≤
        ‖f‖ * (C * b / (2 * Real.pi) + Real.pi * ((128 * κ) * b) +
          D * b + E * (D * b) + 128 * b / (2 * Real.pi)) := by
    have hηDiv := div_le_div_of_nonneg_right hηRate (by positivity : 0 ≤ 2 * Real.pi)
    have hDensity' := hDensity.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add hLeading hOverlapBound) hαBound) hTubeBound) (norm_nonneg f))
    have hDisk' := hDiskBound.trans (mul_le_mul_of_nonneg_left hηDiv (norm_nonneg f))
    have hDiskRev : |(∫ y : ℂ, f y * A y) - ∫ y : ℂ, f y * F y| ≤
        ‖f‖ * (128 * b / (2 * Real.pi)) := by
      rw [abs_sub_comm]
      exact hDisk'
    refine (abs_sub_le _ (∫ y : ℂ, f y * A y) _).trans ?_
    exact (add_le_add hDensity' hDiskRev).trans_eq (by ring)
  rw [hFubini, meshExpectedOccupation_eq_fullMeshCoefficient μ hμ hn z f]
  rw [show 2 * Real.pi * s * (∫ y : ℂ, f y * p y) -
      2 * Real.pi * (∫ y : ℂ, f y * F y) =
      (2 * Real.pi) * (s * (∫ y : ℂ, f y * p y) - ∫ y : ℂ, f y * F y) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  exact (mul_le_mul_of_nonneg_left hCompare (by positivity)).trans_eq
    (by dsimp only [K]; field_simp [Real.pi_ne_zero] <;> ring)

/-- The mean estimate used before weighted bounded differences in §8. -/
theorem confinedWeightedMean_close_to_meshOccupationSum (μ : Measure PlanarPath)
    (hμ : IsPlanarWienerLaw μ) (B : ℝ) (hB : 0 < B) (κ : ℝ) (hκ : 2048 ≤ κ) :
    ∃ C > 0, ∃ N : ℕ, 3 ≤ N ∧
      ∀ (k : ℤ), N ≤ k.natAbs → ∀ z : Vertices k.natAbs, GoodMesh κ B z →
      ∀ c : Convention, ∀ (f : ℂ →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f →
        |confinedWeightedMean μ κ z c k f - meshOccupationSum f z| ≤
          ‖f‖ * (C * sectorRate k.natAbs) + (L : ℝ) * meshRadius κ k.natAbs := by
  obtain ⟨C, hC, N, hN, hMean⟩ :=
    confinedWeightedMean_close_to_expectedOccupation μ hμ B hB κ hκ
  refine ⟨C + 256, by positivity, N, hN, ?_⟩
  intro k hk z hz c f L hL
  have hn₃ : 3 ≤ k.natAbs := hN.trans hk
  let η := 128 * Real.exp (-(meshRange κ k.natAbs) ^ 2 / 128)
  obtain ⟨hη, _, hηBound, _⟩ := confinedMean_exit_scale hκ hn₃
  have hOcc := meshExpectedOccupation_close_to_meshOccupationSum μ hμ
    (show 0 < k.natAbs by omega) κ z f hL hη
    (fun i => meshBridgeExit_le_128 μ hμ hz i)
  have hScale : 0 ≤ 2 * ‖f‖ := mul_nonneg (by norm_num) (norm_nonneg f)
  have hOccRate : |meshExpectedOccupation μ z f - meshOccupationSum f z| ≤
      (L : ℝ) * meshRadius κ k.natAbs + 2 * ‖f‖ * (128 * sectorRate k.natAbs) :=
    hOcc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hηBound hScale))
  refine (abs_sub_le _ (meshExpectedOccupation μ z f) _).trans ?_
  exact (add_le_add (hMean k hk z hz c f) hOccRate).trans_eq (by ring)

/-- The disk term is absorbed at the same deterministic rate, with the
range parameter fixed across all levels. -/
theorem meshRadius_le_sqrt_rangeConstant_mul_sectorRate {κ : ℝ} (hκ : 0 ≤ κ)
    {n : ℕ} (hn : 3 ≤ n) : meshRadius κ n ≤ Real.sqrt κ * sectorRate n := by
  let x : ℝ := n
  let ℓ := Real.log x
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hℓ : 1 ≤ ℓ := log_three_le_nat_log hn
  have hℓ₀ : 0 ≤ ℓ := zero_le_one.trans hℓ
  have hLarge : x ^ (10 : ℕ) ≤ (meshSize n : ℝ) := by
    change (n : ℝ) ^ (10 : ℕ) ≤ (meshSize n : ℝ)
    exact_mod_cast (meshSize_bounds n).1
  have hMesh : x ^ 2 ≤ (meshSize n : ℝ) :=
    (pow_le_pow_right₀ hx (show 2 ≤ 10 by decide)).trans hLarge
  have hInv : Real.sqrt (meshStep n) ≤ 1 / x := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [meshStep, one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) hMesh
  have hPow : ℓ ≤ ℓ ^ (13 : ℕ) := by
    simpa only [pow_one] using pow_le_pow_right₀ hℓ (show 1 ≤ 13 by decide)
  have hRoot : Real.sqrt ℓ ≤ ℓ := (Real.sqrt_le_left hℓ₀).2 (by nlinarith only [hℓ, sq_nonneg (ℓ - 1)])
  unfold meshRadius meshRange
  change Real.sqrt (κ * ℓ) * Real.sqrt (meshStep n) ≤ Real.sqrt κ * (ℓ ^ 13 / x)
  rw [Real.sqrt_mul hκ, mul_assoc, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hRoot.trans hPow) hInv (Real.sqrt_nonneg _) (by positivity)) (Real.sqrt_nonneg _)

/-- The directly consumable conditional mean bound at the original sector rate. -/
theorem confinedWeightedMean_sectorRate (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (B : ℝ) (hB : 0 < B) (κ : ℝ) (hκ : 2048 ≤ κ)
    (f : ℂ →ᵇ ℝ) (L : ℝ≥0) (hL : LipschitzWith L f) :
    ∃ C > 0, ∃ N : ℕ, 3 ≤ N ∧
      ∀ (k : ℤ), N ≤ k.natAbs → ∀ z : Vertices k.natAbs, GoodMesh κ B z →
      ∀ c : Convention,
        |confinedWeightedMean μ κ z c k f - meshOccupationSum f z| ≤ C * sectorRate k.natAbs := by
  obtain ⟨C, hC, N, hN, hMean⟩ := confinedWeightedMean_close_to_meshOccupationSum μ hμ B hB κ hκ
  refine ⟨1 + ‖f‖ * C + (L : ℝ) * Real.sqrt κ, by positivity, N, hN, ?_⟩
  intro k hk z hz c
  have hn : 3 ≤ k.natAbs := hN.trans hk
  have hb : 0 ≤ sectorRate k.natAbs := (by positivity : 0 ≤ (1 : ℝ) / (k.natAbs : ℝ)).trans
    (one_div_le_sectorRate hn)
  have hρ := meshRadius_le_sqrt_rangeConstant_mul_sectorRate (show 0 ≤ κ by linarith) hn
  refine (hMean k hk z hz c f L hL).trans ?_
  have hLρ := mul_le_mul_of_nonneg_left hρ L.2
  calc
    _ ≤ ‖f‖ * (C * sectorRate k.natAbs) + (L : ℝ) * (Real.sqrt κ * sectorRate k.natAbs) :=
      add_le_add le_rfl hLρ
    _ ≤ _ := by nlinarith only [hb]

#print axioms confinedWeightedMean_close_to_expectedOccupation
#print axioms confinedWeightedMean_close_to_meshOccupationSum
#print axioms confinedWeightedMean_sectorRate

end BrownianWinding
