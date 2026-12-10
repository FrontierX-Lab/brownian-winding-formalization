import BrownianWinding.ConfinedAreaBounds
import BrownianWinding.ConfinedAreaFubini
import BrownianWinding.ConfinedSectorAssembly
import BrownianWinding.MeshCoefficientMass
import BrownianWinding.MeshMassGeometry
import BrownianWinding.MeshMeanIntegralError
import BrownianWinding.TubeMassBounds

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal

/-- Sector probabilities are spatially integrable when the path radius has
an almost-sure deterministic bound. -/
theorem integrable_sector_probability_of_ae_pathRadius_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Ω → PlanarPath) (hW : Measurable W)
    (c : Convention) {k : ℤ} (hk : 2 ≤ k.natAbs) {R : ℝ}
    (hRad : ∀ᵐ w ∂P, pathRadius (W w) ≤ R) :
    Integrable (fun y : ℂ => P.real {w | y ∈ sector c (W w) k}) := by
  let p (y : ℂ) := P.real {w | y ∈ sector c (W w) k}
  let S := {q : ℂ × Ω | q.1 ∈ sector c (W q.2) k}
  have hS : MeasurableSet S := (measurableSet_sector_joint c k).preimage
    ((hW.comp measurable_snd).prodMk measurable_fst)
  have hp : Measurable p := (measurable_measure_prodMk_left (ν := P) hS).ennreal_toReal
  let D := Metric.closedBall (0 : ℂ) R
  have hD : MeasurableSet D := Metric.isClosed_closedBall.measurableSet
  have hVol : volume D ≠ ∞ := (isCompact_closedBall _ _).measure_ne_top
  have hConst : IntegrableOn (fun _ : ℂ => (1 : ℝ)) D := integrableOn_const hVol
  have hInt : Integrable (D.indicator (fun _ => (1 : ℝ))) := hConst.integrable_indicator hD
  apply hInt.mono' hp.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (show 0 ≤ p y from ENNReal.toReal_nonneg)]
  by_cases hy : y ∈ D
  · rw [Set.indicator_of_mem hy]
    exact measureReal_le_one
  · rw [Set.indicator_of_notMem hy]
    have hNull : P {w | y ∈ sector c (W w) k} = 0 := by
      apply measure_eq_zero_iff_ae_notMem.2
      filter_upwards [hRad] with w hw
      intro hSector
      apply hy
      have hBall := highSector_subset_radiusBall (W w) c k hk hSector
      rw [← show pathRadius (W w) = ‖W w‖ from
        (ContinuousMap.norm_eq_iSup_norm (W w)).symm] at hBall
      exact Metric.mem_closedBall.2 ((Metric.mem_closedBall.1 hBall).trans hw)
    simp [p, Measure.real, hNull]

/-- The integrated conditional estimate (6.5)–(6.7), reduced to the pointwise
sector estimate (6.4) and the deterministic mesh lemmas. -/
theorem confinedCoefficientMassEstimates (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ) :
    ∀ (κ B : ℝ), 0 < κ → 0 < B → ∃ C > 0, ∃ N : ℕ, 3 ≤ N ∧
      ∀ k : ℤ, N ≤ k.natAbs → ∀ z : Vertices k.natAbs, GoodMesh κ B z →
      ∀ η : ℝ, 0 ≤ η →
      (∀ i : Fin (meshSize k.natAbs),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i))ᶜ ≤ ENNReal.ofReal η) →
      (∀ i : Fin (meshSize k.natAbs),
        meshBridgeLaw μ z i (staysIn (confinementDisk κ z i)) ≠ 0) →
      let α := (volume (polygonTube z)).toReal
      (∀ c : Convention,
        |2 * Real.pi * (k : ℝ) ^ 2 * confinedAreaMean μ κ z c k -
          2 * Real.pi * (∫ y in (polygonTube z)ᶜ, activeCoefficient κ z y)| ≤
          C * (sectorRate k.natAbs + (k : ℝ) ^ 2 * meshRange κ k.natAbs ^ 2 * η +
            (k : ℝ) ^ 2 * α)) ∧
      (∑ i : Fin (meshSize k.natAbs), ∫ y in (confinementDisk κ z i)ᶜ,
        bridgeCoefficient (meshStep k.natAbs) (z i.castSucc) (z i.succ) y) ≤
        η / (2 * Real.pi) ∧
      (k : ℝ) ^ 2 * α ≤ C * (1 / (k.natAbs : ℝ) ^ 33) * Real.sqrt (Real.log k.natAbs) ∧
      (meshSize k.natAbs : ℝ) * α *
        (1 + logPlus (Real.pi * meshStep k.natAbs / α)) ≤
        C * (1 / (k.natAbs : ℝ) ^ 25) * (Real.log k.natAbs) ^ (3 / 2 : ℝ) := by
  intro κ B hκ hB
  obtain ⟨C, hC, N, hN, hPointwise⟩ := pointwiseConfinedSector μ hμ κ B hκ hB
  obtain ⟨D, hD, hTube⟩ := meshTube_error_bounds B hB
  let K := C + 2 * Real.pi ^ 2 + 2 * Real.pi + D
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, N, hN, ?_⟩
  intro k hk z hz η hη hExit hPos α
  let n := k.natAbs
  let b := sectorRate n
  let T := polygonTube z
  let A := activeCoefficient κ z
  let R := meshRange κ n
  let m (y : ℂ) := (overlapCount κ z y : ℝ)
  let s := (k : ℝ) ^ 2
  let ν (i : Fin (meshSize n)) := confinedBridgeLaw μ κ z i
  let P := Measure.pi ν
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => probability_confinedBridgeLaw μ hμ κ z i (hPos i)
  have hk₃ : 3 ≤ n := by omega
  have hk₂ : 2 ≤ n := by omega
  have hn : 0 < n := by omega
  have hs : 0 < s := by
    have hk₀ : k ≠ 0 := by omega
    exact sq_pos_of_ne_zero (by exact_mod_cast hk₀)
  have hb : 0 ≤ b := (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ)).trans (one_div_le_sectorRate hk₃)
  have hα : 0 ≤ α := ENNReal.toReal_nonneg
  have hA₀ (y : ℂ) : 0 ≤ A y := by
    classical
    unfold A activeCoefficient
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact bridgeCoefficient_nonneg _ _ _ _
    · exact le_rfl
  have hMap := measurable_glueMesh z
  have hSupp : ∀ᵐ w ∂P, ∀ i, w i ∈ confinedBridgePaths κ z i :=
    ae_confinedProductLaw_mem_bridgePaths μ hμ κ z hPos
  have hRad : ∀ᵐ w ∂P, pathRadius (glueMesh z w) ≤ R + meshRadius κ n := by
    filter_upwards [hSupp] with w hw
    exact pathRadius_glueMesh_le_range_add_radius hn hz w hw
  have hMee := integral_activeCoefficient_le hn κ z
  have hOverlap := integral_overlapCount hn κ z
  obtain ⟨hαSmall, hTubeSmall⟩ := hTube k hk₃ κ z hz
  have hDK : D ≤ K := by dsimp [K]; linarith only [hC, sq_nonneg Real.pi, Real.pi_pos]
  have hPowers (p : ℝ) (hp : 0 ≤ p) (q : ℝ) (hq : 0 ≤ q) :
      D * p * q ≤ K * p * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK hp) hq
  refine ⟨?_, meshCoefficient_massOutside_le hμ hk₃ κ z hη hExit, ?_, ?_⟩
  · intro c
    let p (y : ℂ) := P.real {w | y ∈ sector c (glueMesh z w) k}
    have hp : Integrable p := integrable_sector_probability_of_ae_pathRadius_le P
      (glueMesh z) hMap c hk₂ hRad
    have hp₀ (y : ℂ) : 0 ≤ p y := ENNReal.toReal_nonneg
    have hp₁ (y : ℂ) : p y ≤ 1 := measureReal_le_one
    have hm₀ (y : ℂ) : 0 ≤ m y := Nat.cast_nonneg _
    have hLocal (y : ℂ) (hy : y ∉ T) : |s * p y - A y| ≤ (C * b) * A y + s * η * m y := by
      have h := hPointwise k hk z hz η hη hExit hPos y hy c
      change |p y - A y / s| ≤ C * b * A y / s + m y * η at h
      calc
        |s * p y - A y| = |s * (p y - A y / s)| := by congr 1; field_simp [hs.ne'] <;> ring
        _ = s * |p y - A y / s| := by rw [abs_mul, abs_of_nonneg hs.le]
        _ ≤ s * (C * b * A y / s + m y * η) := mul_le_mul_of_nonneg_left h hs.le
        _ = _ := by field_simp [hs.ne'] <;> ring
    have hIntegral := integral_error_le_of_off_exceptional volume T (measurableSet_polygonTube z)
      (volume_polygonTube_ne_top z) p A m hp hMee.1 hOverlap.1 hp₀ hp₁ hA₀ hm₀
      hs.le (mul_nonneg hC.le hb) hη hLocal
    have hFubini : confinedAreaMean μ κ z c k = ∫ y : ℂ, p y :=
      integral_sectorArea_eq_integral_real_mem P (glueMesh z) hMap c k hk₂
    have hIntMass : (C * b) * (∫ y : ℂ, A y) ≤ (C * b) * (1 / (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hMee.2 (mul_nonneg hC.le hb)
    have hScaled : 2 * Real.pi * |s * (∫ y : ℂ, p y) - (∫ y in Tᶜ, A y)| ≤
        C * b + (2 * Real.pi ^ 2) * (s * R ^ 2 * η) + (2 * Real.pi) * (s * α) := by
      have hπ : (2 * Real.pi) ≠ 0 := by positivity
      have h := mul_le_mul_of_nonneg_left hIntegral (show 0 ≤ 2 * Real.pi by positivity)
      rw [show volume.real T = α from rfl, show (∫ y : ℂ, m y) = Real.pi * R ^ 2 from hOverlap.2] at h
      have hTerm : 2 * Real.pi * ((C * b) * (∫ y : ℂ, A y)) ≤ C * b := by
        refine (mul_le_mul_of_nonneg_left hIntMass (by positivity)).trans_eq ?_
        field_simp [hπ]
      refine h.trans ?_
      calc
        _ = (2 * Real.pi) * ((C * b) * (∫ y : ℂ, A y)) +
            (2 * Real.pi ^ 2) * (s * R ^ 2 * η) + (2 * Real.pi) * (s * α) := by ring
        _ ≤ _ := add_le_add (add_le_add hTerm le_rfl) le_rfl
    have hC' : C ≤ K := by dsimp [K]; linarith only [hD, sq_nonneg Real.pi, Real.pi_pos]
    have hPiSq : 2 * Real.pi ^ 2 ≤ K := by dsimp [K]; linarith only [hC, hD, Real.pi_pos]
    have hPi : 2 * Real.pi ≤ K := by dsimp [K]; linarith only [hC, hD, sq_nonneg Real.pi]
    calc
      _ = |(2 * Real.pi) * (s * (∫ y : ℂ, p y) - (∫ y in Tᶜ, A y))| := by
        rw [hFubini]
        congr 1
        dsimp [s, T, A]
        ring
      _ = (2 * Real.pi) * |s * (∫ y : ℂ, p y) - (∫ y in Tᶜ, A y)| := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
      _ ≤ C * b + (2 * Real.pi ^ 2) * (s * R ^ 2 * η) + (2 * Real.pi) * (s * α) := hScaled
      _ ≤ K * (b + s * R ^ 2 * η + s * α) := by
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC' hb)
          (mul_le_mul_of_nonneg_right hPiSq (by positivity)))
          (mul_le_mul_of_nonneg_right hPi (by positivity))
  · exact hαSmall.trans (hPowers (1 / (n : ℝ) ^ 33) (by positivity) (Real.sqrt (Real.log n)) (by positivity))
  · exact hTubeSmall.trans (hPowers (1 / (n : ℝ) ^ 25) (by positivity)
      ((Real.log n) ^ (3 / 2 : ℝ)) (Real.rpow_nonneg (by linarith only [log_three_le_nat_log hk₃]) _))

end BrownianWinding
