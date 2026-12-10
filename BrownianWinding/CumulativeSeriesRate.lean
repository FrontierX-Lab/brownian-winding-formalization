import BrownianWinding.CumulativeArea
import BrownianWinding.SectorRateCore
import BrownianWinding.RadiusBound
import BrownianWinding.PathContinuity
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

noncomputable def cumulativeError (N : ℕ) (w : PlanarPath) : ℝ :=
  2 * Real.pi * N * cumulativeArea w N - 1

/-- An absolutely summable majorant on the `Lp` norms also bounds the norm
of the pointwise real series. -/
theorem memLp_tsum_of_summable_norm_majorant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → Ω → ℝ} {g : ℕ → ℝ}
    (hf : ∀ m, MemLp (f m) p P) (hg : Summable g) (hg₀ : ∀ m, 0 ≤ g m)
    (hdom : ∀ m, eLpNorm (f m) p P ≤ ENNReal.ofReal (g m)) :
    MemLp (fun x => ∑' m, f m x) p P ∧
      eLpNorm (fun x => ∑' m, f m x) p P ≤ ENNReal.ofReal (∑' m, g m) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let F (m : ℕ) := (hf m).toLp (f m)
  have hFn (m : ℕ) : ‖F m‖ₑ = eLpNorm (f m) p P := by
    rw [Lp.enorm_def]
    exact eLpNorm_congr_ae (MemLp.coeFn_toLp (hf m))
  have hfinite : (∑' m, ‖F m‖ₑ) ≠ ∞ := by
    refine ((ENNReal.tsum_le_tsum ?_).trans_lt hg.tsum_ofReal_lt_top).ne
    exact fun m => (hFn m).le.trans (hdom m)
  have hEq : ⇑(∑' m, F m) =ᵐ[P] fun x => ∑' m, f m x := by
    refine (Lp.coeFn_tsum hfinite).trans ?_
    filter_upwards [ae_all_iff.2 fun m => MemLp.coeFn_toLp (hf m)] with x hx
    exact tsum_congr hx
  constructor
  · exact (memLp_congr_ae hEq).1 (Lp.memLp (∑' m, F m))
  · rw [← eLpNorm_congr_ae hEq, ← Lp.enorm_def]
    calc
      _ ≤ ∑' m, ‖F m‖ₑ := enorm_tsum_le_tsum_enorm
      _ ≤ ∑' m, ENNReal.ofReal (g m) := ENNReal.tsum_le_tsum fun m => (hFn m).le.trans (hdom m)
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg hg₀ hg).symm

private theorem shifted_inverseSq_summable (N : ℕ) :
    Summable (fun m : ℕ => 1 / ((m + N : ℕ) : ℝ) ^ 2) :=
  (summable_nat_add_iff N).2 (Real.summable_one_div_nat_pow.2 (by decide))

theorem cumulativeSector_ne_top (N : ℕ) (hN : 2 ≤ N) (w : PlanarPath) :
    (volume : Measure ℂ) (cumulativeSector w N) ≠ ∞ := by
  have hb : cumulativeSector w N ⊆ Metric.closedBall (0 : ℂ) ‖w‖ := by
    rw [cumulativeSector_eq_iUnion_chord]
    refine iUnion_subset fun m => highSector_subset_radiusBall w .chord _ ?_
    simpa only [Int.natAbs_natCast] using (show 2 ≤ m + N by omega)
  have hVol : (volume : Measure ℂ) (Metric.closedBall 0 ‖w‖) ≠ ∞ :=
    (isCompact_closedBall _ _).measure_ne_top
  exact ne_top_of_le_ne_top hVol (measure_mono hb)

private theorem summable_sectorArea_chord (N : ℕ) (hN : 2 ≤ N) (w : PlanarPath) :
    Summable (fun m : ℕ => sectorArea .chord w ((m + N : ℕ) : ℤ)) := by
  let v : ℕ → ℝ≥0∞ := fun m => (volume : Measure ℂ) (sector .chord w ((m + N : ℕ) : ℤ))
  have hv : (∑' m, v m) ≠ ∞ := by
    unfold v
    rw [← measure_iUnion (chordSector_pairwise_disjoint w N)
      (fun m => measurableSet_chordSector w ((m + N : ℕ) : ℤ)), ← cumulativeSector_eq_iUnion_chord]
    exact cumulativeSector_ne_top N hN w
  exact ENNReal.summable_toReal hv

private noncomputable def scaledChordSeries (N : ℕ) (m : ℕ) (w : PlanarPath) : ℝ :=
  (N : ℝ) / ((m + N : ℕ) : ℝ) ^ 2 * areaError .chord 1 ((m + N : ℕ) : ℤ) w

private noncomputable def inverseSqBias (N : ℕ) : ℝ :=
  (N : ℝ) * (∑' m : ℕ, 1 / ((m + N : ℕ) : ℝ) ^ 2) - 1

private theorem scaledChordSeries_sum (N : ℕ) (hN : 2 ≤ N) (w : PlanarPath) :
    Summable (fun m => scaledChordSeries N m w) ∧
      cumulativeError N w = (∑' m, scaledChordSeries N m w) + inverseSqBias N := by
  let k (m : ℕ) : ℝ := ((m + N : ℕ) : ℝ)
  let f (m : ℕ) := 2 * Real.pi * N * sectorArea .chord w ((m + N : ℕ) : ℤ)
  let b (m : ℕ) := (N : ℝ) * (1 / k m ^ 2)
  have hF : Summable f := (summable_sectorArea_chord N hN w).mul_left _
  have hB : Summable b := (shifted_inverseSq_summable N).mul_left _
  have hEq (m : ℕ) : scaledChordSeries N m w = f m - b m := by
    have hk : 0 < k m := by
      change (0 : ℝ) < ((m + N : ℕ) : ℝ)
      exact_mod_cast (show 0 < m + N by omega)
    simp only [scaledChordSeries, areaError, f, b, k, Int.cast_natCast]
    change (0 : ℝ) < ((m + N : ℕ) : ℝ) at hk
    field_simp [hk.ne'] <;> ring
  refine ⟨(hF.sub hB).congr (fun m => (hEq m).symm), ?_⟩
  rw [cumulativeError, cumulativeArea_eq_tsum_sectorArea N
    (fun m => measurableSet_chordSector w ((m + N : ℕ) : ℤ)) (cumulativeSector_ne_top N hN w)]
  simp_rw [hEq]
  rw [hF.tsum_sub hB]
  have hFT : ∑' m, f m = _ := (summable_sectorArea_chord N hN w).tsum_mul_left (2 * Real.pi * N)
  have hBT : ∑' m, b m = _ := (shifted_inverseSq_summable N).tsum_mul_left (N : ℝ)
  rw [hFT, hBT]
  unfold inverseSqBias
  ring

private theorem inverseSqBias_le_rate :
    ∃ B > 0, ∀ N : ℕ, 3 ≤ N → |inverseSqBias N| ≤ B * sectorRate N := by
  let c := (Real.log 3) ^ 13
  have hc : 0 < c := pow_pos (Real.log_pos (by norm_num)) _
  refine ⟨c⁻¹, by positivity, ?_⟩
  intro N hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hh : c ≤ (Real.log N) ^ 13 :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (Real.log_le_log (by norm_num) hN3) _
  have he := inverseSquareTail_scaled_error N (by omega)
  change |inverseSqBias N - 1 / (2 * (N : ℝ))| ≤ 1 / (N : ℝ) ^ 2 at he
  calc
    _ ≤ |inverseSqBias N - 1 / (2 * (N : ℝ))| + |1 / (2 * (N : ℝ))| := by
      simpa only [sub_add_cancel] using abs_add_le (inverseSqBias N - 1 / (2 * (N : ℝ))) (1 / (2 * (N : ℝ)))
    _ ≤ 1 / (N : ℝ) ^ 2 + 1 / (2 * (N : ℝ)) := by
      have hInv : 0 ≤ 1 / (2 * (N : ℝ)) := div_nonneg zero_le_one (mul_nonneg (by norm_num) hN0.le)
      rw [abs_of_nonneg hInv]
      exact add_le_add he le_rfl
    _ ≤ 1 / (N : ℝ) := by
      field_simp [hN0.ne']
      linarith
    _ ≤ c⁻¹ * sectorRate N := by
      unfold sectorRate
      rw [← mul_div_assoc, le_div_iff₀ hN0, one_div_mul_cancel hN0.ne']
      have h1 := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hc.le)
      simpa only [inv_mul_cancel₀ hc.ne'] using h1

/-- The almost-sure and `Lp` upper bounds for the cumulative areas follow
from the corresponding bounds on the signed single-sector errors. -/
theorem cumulativeRate_of_singleLevel {P : Measure PlanarPath} [IsProbabilityMeasure P]
    (h : HasSectorRate P (areaError .chord 1)) :
    (∀ p : ℝ, 0 < p → ∃ C > 0, ∀ N : ℕ, 3 ≤ N →
      MemLp (cumulativeError N) (ENNReal.ofReal p) P ∧
      eLpNorm (cumulativeError N) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (C * sectorRate N)) ∧
    (∀ᵐ w ∂P, ∃ C > 0, ∃ M ≥ 3, ∀ N : ℕ, M ≤ N →
      |cumulativeError N w| ≤ C * sectorRate N) := by
  obtain ⟨B, hB, hBias⟩ := inverseSqBias_le_rate
  obtain ⟨D, hD, hLog⟩ := logPowerCubicTail_bound
  constructor
  · intro p hp
    let q := max 1 p
    have hq1 : 1 ≤ q := le_max_left _ _
    have hpq : p ≤ q := le_max_right _ _
    have hq : 0 < q := zero_lt_one.trans_le hq1
    obtain ⟨C, hC, hLevel⟩ := h.1 q hq
    refine ⟨C * D + B, by positivity, ?_⟩
    intro N hN
    let k (m : ℕ) : ℝ := ((m + N : ℕ) : ℝ)
    let f (m : ℕ) := scaledChordSeries N m
    let g (m : ℕ) := (C * N) * ((Real.log (k m)) ^ 13 / k m ^ 3)
    have hdom₀ (m : ℕ) : 0 < k m := by
      change (0 : ℝ) < ((m + N : ℕ) : ℝ)
      exact_mod_cast (show 0 < m + N by omega)
    have hdom₁ (m : ℕ) : 0 ≤ Real.log (k m) := by
      apply Real.log_nonneg
      change (1 : ℝ) ≤ ((m + N : ℕ) : ℝ)
      exact_mod_cast (show 1 ≤ m + N by omega)
    obtain ⟨hg, hgs⟩ := hLog N hN
    have hG : Summable g := hg.mul_left _
    have hg0 (m : ℕ) : 0 ≤ g m :=
      mul_nonneg (by positivity) (div_nonneg (pow_nonneg (hdom₁ m) _) (pow_nonneg (hdom₀ m).le _))
    have hnorm (m : ℕ) : MemLp (f m) (ENNReal.ofReal q) P ∧
        eLpNorm (f m) (ENNReal.ofReal q) P ≤ ENNReal.ofReal (g m) := by
      have hm : 3 ≤ (m + N : ℕ) := by omega
      obtain ⟨hLp, hNorm⟩ := hLevel ((m + N : ℕ) : ℤ)
        (by simpa only [Int.natAbs_natCast] using hm)
      rw [Int.natAbs_natCast] at hNorm
      have hw : 0 ≤ (N : ℝ) / k m ^ 2 := by positivity
      have hW : ENNReal.ofReal ((N : ℝ) / k m ^ 2) * ENNReal.ofReal (C * sectorRate (m + N)) =
          ENNReal.ofReal (g m) := by
        rw [← ENNReal.ofReal_mul hw]
        congr 1
        unfold sectorRate
        dsimp [g, k]
        have hPos : 0 < ((m + N : ℕ) : ℝ) := hdom₀ m
        field_simp [hPos.ne'] <;> ring
      refine ⟨hLp.const_mul _, ?_⟩
      calc
        _ ≤ ‖(N : ℝ) / k m ^ 2‖ₑ * eLpNorm (areaError .chord 1 ((m + N : ℕ) : ℤ)) (ENNReal.ofReal q) P := by
          change eLpNorm (((N : ℝ) / k m ^ 2) • _) _ P ≤ _
          exact eLpNorm_const_smul_le
        _ ≤ _ := by
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg hw, ← hW]
          exact mul_le_mul_right hNorm _
    have hqE : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq1
    obtain ⟨hMem, hNorm⟩ := memLp_tsum_of_summable_norm_majorant hqE
      (fun m => (hnorm m).1) hG hg0 (fun m => (hnorm m).2)
    have hGsum : (∑' m, g m) ≤ C * D * sectorRate N := by
      change (∑' m, (C * (N : ℝ)) * (Real.log (k m) ^ 13 / k m ^ 3)) ≤ _
      rw [hg.tsum_mul_left (C * N)]
      refine (mul_le_mul_of_nonneg_left hgs (by positivity)).trans_eq ?_
      have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      unfold sectorRate
      field_simp [hN0.ne'] <;> ring
    have hAe : cumulativeError N = fun w => (∑' m, f m w) + inverseSqBias N :=
      funext fun w => (scaledChordSeries_sum N (by omega) w).2
    have hpp : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
    rw [hAe]
    refine ⟨(hMem.add (memLp_const _)).mono_exponent hpp, ?_⟩
    apply (eLpNorm_le_eLpNorm_of_exponent_le hpp).trans
    have hLogN : 0 ≤ Real.log (N : ℝ) := by
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ N by omega)
    have hR : 0 ≤ sectorRate N := div_nonneg (pow_nonneg hLogN _) (Nat.cast_nonneg _)
    calc
      _ ≤ eLpNorm (fun w => ∑' m, f m w) (ENNReal.ofReal q) P +
          eLpNorm (fun _ : PlanarPath => inverseSqBias N) (ENNReal.ofReal q) P :=
        eLpNorm_add_le hqE
      _ ≤ ENNReal.ofReal (C * D * sectorRate N) + ENNReal.ofReal (B * sectorRate N) := by
        apply add_le_add (hNorm.trans (ENNReal.ofReal_le_ofReal hGsum))
        rw [eLpNorm_const' _ (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top, Real.enorm_eq_ofReal_abs,
          measure_univ, ENNReal.one_rpow, mul_one]
        exact ENNReal.ofReal_le_ofReal (hBias N hN)
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  · filter_upwards [h.2] with w hw
    obtain ⟨C, hC, M, hM, hW⟩ := hw
    refine ⟨C * D + B, by positivity, M, hM, ?_⟩
    intro N hN
    have hN3 : 3 ≤ N := hM.trans hN
    let k (m : ℕ) : ℝ := ((m + N : ℕ) : ℝ)
    let g (m : ℕ) := (C * N) * ((Real.log (k m)) ^ 13 / k m ^ 3)
    obtain ⟨hg, hgs⟩ := hLog N hN3
    have hdom (m : ℕ) : ‖scaledChordSeries N m w‖ ≤ g m := by
      have hm : M ≤ m + N := by omega
      have h0 : 0 < ((m + N : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < m + N by omega)
      have hWm := hW ((m + N : ℕ) : ℤ) (by simpa only [Int.natAbs_natCast] using hm)
      rw [Int.natAbs_natCast] at hWm
      rw [Real.norm_eq_abs, scaledChordSeries, abs_mul, abs_of_nonneg (by positivity)]
      calc
        _ ≤ ((N : ℝ) / k m ^ 2) * (C * sectorRate (m + N)) :=
          mul_le_mul_of_nonneg_left hWm (by positivity)
        _ = _ := by unfold sectorRate; dsimp [g, k]; field_simp [h0.ne'] <;> ring
    have hsum : |∑' m, scaledChordSeries N m w| ≤ C * D * sectorRate N := by
      rw [← Real.norm_eq_abs]
      calc
        _ ≤ ∑' m, g m := tsum_of_norm_bounded (hg.mul_left _).hasSum hdom
        _ ≤ _ := by
          change (∑' m, (C * (N : ℝ)) * (Real.log (k m) ^ 13 / k m ^ 3)) ≤ _
          rw [hg.tsum_mul_left (C * N)]
          refine (mul_le_mul_of_nonneg_left hgs (by positivity)).trans_eq ?_
          have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
          unfold sectorRate
          field_simp [hN0.ne'] <;> ring
    rw [(scaledChordSeries_sum N (by omega) w).2]
    exact (abs_add_le _ _).trans (by simpa only [add_mul] using add_le_add hsum (hBias N hN3))

#print axioms cumulativeRate_of_singleLevel

end BrownianWinding
