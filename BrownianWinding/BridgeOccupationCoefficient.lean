import BrownianWinding.BridgeOccupationPhysical
import BrownianWinding.BridgeEstimates

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

private theorem volume_complex_segment (x z : ℂ) : volume (segment ℝ x z) = 0 := by
  by_cases he : x = z
  · subst z
    simp [segment_same]
  · let S : Submodule ℝ ℂ := ℝ ∙ (z - x)
    have hdim : Module.finrank ℝ S = 1 := finrank_span_singleton (sub_ne_zero.mpr (Ne.symm he))
    have hproper : S ≠ ⊤ := by
      intro h
      rw [h] at hdim
      have hf : Module.finrank ℝ ℂ = 1 := by simpa using hdim
      rw [Complex.finrank_real_complex] at hf
      norm_num at hf
    have hnull : volume (S : Set ℂ) = 0 := Measure.addHaar_submodule volume S hproper
    have hsub : segment ℝ x z ⊆ (fun y => y - x) ⁻¹' (S : Set ℂ) := by
      intro y hy
      obtain ⟨a, b, ha, hb, hsum, rfl⟩ := hy
      change a • x + b • z - x ∈ S
      have hz : z - x ∈ S := Submodule.subset_span (by simp)
      have hvec : a • x + b • z - x = b • (z - x) := by
        calc
          _ = a • x + b • z - (a + b) • x := by rw [hsum, one_smul]
          _ = _ := by rw [add_smul, smul_sub]; abel
      rw [hvec]
      exact S.smul_mem b hz
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    simp_rw [sub_eq_add_neg]
    rw [measure_preimage_add_right, hnull]

private theorem integrable_heatKernelRatio {h : ℝ} (hh : 0 < h) (x z : ℂ) :
    Integrable (fun p : ℝ × ℂ =>
      heatKernel p.1 x p.2 * heatKernel (h - p.1) p.2 z / heatKernel h x z)
      (((volume : Measure ℝ).restrict (Ioo 0 h)).prod (volume : Measure ℂ)) := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 h)
  let g (s : ℝ) (y : ℂ) := heatKernel s x y * heatKernel (h - s) y z / heatKernel h x z
  have hg_meas : Measurable (Function.uncurry g) := by
    dsimp [g, Function.uncurry, heatKernel]
    fun_prop
  have hss : ∀ᵐ s ∂μ, s ∈ Ioo 0 h := ae_restrict_mem measurableSet_Ioo
  have hrow (s : ℝ) (hs : s ∈ Ioo 0 h) : (∫ y : ℂ, g s y) = 1 := by
    dsimp [g]
    simp_rw [heatKernel_bridge_factorization hs.1 hs.2]
    exact integral_heatKernel (div_pos (mul_pos hs.1 (sub_pos.mpr hs.2)) hh) _
  have hrows_int (s : ℝ) (hs : s ∈ Ioo 0 h) : Integrable (g s) := by
    by_cases hn : Integrable (g s)
    · exact hn
    · exfalso
      have hvalue := hrow s hs
      rw [integral_undef hn] at hvalue
      exact zero_ne_one hvalue
  have hrows_norm : (fun s : ℝ => ∫ y : ℂ, ‖g s y‖) =ᵐ[μ] fun _ => 1 := by
    filter_upwards [hss] with s hs
    have hpos (y : ℂ) : 0 ≤ g s y := by
      dsimp [g]
      exact (div_pos (mul_pos (heatKernel_pos hs.1 x y)
        (heatKernel_pos (sub_pos.mpr hs.2) y z)) (heatKernel_pos hh x z)).le
    simpa only [Real.norm_of_nonneg (hpos _)] using hrow s hs
  have hprod : Integrable (Function.uncurry g) (μ.prod volume) := by
    apply (integrable_prod_iff hg_meas.aestronglyMeasurable).2
    constructor
    · exact hss.mono hrows_int
    · have hi : Integrable (fun _ : ℝ => (1 : ℝ)) μ := by
        exact integrableOn_const (ne_of_lt measure_Ioo_lt_top)
      exact hi.congr hrows_norm.symm
  exact hprod

/-- The expected occupation measure of the actual physical bridge has density equal to
its winding coefficient times 2π, tested against any nonnegative measurable function. -/
theorem bridge_expected_occupation_coefficient {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) (x z : ℂ)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, ∫⁻ y, f y ∂occupationMeasure h w ∂bridgeLaw μ h x z) =
      ∫⁻ y, ENNReal.ofReal (2 * Real.pi * bridgeCoefficient h x z y) * f y ∂volume := by
  let τ := (volume : Measure ℝ).restrict (Ioo 0 h)
  let g (s : ℝ) (y : ℂ) := heatKernel s x y * heatKernel (h - s) y z / heatKernel h x z
  have hg : Measurable (Function.uncurry g) := by
    dsimp [g, Function.uncurry, heatKernel]
    fun_prop
  have hGF : Measurable (fun p : ℝ × ℂ => ENNReal.ofReal (g p.1 p.2) * f p.2) :=
    (ENNReal.measurable_ofReal.comp hg).mul (hf.comp measurable_snd)
  have hInt : Integrable (Function.uncurry g) (τ.prod (volume : Measure ℂ)) :=
    integrable_heatKernelRatio hh x z
  have hOutside : ∀ᵐ y : ℂ ∂volume, y ∉ segment ℝ x z := by
    apply ae_iff.2
    simpa using volume_complex_segment x z
  rw [bridge_expected_occupation_physical_heatKernel hμ hh x z hf]
  change (∫⁻ s, ∫⁻ y, ENNReal.ofReal (g s y) * f y ∂volume ∂τ) = _
  rw [lintegral_lintegral_swap (μ := τ) (ν := (volume : Measure ℂ))
    (f := fun s y => ENNReal.ofReal (g s y) * f y) hGF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hOutside, hInt.prod_left_ae] with y hy hyInt
  change Integrable (fun s => g s y) τ at hyInt
  have hRowMeas : Measurable (fun s => ENNReal.ofReal (g s y)) :=
    ENNReal.measurable_ofReal.comp (hg.comp (measurable_id.prodMk measurable_const))
  have hRowNonneg : 0 ≤ᵐ[τ] fun s => g s y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo (μ := (volume : Measure ℝ))] with s hs
    exact (div_pos (mul_pos (heatKernel_pos hs.1 x y)
      (heatKernel_pos (sub_pos.mpr hs.2) y z)) (heatKernel_pos hh x z)).le
  have hCoeff :
      2 * Real.pi * bridgeCoefficient h x z y = ∫ s, g s y ∂τ := by
    rw [bridgeCoefficient_eq_occupation_density hh hy]
    change (2 * Real.pi) * ((1 / (2 * Real.pi)) * (∫ s, g s y ∂τ)) = _
    have hp : 0 < 2 * Real.pi := by positivity
    field_simp
  rw [lintegral_mul_const _ hRowMeas, ← ofReal_integral_eq_lintegral_ofReal hyInt hRowNonneg,
    hCoeff]

#print axioms bridge_expected_occupation_coefficient

end BrownianWinding
