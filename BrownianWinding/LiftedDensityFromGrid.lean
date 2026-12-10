import BrownianWinding.LiftedFixedFrequencySlice
import BrownianWinding.G2.BesselAngularSliceContinuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace BrownianWinding

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- The exact published density in ordinary radial–angular Lebesgue coordinates. -/
noncomputable def liftedEndpointDensityWeight (h r : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < p.1 then ENNReal.ofReal (p.1 * liftedEndpointDensity h r p.1 p.2) else 0

private theorem measurable_liftedEndpointDensityWeight {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    Measurable (liftedEndpointDensityWeight h r) := measurable_liftedEndpointDensity_weight hh hr

private theorem liftedEndpointDensityWeight_ae_positive_radius (h r : ℝ) :
    ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).withDensity (liftedEndpointDensityWeight h r), 0 < p.1 := by
  rw [ae_iff]
  let N := {p : ℝ × ℝ | ¬ 0 < p.1}
  have hN : MeasurableSet N := (measurableSet_Ioi.preimage measurable_fst).compl
  rw [withDensity_apply _ hN]
  calc
    _ = ∫⁻ _p in N, (0 : ℝ≥0∞) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hN] with p hp
      exact if_neg hp
    _ = 0 := lintegral_zero

private theorem angularSlice_apply_rect (J : Measure (ℝ × ℝ)) (S : Set ℝ) {U : Set ℝ}
    (hU : MeasurableSet U) : angularSlice J S U = J (S ×ˢ U) := by
  rw [angularSlice, Measure.map_apply measurable_snd hU, Measure.restrict_apply (hU.preimage measurable_snd)]
  congr 1
  ext p
  simp [and_comm]

/-- Compact positive radial rectangles determine a joint measure supported at positive radius. -/
theorem measure_eq_of_positive_compact_radial_rectangles {J D : Measure (ℝ × ℝ)} [IsFiniteMeasure J]
    (hJ : ∀ᵐ p ∂J, 0 < p.1) (hD : ∀ᵐ p ∂D, 0 < p.1)
    (hCompact : ∀ {S U : Set ℝ}, MeasurableSet S → MeasurableSet U →
      ∀ {a b : ℝ}, 0 < a → S ⊆ Icc a b → J (S ×ˢ U) = D (S ×ˢ U)) : J = D := by
  apply Measure.ext_prod
  intro S U hS hU
  let A (n : ℕ) := (S ∩ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) ×ˢ U
  let B := (S ∩ Ioi (0 : ℝ)) ×ˢ U
  have hMono : Monotone A := by
    intro m n hmn
    have hScale : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    rintro p ⟨⟨hpS, hpL, hpU⟩, hpT⟩
    exact ⟨⟨hpS, (one_div_le_one_div_of_le (by positivity) hScale).trans hpL, hpU.trans hScale⟩, hpT⟩
  have hUnion : (⋃ n, A n) = B := by
    ext p
    simp only [mem_iUnion]
    constructor
    · rintro ⟨n, ⟨⟨hpS, hpL, _⟩, hpU⟩⟩
      exact ⟨⟨hpS, (one_div_pos.mpr (by positivity)).trans_le hpL⟩, hpU⟩
    · rintro ⟨⟨hpS, hp⟩, hpU⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / p.1) p.1)
      have hOne : max (1 / p.1) p.1 ≤ (n : ℝ) + 1 := hn.le.trans (by linarith)
      have hpL : 1 / ((n : ℝ) + 1) ≤ p.1 := (div_le_iff₀ (by positivity)).2 (by
        rw [mul_comm]
        exact (div_le_iff₀ hp).1 ((le_max_left _ _).trans hOne))
      exact ⟨n, ⟨⟨hpS, hpL, (le_max_right _ _).trans hOne⟩, hpU⟩⟩
  have hFinite (n : ℕ) : J (A n) = D (A n) :=
    hCompact (hS.inter measurableSet_Icc) hU (one_div_pos.mpr (by positivity)) inter_subset_right
  have hEq : J B = D B := by
    rw [← hUnion, hMono.measure_iUnion, hMono.measure_iUnion]
    exact iSup_congr hFinite
  have hLeft : (S ×ˢ U) =ᵐ[J] B := by
    filter_upwards [hJ] with p hp
    simp [B, hp]
  have hRight : (S ×ˢ U) =ᵐ[D] B := by
    filter_upwards [hD] with p hp
    simp [B, hp]
  exact (measure_congr hLeft).trans (hEq.trans (measure_congr hRight).symm)

/-- The compact radial slice in the stochastic transform supplies exactly
the angular measure used by the cosine inversion. -/
private theorem liftedWiener_angularSlice_density {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) {S : Set ℝ} (hS : MeasurableSet S)
    {a b : ℝ} (ha : 0 < a) (hSb : S ⊆ Icc a b) :
    angularSlice (μ.map (liftedMotionEndpoint h x y)) S =
      (volume : Measure ℝ).withDensity (fun θ => ENNReal.ofReal (∫ s in S,
        s * liftedEndpointDensity h ‖x - y‖ s θ)) := by
  letI := hμ.probability
  let J := μ.map (liftedMotionEndpoint h x y)
  let A := angularSlice J S
  haveI : IsFiniteMeasure J := by unfold J; infer_instance
  haveI : IsFiniteMeasure A := by unfold A angularSlice; infer_instance
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hB : 0 < max 1 b := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have hIoc : S ⊆ Ioc 0 (max 1 b) := fun s hs => ⟨ha.trans_le (hSb hs).1,
    (hSb hs).2.trans (le_max_right _ _)⟩
  apply angularSlice_eq_withDensity_radialSlice hh hr hB A hS hIoc
  intro ξ
  have hChar := angularSlice_liftedWienerEndpoint_charFun hμ hh hxy ξ hS ha hSb
  rw [← integral_complex_ofReal] at hChar
  simpa only [A, J, liftedRadialCoefficient, Complex.ofReal_mul, Complex.ofReal_div] using hChar

/-- The sign of the exact Bessel density follows from the true angular measures
on positive compact radial intervals. -/
theorem liftedEndpointDensity_weight_nonnegative_of_wiener {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y)
    {s : ℝ} (hs : 0 < s) (θ : ℝ) : 0 ≤ s * liftedEndpointDensity h ‖x - y‖ s θ := by
  letI := hμ.probability
  let J := μ.map (liftedMotionEndpoint h x y)
  haveI : IsFiniteMeasure J := by unfold J; infer_instance
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  refine liftedEndpointDensity_weight_nonnegative_of_radialSlice hh hr (angularSlice J)
    (fun _ _ _ _ => by unfold angularSlice; infer_instance) ?_ hs θ
  intro a b ha _ ξ
  have hChar := angularSlice_liftedWienerEndpoint_charFun hμ hh hxy ξ
    (S := Icc a b) measurableSet_Icc ha Subset.rfl
  rw [← integral_complex_ofReal] at hChar
  simpa only [J, liftedRadialCoefficient, Complex.ofReal_mul, Complex.ofReal_div] using hChar

private theorem compact_radial_lintegral_eq_ofReal {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) {x y : ℂ} (hxy : x ≠ y) {S : Set ℝ} (hS : MeasurableSet S)
    {a b : ℝ} (ha : 0 < a) (hSb : S ⊆ Icc a b) (θ : ℝ) :
    (∫⁻ s in S, liftedEndpointDensityWeight h ‖x - y‖ (s, θ) ∂volume) =
      ENNReal.ofReal (∫ s in S, s * liftedEndpointDensity h ‖x - y‖ s θ) := by
  let F (s : ℝ) := s * liftedEndpointDensity h ‖x - y‖ s θ
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hCont : ContinuousOn F (Icc a b) :=
    (continuousOn_liftedEndpointDensity_weight hh hr θ).mono (fun s hs => ha.trans_le hs.1)
  have hI : IntegrableOn F S := (hCont.integrableOn_compact isCompact_Icc).mono_set hSb
  have hAE : 0 ≤ᵐ[(volume : Measure ℝ).restrict S] F :=
    (ae_restrict_mem hS).mono (fun s hs => liftedEndpointDensity_weight_nonnegative_of_wiener
      hμ hh hxy (ha.trans_le (hSb hs).1) θ)
  rw [ofReal_integral_eq_lintegral_ofReal hI hAE]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with s hs
  exact if_pos (ha.trans_le (hSb hs).1)

/-- Exact proof source for the external lifted density law, assembled from
the true stopped-grid transform and compact-slice Fourier inversion. -/
theorem liftedEndpointLaw_eq_density_from_grid {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x y : ℂ} (hh : 0 < h) (hxy : x ≠ y) :
    μ.map (liftedMotionEndpoint h x y) =
      (volume : Measure (ℝ × ℝ)).withDensity (liftedEndpointDensityWeight h ‖x - y‖) := by
  letI := hμ.probability
  let r := ‖x - y‖
  let V := liftedEndpointDensityWeight h r
  let J := μ.map (liftedMotionEndpoint h x y)
  let D := (volume : Measure (ℝ × ℝ)).withDensity V
  haveI : IsFiniteMeasure J := by unfold J; infer_instance
  have hr : 0 < r := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hV : Measurable V := measurable_liftedEndpointDensityWeight hh hr
  have hJ : ∀ᵐ p ∂J, 0 < p.1 := by
    have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1} := measurableSet_Ioi.preimage measurable_fst
    refine (ae_map_iff (measurable_liftedMotionEndpoint h x y).aemeasurable hm).2 ?_
    filter_upwards [translatedMotion_ae_avoids_point hμ hh hxy] with w hw
    change 0 < ‖translatedMotion h x w 1 - y‖
    exact norm_pos_iff.2 (sub_ne_zero.2 (fun he => hw ⟨1, he⟩))
  have hD : ∀ᵐ p ∂D, 0 < p.1 := liftedEndpointDensityWeight_ae_positive_radius h r
  apply measure_eq_of_positive_compact_radial_rectangles hJ hD
  intro S U hS hU a b ha hSb
  calc
    J (S ×ˢ U) = angularSlice J S U := (angularSlice_apply_rect J S hU).symm
    _ = ∫⁻ θ in U, ENNReal.ofReal (∫ s in S, s * liftedEndpointDensity h r s θ) ∂volume := by
      rw [show angularSlice J S = _ from liftedWiener_angularSlice_density hμ hh hxy hS ha hSb,
        withDensity_apply _ hU]
    _ = ∫⁻ θ in U, ∫⁻ s in S, V (s, θ) ∂volume ∂volume := by
      exact lintegral_congr (fun θ => (compact_radial_lintegral_eq_ofReal hμ hh hxy hS ha hSb θ).symm)
    _ = D (S ×ˢ U) := by
      rw [show D (S ×ˢ U) = ∫⁻ p in S ×ˢ U, V p ∂((volume : Measure ℝ).prod volume) from
        withDensity_apply _ (hS.prod hU), setLIntegral_prod_symm V hV.aemeasurable]

#print axioms liftedEndpointLaw_eq_density_from_grid

end BrownianWinding
