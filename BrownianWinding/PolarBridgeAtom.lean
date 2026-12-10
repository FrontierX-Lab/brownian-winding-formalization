import BrownianWinding.PolarBranchTransfer
import BrownianWinding.TerminalDisintegration
import BrownianWinding.TerminalJointDensity
import BrownianWinding.LiftedDensityMeasurability
import BrownianWinding.PathContinuity
import BrownianWinding.WienerPointAvoidance

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- The lifted polar observable of the duration-h motion started at x. -/
noncomputable def terminalLiftObservable (h : ℝ) (x y : ℂ) (w : PlanarPath) : ℝ × ℝ :=
  (‖translatedMotion h x w 1 - y‖, angularIncrement (translatedMotion h x w) y)

theorem measurable_terminalLiftObservable (h : ℝ) (x y : ℂ) :
    Measurable (terminalLiftObservable h x y) := by
  have hW := measurable_translatedMotion h x
  have hEnd := (ContinuousMap.measurable_eval (Y := ℂ) 1).comp hW
  have hAngle := measurable_angularIncrement_joint.comp (hW.prodMk
    (measurable_const : Measurable (fun _ : PlanarPath => y)))
  exact ((hEnd.sub measurable_const).norm).prodMk hAngle

/-- The trace-avoiding atom used in the original Yor statement. -/
def terminalWindingAtom (y : ℂ) (k : ℤ) : Set PlanarPath :=
  {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k}

set_option maxHeartbeats 1000000 in
theorem measurableSet_terminalWindingAtom (y : ℂ) (k : ℤ) :
    MeasurableSet (terminalWindingAtom y k) := by
  let T : PlanarPath → PlanarPath × ℂ := fun v => (v, y)
  have hT : Measurable T := measurable_id.prodMk measurable_const
  let A : Set (PlanarPath × ℂ) :=
    {p | p.2 ∉ pathTrace p.1 ∧ chordClosedIndex p.1 p.2 = k}
  have hA : MeasurableSet A :=
    isClosed_pathTrace_joint.measurableSet.compl.inter
      (measurableSet_eq_fun measurable_chordClosedIndex_joint measurable_const)
  change MeasurableSet (T ⁻¹' A)
  exact hA.preimage hT

private theorem measurable_terminalBridge_apply (μ : Measure PlanarPath) [SFinite μ] (h : ℝ) (x : ℂ)
    {A : Set PlanarPath} (hA : MeasurableSet A) :
    Measurable (fun z => bridgeLaw μ h x z A) := by
  have hMap : Measurable (fun b : ℂ × PlanarPath => bridgePath h x b.1 b.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun b : ℂ × PlanarPath =>
      (1 - (t : ℝ)) • x + (t : ℝ) • b.1 + Real.sqrt h • (b.2 t - (t : ℝ) • b.2 1))
    have hEval (s : unitInterval) : Measurable (fun b : ℂ × PlanarPath => b.2 s) :=
      (ContinuousMap.measurable_eval s).comp measurable_snd
    fun_prop
  let U := (fun b : ℂ × PlanarPath => bridgePath h x b.1 b.2) ⁻¹' A
  have hU : MeasurableSet U := hA.preimage hMap
  have hM := measurable_measure_prodMk_left (ν := μ) hU
  have hEq (z : ℂ) :
      bridgeLaw μ h x z A = μ ((fun v : PlanarPath => (z, v)) ⁻¹' U) := by
    have hSet : bridgePath h x z ⁻¹' A = (fun v : PlanarPath => (z, v)) ⁻¹' U := by
      ext v
      rfl
    calc
      _ = μ (bridgePath h x z ⁻¹' A) := by
        rw [bridgeLaw, Measure.map_apply (measurable_bridgePath h x z) hA]
      _ = _ := congrArg (fun s : Set PlanarPath => μ s) hSet
  simp_rw [hEq]
  exact hM

private theorem terminal_branchEvent_ae_indicator {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x y : ℂ} (hh : 0 < h) (hxy : x ≠ y) (k : ℤ)
    (S : Set ℂ) (hSub : S ⊆ principalEndpointDomain x y) :
    ∀ᵐ w ∂μ,
      (S ×ˢ terminalWindingAtom y k).indicator (fun _ => (1 : ℝ≥0∞))
        (translatedMotion h x w 1, translatedMotion h x w) =
      (liftedPolarBranch k ∩ recoverLiftedEndpoint x y ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞))
        (terminalLiftObservable h x y w) := by
  filter_upwards [translatedMotion_ae_avoids_point hμ hh hxy, hμ.startsAtZero] with w hw hw₀
  let v := translatedMotion h x w
  let z := v 1
  let l := chordClosedIndex v y
  let a := angularIncrement v y
  let p := (‖z - y‖, a)
  have hV₀ : v 0 = x := by simp [v, translatedMotion, motionPath, hw₀]
  have hA : a = bridgePhi x z y + (l : ℝ) * (2 * Real.pi) := by
    dsimp only [a]
    rw [angularIncrement_eq_arg_add_index _ _ hw, hV₀] <;> rfl
  have hR : recoverLiftedEndpoint x y p = z := by
    dsimp only [p]
    rw [hA, recoverLiftedEndpoint_add_turn, recoverLiftedEndpoint_principal hxy z]
  change (S ×ˢ terminalWindingAtom y k).indicator (fun _ => (1 : ℝ≥0∞)) (z, v) =
    (liftedPolarBranch k ∩ recoverLiftedEndpoint x y ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) p
  by_cases hz : z ∈ S
  · obtain ⟨hzy, hφ⟩ := hSub hz
    have hr : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzy)
    have hBranch : p ∈ liftedPolarBranch k ↔ l = k := by
      dsimp only [p]
      rw [hA]
      exact mem_liftedPolarBranch_iff hr hφ k l
    by_cases hl : l = k
    · rw [indicator_of_mem (show (z, v) ∈ S ×ˢ terminalWindingAtom y k from ⟨hz, hw, hl⟩),
        indicator_of_mem (show p ∈ liftedPolarBranch k ∩ recoverLiftedEndpoint x y ⁻¹' S from
          ⟨hBranch.mpr hl, by simpa only [mem_preimage, hR] using hz⟩)]
    · have hLeft : (z, v) ∉ S ×ˢ terminalWindingAtom y k := fun hv => hl hv.2.2
      have hRight : p ∉ liftedPolarBranch k ∩ recoverLiftedEndpoint x y ⁻¹' S :=
        fun hp => hl (hBranch.mp hp.1)
      rw [indicator_of_notMem hLeft, indicator_of_notMem hRight]
  · have hLeft : (z, v) ∉ S ×ˢ terminalWindingAtom y k := fun hv => hz hv.1
    have hRight : p ∉ liftedPolarBranch k ∩ recoverLiftedEndpoint x y ⁻¹' S := by
      intro hp
      apply hz
      simpa only [mem_preimage, hR] using hp.2
    rw [indicator_of_notMem hLeft, indicator_of_notMem hRight]

/-- For any measurable lifted density, disintegration identifies the product
of the kth conditional atom and heat density almost everywhere. -/
theorem ae_terminalWindingAtom_mul_heat_of_lifted {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x y : ℂ} (hh : 0 < h) (hxy : x ≠ y) (k : ℤ)
    {d : ℝ × ℝ → ℝ≥0∞} (hd : Measurable d)
    (hDensity : Measure.map (terminalLiftObservable h x y) μ =
      (volume : Measure (ℝ × ℝ)).withDensity d) :
    ∀ᵐ z ∂(volume : Measure ℂ).restrict (principalEndpointDomain x y),
      ENNReal.ofReal (heatKernel h x z) * bridgeLaw μ h x z (terminalWindingAtom y k) =
        densityOnEndpointBranch x y k d z := by
  let D := principalEndpointDomain x y
  let A := terminalWindingAtom y k
  let a (z : ℂ) := bridgeLaw μ h x z A
  let g (z : ℂ) := ENNReal.ofReal (heatKernel h x z)
  letI : IsProbabilityMeasure μ := hμ.probability
  have hA : MeasurableSet A := measurableSet_terminalWindingAtom y k
  have ha : Measurable a := measurable_terminalBridge_apply μ h x hA
  have hg : Measurable g := by unfold g heatKernel; fun_prop
  have hGaussian : Measure.map (fun z : ℂ => x + Real.sqrt h • z) (gaussianIncrement 1) =
      (volume : Measure ℂ).withDensity g := by
    simpa only [g, planarGaussianDensity, heatKernel, div_eq_mul_inv, mul_comm] using
      motion_terminal_gaussian_density hh x
  apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hg.mul ha)
    (measurable_densityOnEndpointBranch x y k hd)
  intro S hS _
  rw [Measure.restrict_restrict hS]
  let U := S ∩ D
  have hU : MeasurableSet U := hS.inter (measurableSet_principalEndpointDomain x y)
  let F := (U ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator (hU.prod hA)
  have hFibre (z : ℂ) : (∫⁻ v, F (z, v) ∂bridgeLaw μ h x z) = U.indicator a z := by
    by_cases hz : z ∈ U
    · have hFunc : (fun v => F (z, v)) = A.indicator (1 : PlanarPath → ℝ≥0∞) := by
        funext v
        by_cases hv : v ∈ A <;> simp [F, hz, hv]
      rw [hFunc, indicator_of_mem hz]
      exact lintegral_indicator_one hA
    · have hFunc : (fun v => F (z, v)) = (fun _ => (0 : ℝ≥0∞)) := by
        funext v
        simp [F, hz]
      rw [hFunc, lintegral_zero, indicator_of_notMem hz]
  have hDisint := lintegral_motion_terminal_joint hμ h x hF
  have hDisint' :
      (∫⁻ w, F (translatedMotion h x w 1, translatedMotion h x w) ∂μ) =
        ∫⁻ z, U.indicator a z ∂(volume : Measure ℂ).withDensity g := by
    rw [hGaussian] at hDisint
    simp_rw [hFibre] at hDisint
    exact hDisint
  let B := liftedPolarBranch k ∩ recoverLiftedEndpoint x y ⁻¹' U
  let G := B.indicator (fun _ => (1 : ℝ≥0∞))
  have hB : MeasurableSet B :=
    (measurableSet_liftedPolarBranch k).inter (hU.preimage (measurable_recoverLiftedEndpoint x y))
  have hG : Measurable G := measurable_const.indicator hB
  change (∫⁻ z in U, g z * a z) = ∫⁻ z in U, densityOnEndpointBranch x y k d z
  calc
    _ = ∫⁻ z, U.indicator a z ∂(volume : Measure ℂ).withDensity g := by
      rw [lintegral_withDensity_eq_lintegral_mul volume hg (ha.indicator hU), ← lintegral_indicator hU]
      apply lintegral_congr
      intro z
      by_cases hz : z ∈ U <;> simp [hz]
    _ = ∫⁻ w, F (translatedMotion h x w 1, translatedMotion h x w) ∂μ := hDisint'.symm
    _ = ∫⁻ w, G (terminalLiftObservable h x y w) ∂μ :=
      lintegral_congr_ae (terminal_branchEvent_ae_indicator hμ hh hxy k U inter_subset_right)
    _ = ∫⁻ p in B, d p := by
      rw [← lintegral_map hG (measurable_terminalLiftObservable h x y), hDensity]
      rw [show (∫⁻ p, G p ∂(volume : Measure (ℝ × ℝ)).withDensity d) =
        _ from lintegral_indicator_one hB, withDensity_apply d hB]
    _ = _ := lintegral_liftedBranch_eq_endpoint hxy k hd U hU

/-- The arbitrary-endpoint conditional bridge atom follows almost everywhere
on the literal off-chord domain from the exact lifted density. -/
theorem ae_bridgeWindingAtom_mul_heat_of_liftedDensity {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x y : ℂ} (hh : 0 < h) (hxy : x ≠ y) (k : ℤ)
    (hDensity : Measure.map (terminalLiftObservable h x y) μ =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p =>
        if 0 < p.1 then ENNReal.ofReal (p.1 * liftedEndpointDensity h ‖x - y‖ p.1 p.2) else 0)) :
    ∀ᵐ z ∂(volume : Measure ℂ).restrict {z | y ∉ segment ℝ x z},
      ENNReal.ofReal (heatKernel h x z) *
        bridgeLaw μ h x z {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k} =
      ENNReal.ofReal (liftedEndpointDensity h ‖x - y‖ ‖z - y‖
        (2 * Real.pi * (k : ℝ) + bridgePhi x z y)) := by
  let D := principalEndpointDomain x y
  let d (p : ℝ × ℝ) :=
    if 0 < p.1 then ENNReal.ofReal (p.1 * liftedEndpointDensity h ‖x - y‖ p.1 p.2) else 0
  have hd : Measurable d := measurable_liftedEndpointDensity_weight hh
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hAE := ae_terminalWindingAtom_mul_heat_of_lifted hμ hh hxy k hd hDensity
  have hDomain : ∀ᵐ z ∂(volume : Measure ℂ).restrict D, z ∈ D :=
    ae_restrict_mem (measurableSet_principalEndpointDomain x y)
  have hMain : ∀ᵐ z ∂(volume : Measure ℂ).restrict D,
      ENNReal.ofReal (heatKernel h x z) *
        bridgeLaw μ h x z {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k} =
      ENNReal.ofReal (liftedEndpointDensity h ‖x - y‖ ‖z - y‖
        (2 * Real.pi * (k : ℝ) + bridgePhi x z y)) := by
    filter_upwards [hAE, hDomain] with z hz hDz
    have hr : 0 < ‖z - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hDz.1)
    have hrE : ENNReal.ofReal ‖z - y‖ ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
    rw [densityOnEndpointBranch] at hz
    simp only [d, if_pos hr, ENNReal.ofReal_mul hr.le] at hz
    rw [mul_comm (ENNReal.ofReal ‖z - y‖), ENNReal.mul_div_cancel_right hrE ENNReal.ofReal_ne_top] at hz
    simpa only [terminalWindingAtom, mul_comm (k : ℝ), add_comm (bridgePhi x z y)] using hz
  have hSub : {z : ℂ | y ∉ segment ℝ x z} ⊆ D := by
    intro z hz
    exact mem_principalEndpointDomain_of_off_chord hz
  exact hMain.filter_mono (ae_mono (Measure.restrict_mono_set volume hSub))

/-- Taking real masses and dividing by the positive heat density gives the
conditional atom in the clipping convention of the stated lifted law. -/
theorem ae_bridgeWindingAtom_real_of_liftedDensity {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x y : ℂ} (hh : 0 < h) (hxy : x ≠ y) (k : ℤ)
    (hDensity : Measure.map (terminalLiftObservable h x y) μ =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p =>
        if 0 < p.1 then ENNReal.ofReal (p.1 * liftedEndpointDensity h ‖x - y‖ p.1 p.2) else 0)) :
    ∀ᵐ z ∂(volume : Measure ℂ).restrict {z | y ∉ segment ℝ x z},
      (bridgeLaw μ h x z).real {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k} =
        max (liftedEndpointDensity h ‖x - y‖ ‖z - y‖
          (2 * Real.pi * (k : ℝ) + bridgePhi x z y)) 0 / heatKernel h x z := by
  filter_upwards [ae_bridgeWindingAtom_mul_heat_of_liftedDensity hμ hh hxy k hDensity] with z hz
  have hHeat := heatKernel_pos hh x z
  have h := congrArg ENNReal.toReal hz
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hHeat.le, ENNReal.toReal_ofReal'] at h
  apply (eq_div_iff hHeat.ne').2
  simpa only [Measure.real, mul_comm (heatKernel _ _ _)] using h

#print axioms lintegral_liftedBranch_eq_endpoint
#print axioms ae_terminalWindingAtom_mul_heat_of_lifted
#print axioms ae_bridgeWindingAtom_mul_heat_of_liftedDensity
#print axioms ae_bridgeWindingAtom_real_of_liftedDensity

end BrownianWinding
