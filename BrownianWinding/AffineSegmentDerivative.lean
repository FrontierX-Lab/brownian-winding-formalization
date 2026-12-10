import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.GCongr

namespace BrownianWinding

open Filter Set

/-- Differentiating along an affine line evaluates the ambient iterated
derivative on repeated copies of the direction. -/
theorem iteratedDeriv_affineSegment {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {m : ℕ} {a d : X} {u : ℝ}
    (hf : ContDiffAt ℝ m f (a + u • d)) :
    iteratedDeriv m (fun t : ℝ => f (a + t • d)) u =
      iteratedFDeriv ℝ m f (a + u • d) (fun _ => d) := by
  let G : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let F (z : X) := f (a + z)
  have hTranslate : ContDiff ℝ m (fun z : X => a + z) := ContDiff.add contDiff_const contDiff_id
  have hF : ContDiffAt ℝ m F (G u) := hf.comp (G u) hTranslate.contDiffAt
  obtain ⟨N, hN, hFon⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUN, hU, hu⟩ := mem_nhds_iff.1 hN
  have hPre : IsOpen (G ⁻¹' U) := hU.preimage G.continuous
  have hComp : ContDiffAt ℝ m (F ∘ G) u := hF.comp u G.contDiff.contDiffAt
  have h := G.iteratedFDerivWithin_comp_right (hFon.mono hUN) hU.uniqueDiffOn hPre.uniqueDiffOn hu
    (i := m) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hPre.uniqueDiffOn hComp hu,
    iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn hF hu] at h
  change iteratedFDeriv ℝ m (F ∘ G) u (fun _ => 1) = _
  rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDeriv ℝ m (fun z : X => f (a + z)) (G u) (fun _ => G 1) = _
  rw [iteratedFDeriv_comp_add_left]
  simp [G]

/-- The endpoint derivatives within the unit segment are the ambient derivatives
when the chart is smooth on both sides of the endpoint. -/
theorem iteratedDerivWithin_affineSegment_zero {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → E} {m : ℕ} {a d : X} (hf : ContDiffAt ℝ m f a) :
    iteratedDerivWithin m (fun t : ℝ => f (a + t • d)) (Icc 0 1) 0 =
      iteratedFDeriv ℝ m f a (fun _ => d) := by
  have hAt : ContDiffAt ℝ m f (a + (0 : ℝ) • d) := by simpa using hf
  have hLine : ContDiff ℝ m (fun t : ℝ => a + t • d) :=
    ContDiff.add contDiff_const (ContDiff.smul_const contDiff_id d)
  have hComp : ContDiffAt ℝ m (fun t : ℝ => f (a + t • d)) 0 := hAt.comp 0 hLine.contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hComp (by simp)]
  simpa using iteratedDeriv_affineSegment hAt

/-- Compactness controls every affine directional derivative uniformly
by the corresponding power of the direction's norm. -/
theorem exists_uniform_affineSegment_derivative_bound
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set X} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : X → E} (m : ℕ) (hf : ContDiffOn ℝ m f U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a d : X,
      (∀ u ∈ Icc (0 : ℝ) 1, a + u • d ∈ K) →
      ContDiffOn ℝ m (fun t : ℝ => f (a + t • d)) (Icc 0 1) ∧
        ∀ u ∈ Icc (0 : ℝ) 1,
          ‖iteratedDerivWithin m (fun t : ℝ => f (a + t • d)) (Icc 0 1) u‖ ≤ C * ‖d‖ ^ m := by
  have hDerivCont : ContinuousOn (iteratedFDeriv ℝ m f) U := by
    refine (hf.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr ?_
    intro u hu
    exact (iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn
      ((hf u hu).contDiffAt (hU.mem_nhds hu)) hu).symm
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hDerivCont.norm.mono hKU)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro a d hLine
  let g (t : ℝ) := a + t • d
  have hg : ContDiff ℝ m g := ContDiff.add contDiff_const (ContDiff.smul_const contDiff_id d)
  have hAt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ m f (g u) :=
    (hf _ (hKU (hLine u hu))).contDiffAt (hU.mem_nhds (hKU (hLine u hu)))
  refine ⟨hf.comp hg.contDiffOn (fun u hu => hKU (hLine u hu)), ?_⟩
  intro u hu
  have hPath : ContDiffAt ℝ m (fun t : ℝ => f (a + t • d)) u := (hAt u hu).comp u hg.contDiffAt
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hPath hu,
    iteratedDeriv_affineSegment (hAt u hu)]
  have hNorm : ‖iteratedFDeriv ℝ m f (a + u • d)‖ ≤ max C 0 :=
    (hC ⟨a + u • d, hLine u hu, rfl⟩).trans (le_max_left _ _)
  calc
    _ ≤ ‖iteratedFDeriv ℝ m f (a + u • d)‖ * ∏ _ : Fin m, ‖d‖ :=
      (iteratedFDeriv ℝ m f (a + u • d)).le_opNorm _
    _ ≤ _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; gcongr

#print axioms iteratedDeriv_affineSegment
#print axioms exists_uniform_affineSegment_derivative_bound

end BrownianWinding
