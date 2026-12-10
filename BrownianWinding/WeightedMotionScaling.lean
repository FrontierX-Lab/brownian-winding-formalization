import BrownianWinding.MotionRate
import BrownianWinding.OccupationMeasureFacts
import BrownianWinding.OccupationAsymptoticsCore
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

namespace BrownianWinding

open scoped BoundedContinuousFunction

open Filter MeasureTheory Set
open scoped ENNReal NNReal Pointwise Topology

/-- The spatial pullback of a test under the Brownian scaling map. -/
noncomputable def motionDilation (r : ℝ) : C(ℂ, ℂ) :=
  ⟨(r • ·), continuous_id.const_smul r⟩

theorem lipschitz_motionDilation (r : ℝ) : LipschitzWith ‖r‖₊ (motionDilation r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (r • x) (r • y) ≤ ‖r‖ * dist x y
  simp only [dist_eq_norm, ← smul_sub, norm_smul, le_refl]

/-- Positive dilation transports the weighted normalized sector integral
with the planar area factor h, for every signed level and convention. -/
theorem sectorMeasureIntegral_motionPath (c : Convention) {h : ℝ} (hh : 0 < h)
    (f : ℂ →ᵇ ℝ) (n : ℤ) (w : PlanarPath) :
    (∫ x, f x ∂sectorMeasure c (motionPath h w) n) =
      h * ∫ x, f.compContinuous (motionDilation (Real.sqrt h)) x ∂sectorMeasure c w n := by
  let r := Real.sqrt h
  have hr : 0 < r := Real.sqrt_pos.2 hh
  let g := f.compContinuous (motionDilation r)
  have hSet : sector c (motionPath h w) n = r • sector c w n := sector_motionPath_eq_smul w hh c n
  have hArea : (∫ x in sector c (motionPath h w) n, f x) = h * ∫ x in sector c w n, g x := by
    have hs := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℂ) (f : ℂ → ℝ) (sector c w n) hr
    rw [Complex.finrank_real_complex, Real.sq_sqrt hh.le, smul_eq_mul, ← hSet] at hs
    change (∫ x in sector c w n, g x) = h⁻¹ * ∫ x in sector c (motionPath h w) n, f x at hs
    rw [hs, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  have hNorm : ENNReal.toReal (ENNReal.ofReal (2 * Real.pi * (n : ℝ) ^ 2)) =
      2 * Real.pi * (n : ℝ) ^ 2 := ENNReal.toReal_ofReal (by positivity)
  change (∫ x, f x ∂sectorMeasure c (motionPath h w) n) =
    h * ∫ x, g x ∂sectorMeasure c w n
  rw [sectorMeasure, sectorMeasure, integral_smul_measure, integral_smul_measure, hNorm,
    smul_eq_mul, smul_eq_mul, hArea]
  ring

/-- Occupation rescales by the same time factor h and the same spatial
pullback as the sector integral. -/
theorem occupationMeasureIntegral_motionPath {h : ℝ} (hh : 0 < h)
    (f : ℂ →ᵇ ℝ) (w : PlanarPath) :
    (∫ x, f x ∂occupationMeasure h (motionPath h w)) =
      h * ∫ x, f.compContinuous (motionDilation (Real.sqrt h)) x ∂occupationMeasure 1 w := by
  rw [occupation_integral_time, occupation_integral_time, ENNReal.toReal_ofReal hh.le,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_mul] <;> rfl

theorem weightedSectorError_motionPath (c : Convention) {h : ℝ} (hh : 0 < h)
    (f : ℂ →ᵇ ℝ) (n : ℤ) (w : PlanarPath) :
    weightedSectorError c h f n (motionPath h w) =
      h * weightedSectorError c 1 (f.compContinuous (motionDilation (Real.sqrt h))) n w := by
  unfold weightedSectorError
  rw [sectorMeasureIntegral_motionPath c hh f n w, occupationMeasureIntegral_motionPath hh f w, mul_sub]

/-- Brownian scaling by a positive duration is a measurable equivalence on
the normalized-time path space. -/
noncomputable def motionPathMeasurableEquiv {h : ℝ} (hh : 0 < h) : PlanarPath ≃ᵐ PlanarPath where
  toFun := motionPath h
  invFun := fun w => (Real.sqrt h)⁻¹ • w
  left_inv := by
    intro w
    have hR := (Real.sqrt_pos.2 hh).ne'
    have hPath : motionPath h w = Real.sqrt h • w := by
      ext t
      rfl
    change (Real.sqrt h)⁻¹ • motionPath h w = w
    rw [hPath, smul_smul, inv_mul_cancel₀ hR, one_smul]
  right_inv := by
    intro w
    have hR := (Real.sqrt_pos.2 hh).ne'
    have hPath (v : PlanarPath) : motionPath h v = Real.sqrt h • v := by
      ext t
      rfl
    change motionPath h ((Real.sqrt h)⁻¹ • w) = w
    rw [hPath, smul_smul, mul_inv_cancel₀ hR, one_smul]
  measurable_toFun := measurable_motionPath h
  measurable_invFun := measurable_id.const_smul _

/-- Preserve the fixed-test rate under duration scaling while allowing the
Lipschitz constant to change with the spatial pullback. -/
theorem weightedSectorRate_motionPath {μ : Measure PlanarPath} (c : Convention)
    {h : ℝ} (hh : 0 < h) (f : ℂ →ᵇ ℝ) (L : ℝ≥0) (hLip : LipschitzWith L f)
    (hUnit : ∀ (g : ℂ →ᵇ ℝ) (L' : ℝ≥0), LipschitzWith L' g →
      HasSectorRate μ (weightedSectorError c 1 g)) :
    HasSectorRate (Measure.map (motionPath h) μ) (weightedSectorError c h f) := by
  let g := f.compContinuous (motionDilation (Real.sqrt h))
  have hg : LipschitzWith (L * ‖Real.sqrt h‖₊) g := hLip.comp (lipschitz_motionDilation (Real.sqrt h))
  exact hasSectorRate_map_scale (motionPath h) (measurable_motionPath h) (weightedSectorError c 1 g)
    (weightedSectorError c h f) (measurable_weightedSectorError c h f) hh
    (fun n w => weightedSectorError_motionPath c hh f n w) (hUnit g _ hg)

/-- Carry the single full-probability event for all bounded continuous
tests to every fixed positive duration by the invertible path scaling. -/
theorem hasOccupationAsymptotics_motionPath {μ : Measure PlanarPath} (c : Convention)
    {h : ℝ} (hh : 0 < h) (hUnit : HasOccupationAsymptotics μ c 1) :
    HasOccupationAsymptotics (Measure.map (motionPath h) μ) c h := by
  refine ⟨?_, fun f L hL => weightedSectorRate_motionPath c hh f L hL hUnit.2⟩
  have hEmb : MeasurableEmbedding (motionPath h) := (motionPathMeasurableEquiv hh).measurableEmbedding
  apply hEmb.ae_map_iff.2
  filter_upwards [hUnit.1] with w hw
  intro f
  let g := f.compContinuous (motionDilation (Real.sqrt h))
  have hLimit := (hw g).const_mul h
  simpa only [sectorMeasureIntegral_motionPath c hh f, occupationMeasureIntegral_motionPath hh f] using hLimit

#print axioms hasOccupationAsymptotics_motionPath

end BrownianWinding
