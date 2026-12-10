import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

/-- The closed distance tube of radius r about a straight segment. -/
def segmentTube (a b : ℂ) (r : ℝ) : Set ℂ :=
  {w | ∃ u ∈ segment ℝ a b, dist w u ≤ r}

private def horizontalTubeRectangle (l r : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Icc 0 l ×ˢ Icc (-r) r)

private def leftTubeCap (r : ℝ) : Set ℂ :=
  Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | z.re < 0}

private def rightTubeCap (r : ℝ) : Set ℂ :=
  Metric.closedBall (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.re}

private theorem horizontalTube_subset {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    segmentTube (0 : ℂ) (l : ℂ) r ⊆ horizontalTubeRectangle l r ∪
      (leftTubeCap r ∪ (fun z : ℂ => z - (l : ℂ)) ⁻¹' rightTubeCap r) := by
  rintro w ⟨q, hq, hdist⟩
  rw [segment_eq_image] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have htq : t • (l : ℂ) = ((t * l : ℝ) : ℂ) := by
    rw [Complex.real_smul, Complex.ofReal_mul]
  simp only [smul_zero, zero_add, htq, dist_eq_norm] at hdist
  have hL : 0 ≤ t * l := mul_nonneg ht.1 hl
  have hU : t * l ≤ l := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hl]
  have hIm : |w.im| ≤ r := by
    have h := Complex.abs_im_le_norm (w - ((t * l : ℝ) : ℂ))
    simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using h.trans hdist
  have hDistSq := (sq_le_sq₀ (norm_nonneg _) hr).2 hdist
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, sub_zero] at hDistSq
  rcases lt_or_ge w.re 0 with hleft | hleft
  · right
    left
    refine ⟨?_, hleft⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (sq_le_sq₀ (norm_nonneg _) hr).1
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hDistSq, sq_nonneg (t * l), mul_nonneg (neg_nonneg.mpr hleft.le) hL]
  rcases le_or_gt w.re l with hright | hright
  · left
    exact ⟨⟨hleft, hright⟩, abs_le.mp hIm⟩
  · right
    right
    change w - (l : ℂ) ∈ rightTubeCap r
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      apply (sq_le_sq₀ (norm_nonneg _) hr).1
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
        Complex.sub_im, Complex.ofReal_im, sub_zero]
      nlinarith only [hDistSq, sq_nonneg (l - t * l),
        mul_nonneg (sub_nonneg.mpr hright.le) (sub_nonneg.mpr hU)]
    · change 0 ≤ (w - (l : ℂ)).re
      rw [Complex.sub_re, Complex.ofReal_re]
      exact sub_nonneg.mpr hright.le

private theorem volume_horizontalTubeRectangle {l r : ℝ} (hl : 0 ≤ l) :
    volume (horizontalTubeRectangle l r) = ENNReal.ofReal (2 * r * l) := by
  unfold horizontalTubeRectangle
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
      (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul hl]
  congr 1
  ring

private theorem volume_tubeCaps (r : ℝ) :
    volume (leftTubeCap r) + volume (rightTubeCap r) =
      volume (Metric.closedBall (0 : ℂ) r) := by
  have hd : Disjoint (leftTubeCap r) (rightTubeCap r) := by
    apply Set.disjoint_left.mpr
    intro z h₁ h₂
    exact (not_lt_of_ge (show 0 ≤ z.re from h₂.2)) (show z.re < 0 from h₁.2)
  have hm : MeasurableSet (rightTubeCap r) :=
    Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_Ici.preimage Complex.continuous_re.measurable)
  rw [← measure_union hd hm]
  congr 1
  ext z
  change (z ∈ Metric.closedBall 0 r ∧ z.re < 0) ∨
    (z ∈ Metric.closedBall 0 r ∧ 0 ≤ z.re) ↔ z ∈ Metric.closedBall 0 r
  exact ⟨fun h => h.elim And.left And.left,
    fun hz => (lt_or_ge z.re 0).imp (And.intro hz) (And.intro hz)⟩

private theorem volume_horizontalTube_le {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    volume (segmentTube (0 : ℂ) (l : ℂ) r) ≤
      ENNReal.ofReal (2 * r * l) + volume (Metric.closedBall (0 : ℂ) r) := by
  let lower := leftTubeCap r
  let upper := rightTubeCap r
  let translate : ℂ → ℂ := fun z => z - (l : ℂ)
  have hp : MeasurePreserving translate (volume : Measure ℂ) volume :=
    measurePreserving_sub_right volume _
  calc
    _ ≤ volume (horizontalTubeRectangle l r ∪ (lower ∪ translate ⁻¹' upper)) :=
      measure_mono (horizontalTube_subset hl hr)
    _ ≤ volume (horizontalTubeRectangle l r) + (volume lower + volume upper) :=
      (measure_union_le _ _).trans (add_le_add le_rfl
        ((measure_union_le _ _).trans (add_le_add le_rfl (hp.measure_preimage_le upper))))
    _ = _ := by rw [volume_horizontalTubeRectangle hl, volume_tubeCaps r]

/-- A straight segment's tube has area at most its surrounding rectangle plus one disc. -/
theorem volume_segmentTube_le {r : ℝ} (hr : 0 ≤ r) (a b : ℂ) :
    volume (segmentTube a b r) ≤
      ENNReal.ofReal (2 * r * ‖b - a‖) + volume (Metric.closedBall (0 : ℂ) r) := by
  by_cases hab : a = b
  · subst b
    let translate : ℂ → ℂ := fun z => z - a
    have hp : MeasurePreserving translate (volume : Measure ℂ) volume :=
      measurePreserving_sub_right volume _
    have hSub : segmentTube a a r ⊆ translate ⁻¹' Metric.closedBall (0 : ℂ) r := by
      rintro z ⟨y, hy, hz⟩
      rw [segment_same, Set.mem_singleton_iff] at hy
      subst y
      simpa only [mem_preimage, translate, Metric.mem_closedBall, dist_zero_right,
        dist_eq_norm, sub_zero] using hz
    simp only [sub_self, norm_zero, mul_zero, ENNReal.ofReal_zero, zero_add]
    exact (measure_mono hSub).trans (hp.measure_preimage_le _)
  have hDiff : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let l : ℝ := ‖b - a‖
  let u : Circle := ⟨(l : ℂ) / (b - a), by
    change (l : ℂ) / (b - a) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (b - a))]
    exact div_self (norm_ne_zero_iff.mpr hDiff)⟩
  let e : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { DistribMulAction.toLinearEquiv ℝ ℂ u with
      norm_map' := fun w => by
        change ‖(u : ℂ) * w‖ = ‖w‖
        rw [norm_mul, Circle.norm_coe, one_mul] }
  let f (w : ℂ) : ℂ := e (w - a)
  have hp : MeasurePreserving f (volume : Measure ℂ) volume :=
    e.measurePreserving.comp (measurePreserving_sub_right volume a)
  have hb : e (b - a) = (l : ℂ) := by
    change ((l : ℂ) / (b - a)) * (b - a) = (l : ℂ)
    exact div_mul_cancel₀ _ hDiff
  have hSub : segmentTube a b r ⊆ f ⁻¹' segmentTube (0 : ℂ) (l : ℂ) r := by
    rintro z ⟨v, hv, hd⟩
    change ∃ w ∈ segment ℝ (0 : ℂ) (l : ℂ), dist (f z) w ≤ r
    refine ⟨f v, ?_, ?_⟩
    · rw [segment_eq_image'] at hv ⊢
      rcases hv with ⟨t, ht, rfl⟩
      refine ⟨t, ht, ?_⟩
      change (0 : ℂ) + t • ((l : ℂ) - 0) = e (a + t • (b - a) - a)
      rw [add_sub_cancel_left, map_smul, hb, sub_zero, zero_add]
    · change dist (e (z - a)) (e (v - a)) ≤ r
      rw [e.isometry.dist_eq, dist_eq_norm,
        show z - a - (v - a) = z - v by abel]
      simpa only [dist_eq_norm] using hd
  exact (measure_mono hSub).trans
    ((hp.measure_preimage_le _).trans (volume_horizontalTube_le (norm_nonneg _) hr))

end BrownianWinding
