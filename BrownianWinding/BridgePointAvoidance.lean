import BrownianWinding.WienerPointAvoidance
import BrownianWinding.WienerLinearDrift
import BrownianWinding.WienerPrefixIndependence
import BrownianWinding.PathContinuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem measurableSet_point_avoidance {α : Type*} [MeasurableSpace α]
    {f : α → PlanarPath} (hf : Measurable f) (y : ℂ) :
    MeasurableSet {p | y ∉ pathTrace (f p)} :=
  isOpen_admissiblePoint.measurableSet.preimage (hf.prodMk measurable_const)

private theorem clippedTime_one (s : unitInterval) : clippedTime s 1 = s :=
  Subtype.ext (min_eq_right s.2.2)

/-- Compute the pinned prefix from a prefix of the free path and its full terminal value. -/
private noncomputable def pinnedPrefix (s : unitInterval) (h : ℝ) (x z : ℂ)
    (p : PlanarPath × ℂ) : PlanarPath :=
  ⟨fun t => let u := clippedTime s t
    (1 - (u : ℝ)) • x + (u : ℝ) • z + Real.sqrt h • (p.1 t - (u : ℝ) • p.2), by
      have := continuous_clippedTime s
      fun_prop⟩

private theorem measurable_pinnedPrefix (s : unitInterval) (h : ℝ) (x z : ℂ) :
    Measurable (pinnedPrefix s h x z) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro t
  let u := clippedTime s t
  change Measurable (fun p : PlanarPath × ℂ =>
    (1 - (u : ℝ)) • x + (u : ℝ) • z + Real.sqrt h • (p.1 t - (u : ℝ) • p.2))
  have hEval : Measurable (fun p : PlanarPath × ℂ => p.1 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_fst
  have hTerminal : Measurable (fun p : PlanarPath × ℂ => (u : ℝ) • p.2) :=
    measurable_snd.const_smul (u : ℝ)
  exact measurable_const.add ((hEval.sub hTerminal).const_smul (Real.sqrt h))

private theorem pinnedPrefix_eq_drift (s : unitInterval) {h : ℝ} (hh : 0 < h)
    (x z a : ℂ) (w : PlanarPath) :
    pinnedPrefix s h x z (clippedPrefix s w, a) =
      clippedPrefix s (translatedMotion h x (addLinearDrift ((Real.sqrt h)⁻¹ • (z - x) - a) w)) := by
  ext t
  let u := (clippedTime s t : ℝ)
  let H := Real.sqrt h
  let b := H⁻¹ • (z - x)
  have hb : H • b = z - x := by
    dsimp only [b]
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hh).ne', one_smul]
  change (1 - u) • x + u • z + H • (w (clippedTime s t) - u • a) =
    x + H • (u • (b - a) + w (clippedTime s t))
  have hComm (v : ℂ) : H • (u • v) = u • (H • v) := smul_comm H u v
  rw [smul_add H (u • (b - a)) (w (clippedTime s t)), hComm (b - a), smul_sub H b a, hb,
    smul_sub u (z - x) (H • a), smul_sub u z x, sub_smul, one_smul,
    smul_sub H (w (clippedTime s t)) (u • a), hComm a]
  abel

/-- The free prefix and terminal value have a joint law absolutely continuous
with respect to the prefix law times planar Lebesgue measure. -/
private theorem prefix_terminal_joint_ac {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (s : unitInterval) (hs : (s : ℝ) < 1) :
    μ.map (fun w : PlanarPath => (clippedPrefix s w, w 1)) ≪
      (μ.map (clippedPrefix s)).prod (volume : Measure ℂ) := by
  letI := hμ.probability
  let P := clippedPrefix s
  let ρ := μ.map P
  let D (w : PlanarPath) := w 1 - w s
  let d : ℝ≥0 := ⟨(1 : ℝ) - (s : ℝ), sub_nonneg.mpr hs.le⟩
  let γ := gaussianIncrement d
  let T := fun p : PlanarPath × ℂ => (p.1, p.1 1 + p.2)
  have hP : Measurable P := measurable_clippedPrefix s
  have hD : Measurable D := (ContinuousMap.measurable_eval 1).sub (ContinuousMap.measurable_eval s)
  haveI : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  have hd : d ≠ 0 := by
    intro he
    have h := congrArg NNReal.toReal he
    change (1 : ℝ) - (s : ℝ) = 0 at h
    linarith
  have hγ : γ ≪ (volume : Measure ℂ) := by
    rw [show γ = gaussianIncrement d from rfl, gaussianIncrement_density _ hd]
    exact withDensity_absolutelyContinuous _ _
  have hLawD : μ.map D = γ := hμ.gaussianIncrements s 1 s.2.2
  haveI : IsProbabilityMeasure γ := by
    rw [← hLawD]
    exact (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 inferInstance
  have hJoint : μ.map (fun w => (P w, D w)) = ρ.prod γ := by
    simpa only [ρ, hLawD] using
      (wiener_clippedPrefix_indep_lastIncrement hμ s).map_prod_eq_prod_map_map hP.aemeasurable hD.aemeasurable
  have hEval : Measurable (fun p : PlanarPath × ℂ => p.1 1 + p.2) :=
    ((ContinuousMap.measurable_eval 1).comp measurable_fst).add measurable_snd
  have hShear : MeasurePreserving T (ρ.prod (volume : Measure ℂ)) (ρ.prod (volume : Measure ℂ)) :=
    (MeasurePreserving.id ρ).skew_product (g := fun w a => w 1 + a) hEval
      (Filter.Eventually.of_forall fun w =>
        (measurePreserving_add_left (volume : Measure ℂ) (w 1)).map_eq)
  have hReform : T ∘ (fun w => (P w, D w)) = fun w => (P w, w 1) := by
    funext w
    change (P w, w (clippedTime s 1) + (w 1 - w s)) = (P w, w 1)
    apply Prod.ext
    · rfl
    · change w (clippedTime s 1) + (w 1 - w s) = w 1
      rw [clippedTime_one]
      abel
  have hAC := ((Measure.AbsolutelyContinuous.rfl : ρ ≪ ρ).prod hγ).map hShear.measurable
  rw [← hJoint, Measure.map_map hShear.measurable (hP.prodMk hD), hReform, hShear.map_eq] at hAC
  exact hAC

/-- Up to any strict cutoff, the bridge law is absolutely continuous with
respect to motion of the same duration from the same start. -/
theorem bridgeLaw_clippedPrefix_absolutelyContinuous_translatedMotion
    {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) (x z : ℂ) (s : unitInterval) (hs : (s : ℝ) < 1) :
    (bridgeLaw μ h x z).map (clippedPrefix s) ≪
      μ.map (clippedPrefix s ∘ translatedMotion h x) := by
  letI := hμ.probability
  let P := clippedPrefix s
  let ρ := μ.map P
  let F := pinnedPrefix s h x z
  let G (a : ℂ) (p : PlanarPath) := F (p, a)
  let T := P ∘ translatedMotion h x
  let J (w : PlanarPath) := (P w, w 1)
  have hP : Measurable P := measurable_clippedPrefix s
  have hF : Measurable F := measurable_pinnedPrefix s h x z
  have hG (a : ℂ) : Measurable (G a) := hF.comp (measurable_id.prodMk measurable_const)
  have hT : Measurable T := hP.comp (measurable_translatedMotion h x)
  have hJ : Measurable J := hP.prodMk (ContinuousMap.measurable_eval 1)
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  have hSlice (a : ℂ) : ρ.map (G a) ≪ μ.map T := by
    let u : ℂ := (Real.sqrt h)⁻¹ • (z - x) - a
    let drift := addLinearDrift u
    have hDrift : Measurable drift :=
      measurable_addLinearDrift.comp (measurable_const.prodMk measurable_id)
    have hFactor : G a ∘ P = T ∘ drift := funext (pinnedPrefix_eq_drift s hh x z a)
    change (μ.map P).map (G a) ≪ μ.map T
    rw [Measure.map_map (hG a) hP, hFactor, ← Measure.map_map hT hDrift]
    exact (wiener_addLinearDrift_absolutelyContinuous hμ u).map hT
  have hBridge : (bridgeLaw μ h x z).map P = (μ.map J).map F := by
    rw [bridgeLaw, Measure.map_map hP (measurable_bridgePath h x z), Measure.map_map hF hJ] <;> rfl
  refine Measure.AbsolutelyContinuous.mk fun A hA hNull => ?_
  change μ.map T A = 0 at hNull
  have hProdNull : (ρ.prod (volume : Measure ℂ)) (F ⁻¹' A) = 0 := by
    rw [Measure.prod_apply_symm (hA.preimage hF)]
    have hRow (a : ℂ) : ρ ((fun p : PlanarPath => (p, a)) ⁻¹' (F ⁻¹' A)) = 0 := by
      rw [← Set.preimage_comp]
      change ρ (G a ⁻¹' A) = 0
      rw [← Measure.map_apply (hG a) hA]
      exact hSlice a hNull
    simp_rw [hRow, lintegral_zero]
  change (bridgeLaw μ h x z).map P A = 0
  rw [hBridge, Measure.map_apply hF hA]
  exact (prefix_terminal_joint_ac hμ s hs) hProdNull

/-- A proper prefix of a bridge misses each point distinct from its start. -/
theorem bridgePath_clippedPrefix_ae_avoids_point {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) {x z y : ℂ} (hxy : x ≠ y) (s : unitInterval) (hs : (s : ℝ) < 1) :
    ∀ᵐ w ∂μ, y ∉ pathTrace (clippedPrefix s (bridgePath h x z w)) := by
  have hSet : MeasurableSet {p : PlanarPath | y ∉ pathTrace p} :=
    measurableSet_point_avoidance measurable_id y
  have hP := measurable_clippedPrefix s
  have hMotion := measurable_translatedMotion h x
  have hRef : ∀ᵐ p ∂μ.map (clippedPrefix s ∘ translatedMotion h x), y ∉ pathTrace p := by
    apply (ae_map_iff (hP.comp hMotion).aemeasurable hSet).2
    filter_upwards [translatedMotion_ae_avoids_point hμ hh hxy] with w hw
    rintro ⟨t, ht⟩
    exact hw ⟨clippedTime s t, ht⟩
  have hGood := (bridgeLaw_clippedPrefix_absolutelyContinuous_translatedMotion hμ hh x z s hs).ae_le hRef
  have hBridge := measurable_bridgePath h x z
  rw [bridgeLaw, Measure.map_map hP hBridge] at hGood
  exact (ae_map_iff (hP.comp hBridge).aemeasurable hSet).1 hGood

/-- For distinct endpoints and observation point, the Brownian bridge almost
surely avoids that observation point along its entire continuous trace. -/
theorem bridgeLaw_ae_avoids_point {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} (hh : 0 < h) {x z y : ℂ} (hxy : x ≠ y) (hzy : z ≠ y) :
    ∀ᵐ w ∂bridgeLaw μ h x z, y ∉ pathTrace w := by
  unfold bridgeLaw
  apply (ae_map_iff (measurable_bridgePath h x z).aemeasurable
    (measurableSet_point_avoidance measurable_id y)).2
  let cutoff (j : ℕ) : unitInterval :=
    ⟨(j : ℝ) / ((j : ℝ) + 1), ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩⟩
  have hlt (j : ℕ) : (cutoff j : ℝ) < 1 := by
    change (j : ℝ) / ((j : ℝ) + 1) < 1
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hAll : ∀ᵐ w ∂μ, ∀ j, y ∉ pathTrace (clippedPrefix (cutoff j) (bridgePath h x z w)) :=
    ae_all_iff.2 (fun j => bridgePath_clippedPrefix_ae_avoids_point hμ hh hxy (cutoff j) (hlt j))
  filter_upwards [hAll] with w hw
  rintro ⟨t, ht⟩
  by_cases he : t = 1
  · exact hzy (by simpa [he] using ht)
  have ht1 : (t : ℝ) < 1 := t.2.2.lt_of_ne (fun h => he (Subtype.ext h))
  obtain ⟨j, hj⟩ := exists_nat_gt ((t : ℝ) / (1 - (t : ℝ)))
  have hb := (div_lt_iff₀ (sub_pos.mpr ht1)).1 hj
  have htj : t ≤ cutoff j := by
    change (t : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1)
    exact (le_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 1)).2 (by nlinarith only [hb])
  apply hw j
  refine ⟨t, ?_⟩
  change bridgePath h x z w (clippedTime (cutoff j) t) = y
  rw [clippedTime_eq_of_le htj]
  exact ht

#print axioms bridgeLaw_clippedPrefix_absolutelyContinuous_translatedMotion
#print axioms bridgePath_clippedPrefix_ae_avoids_point
#print axioms bridgeLaw_ae_avoids_point

end BrownianWinding
