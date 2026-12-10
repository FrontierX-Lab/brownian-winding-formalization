import BrownianWinding.BridgeKernel
import BrownianWinding.BridgeMarginal
import BrownianWinding.EndpointLaw
import BrownianWinding.GaussianHeatDensity
import BrownianWinding.MeshCore
import BrownianWinding.WienerLawTools
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

/-- Affine parameterization of the time interval with endpoints `a` and `b`. -/
noncomputable def affineUnitTime (a b s : unitInterval) : unitInterval :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    have hs : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.property.2
    refine ⟨add_nonneg (mul_nonneg hs a.property.1) (mul_nonneg s.property.1 b.property.1), ?_⟩
    calc
      _ ≤ (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left a.property.2 hs)
          (mul_le_mul_of_nonneg_left b.property.2 s.property.1)
      _ = 1 := by ring⟩

theorem coe_affineUnitTime (a b s : unitInterval) :
    (affineUnitTime a b s : ℝ) = (a : ℝ) + ((b : ℝ) - (a : ℝ)) * (s : ℝ) := by
  change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) = _
  ring

@[simp] theorem affineUnitTime_zero (a b : unitInterval) : affineUnitTime a b 0 = a := by
  apply Subtype.ext
  simp [affineUnitTime]

@[simp] theorem affineUnitTime_one (a b : unitInterval) : affineUnitTime a b 1 = b := by
  apply Subtype.ext
  simp [affineUnitTime]

theorem continuous_affineUnitTime (a b : unitInterval) : Continuous (affineUnitTime a b) := by
  apply Continuous.subtype_mk
  fun_prop

theorem monotone_affineUnitTime {a b : unitInterval} (hab : a ≤ b) :
    Monotone (affineUnitTime a b) := by
  intro s t hst
  change (affineUnitTime a b s : ℝ) ≤ (affineUnitTime a b t : ℝ)
  simp only [coe_affineUnitTime]
  exact add_le_add (le_refl (a : ℝ))
    (mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ (t : ℝ) from hst)
      (sub_nonneg.mpr (show (a : ℝ) ≤ (b : ℝ) from hab)))

/-- The increment from `a` to the moving affine time, scaled to unit duration. -/
noncomputable def localWienerPath (a b : unitInterval) (w : PlanarPath) : PlanarPath :=
  ⟨fun s => (Real.sqrt ((b : ℝ) - (a : ℝ)))⁻¹ • (w (affineUnitTime a b s) - w a), by
    have := continuous_affineUnitTime a b
    fun_prop⟩

theorem measurable_localWienerPath (a b : unitInterval) : Measurable (localWienerPath a b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  change Measurable
    (fun w : PlanarPath => (Real.sqrt ((b : ℝ) - (a : ℝ)))⁻¹ •
      (w (affineUnitTime a b s) - w a))
  exact ((ContinuousMap.measurable_eval (Y := ℂ) (affineUnitTime a b s)).sub
    (ContinuousMap.measurable_eval (Y := ℂ) a)).const_smul
      ((Real.sqrt ((b : ℝ) - (a : ℝ)))⁻¹)

private theorem iIndepFun_map_iff' {Ω Ω' E ι : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → Ω'} (hf : Measurable f)
    {X : ι → Ω' → E} (hX : ∀ i, Measurable (X i)) :
    iIndepFun X (μ.map f) ↔ iIndepFun (fun i => X i ∘ f) μ := by
  have : IsProbabilityMeasure (μ.map f) := inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable),
    iIndepFun_iff_map_fun_eq_pi_map (fun i => ((hX i).comp hf).aemeasurable),
    Measure.map_map (Measurable.of_eval hX) hf]
  have hMaps (i : ι) : Measure.map (X i) (Measure.map f μ) = Measure.map (X i ∘ f) μ :=
    Measure.map_map (hX i) hf
  simp_rw [hMaps] <;> rfl

/-- A rescaled proper subinterval of an actual Wiener path again has the Wiener law. -/
theorem localWienerPath_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {a b : unitInterval} (hab : a < b) : Measure.map (localWienerPath a b) μ = μ := by
  have := hμ.probability
  let d : ℝ := (b : ℝ) - (a : ℝ)
  let c : ℝ := (Real.sqrt d)⁻¹
  have hd : 0 < d := sub_pos.mpr hab
  have hc : c ^ 2 * d = 1 := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
  have hf : Measurable (localWienerPath a b) := measurable_localWienerPath a b
  refine planarWienerLaw_unique ?_ hμ
  have hP : IsProbabilityMeasure (μ.map (localWienerPath a b)) := inferInstance
  refine ⟨hP, ?_, ?_, ?_⟩
  · rw [ae_map_iff hf.aemeasurable (measurableSet_eq_fun
        (ContinuousMap.measurable_eval 0) measurable_const)]
    exact Filter.Eventually.of_forall fun w => by simp [localWienerPath]
  · intro m t ht
    let X (i : Fin m) (w : PlanarPath) := w (t i.succ) - w (t i.castSucc)
    have hX (i : Fin m) : Measurable (X i) :=
      (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)
    apply (iIndepFun_map_iff' hf hX).2
    have hInd := (hμ.indepIncrements.smul c) m (affineUnitTime a b ∘ t)
      ((monotone_affineUnitTime hab.le).comp ht)
    apply hInd.congr
    intro i
    apply Filter.Eventually.of_forall
    intro w
    change c • w (affineUnitTime a b (t i.succ)) -
        c • w (affineUnitTime a b (t i.castSucc)) =
      c • (w (affineUnitTime a b (t i.succ)) - w a) -
        c • (w (affineUnitTime a b (t i.castSucc)) - w a)
    simp only [smul_sub]
    abel
  · intro s t hst
    have hut := monotone_affineUnitTime hab.le hst
    let D (w : PlanarPath) : ℂ := w (affineUnitTime a b t) - w (affineUnitTime a b s)
    let S (z : ℂ) : ℂ := c • z
    have hD : Measurable D :=
      (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)
    have hS : Measurable S := (measurable_id : Measurable (id : ℂ → ℂ)).const_smul c
    have hX : Measurable (fun w : PlanarPath => w t - w s) :=
      (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)
    have he : (fun w : PlanarPath => w t - w s) ∘ localWienerPath a b = S ∘ D := by
      funext w
      change c • (w (affineUnitTime a b t) - w a) -
        c • (w (affineUnitTime a b s) - w a) =
        c • (w (affineUnitTime a b t) - w (affineUnitTime a b s))
      simp only [smul_sub]
      abel
    rw [Measure.map_map hX hf, he, ← Measure.map_map hS hD,
      hμ.gaussianIncrements _ _ hut]
    let v : ℝ≥0 := NNReal.mk ((affineUnitTime a b t : ℝ) - affineUnitTime a b s)
      (sub_nonneg.mpr hut)
    change Measure.map (fun z : ℂ => c • z) (gaussianIncrement v) = _
    refine (gaussianIncrement_map_real_smul v c).trans (congrArg gaussianIncrement ?_)
    apply NNReal.eq
    simp only [v, NNReal.coe_mk, coe_affineUnitTime]
    rw [show (a : ℝ) + d * (t : ℝ) - ((a : ℝ) + d * (s : ℝ)) =
      d * ((t : ℝ) - (s : ℝ)) by ring, ← mul_assoc, hc, one_mul,
      Real.coe_toNNReal _ (sub_nonneg.mpr hst)] <;> rfl

/-- The local path with the chord between its observed endpoints removed. -/
noncomputable def localResidual (a b : unitInterval) (w : PlanarPath) : PlanarPath :=
  ⟨fun s => w (affineUnitTime a b s) - ((1 - (s : ℝ)) • w a + (s : ℝ) • w b), by
    have := continuous_affineUnitTime a b
    fun_prop⟩

theorem measurable_localResidual (a b : unitInterval) : Measurable (localResidual a b) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  change Measurable (fun w : PlanarPath =>
    w (affineUnitTime a b s) - ((1 - (s : ℝ)) • w a + (s : ℝ) • w b))
  exact (ContinuousMap.measurable_eval (Y := ℂ) _).sub
    (((ContinuousMap.measurable_eval (Y := ℂ) a).const_smul (1 - (s : ℝ))).add
      ((ContinuousMap.measurable_eval (Y := ℂ) b).const_smul (s : ℝ)))

/-- Every local residual has exactly the centered bridge law at its duration. -/
theorem localResidual_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {a b : unitInterval} (hab : a < b) :
    Measure.map (localResidual a b) μ = bridgeLaw μ ((b : ℝ) - (a : ℝ)) 0 0 := by
  let d : ℝ := (b : ℝ) - (a : ℝ)
  have hsqrt : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr hab)).ne'
  have he : localResidual a b = bridgePath d 0 0 ∘ localWienerPath a b := by
    funext w
    ext s
    change w (affineUnitTime a b s) - ((1 - (s : ℝ)) • w a + (s : ℝ) • w b) =
      (1 - (s : ℝ)) • (0 : ℂ) + (s : ℝ) • (0 : ℂ) + Real.sqrt d •
        ((Real.sqrt d)⁻¹ • (w (affineUnitTime a b s) - w a) -
          (s : ℝ) • ((Real.sqrt d)⁻¹ • (w (affineUnitTime a b 1) - w a)))
    simp only [affineUnitTime_one, smul_zero, zero_add, smul_sub, smul_smul]
    rw [mul_inv_cancel₀ hsqrt, one_smul,
      show Real.sqrt d * ((s : ℝ) * (Real.sqrt d)⁻¹) = (s : ℝ) by
        rw [mul_left_comm, mul_inv_cancel₀ hsqrt, mul_one],
      sub_smul, one_smul]
    abel
  rw [he, ← Measure.map_map (measurable_bridgePath d 0 0) (measurable_localWienerPath a b),
    localWienerPath_law hμ hab]
  rfl


abbrev MeshCell (n : ℕ) := Fin (meshSize n)
abbrev MeshPaths (n : ℕ) := MeshCell n → PlanarPath

noncomputable def meshLeft {n : ℕ} (i : MeshCell n) : unitInterval := meshTime n i.castSucc
noncomputable def meshRight {n : ℕ} (i : MeshCell n) : unitInterval := meshTime n i.succ

theorem meshEndpoints_lt {n : ℕ} (i : MeshCell n) : meshLeft i < meshRight i := by
  have hD : (0 : ℝ) < meshSize n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  change (i.val : ℝ) / meshSize n < (i.succ.val : ℝ) / meshSize n
  apply div_lt_div_of_pos_right _ hD
  exact_mod_cast Nat.lt_succ_self i.val

theorem meshEndpoints_sub {n : ℕ} (i : MeshCell n) :
    (meshRight i : ℝ) - (meshLeft i : ℝ) = meshStep n := by
  change ((i.val + 1 : ℕ) : ℝ) / meshSize n - (i.val : ℝ) / meshSize n = 1 / meshSize n
  rw [← sub_div, Nat.cast_add, Nat.cast_one]
  ring

theorem meshVertex_outside {n : ℕ} (i : MeshCell n) (j : Fin (meshSize n + 1)) :
    meshTime n j ≤ meshLeft i ∨ meshRight i ≤ meshTime n j := by
  rcases le_or_gt j.val i.val with hj | hj
  · left
    change (j.val : ℝ) / meshSize n ≤ (i.val : ℝ) / meshSize n
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)
  · right
    change (i.succ.val : ℝ) / meshSize n ≤ (j.val : ℝ) / meshSize n
    exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hj)) (by positivity)

theorem affineUnitTime_bounds {a b : unitInterval} (hab : a ≤ b) (s : unitInterval) :
    a ≤ affineUnitTime a b s ∧ affineUnitTime a b s ≤ b := by
  have hm := monotone_affineUnitTime hab
  exact ⟨by simpa only [affineUnitTime_zero] using hm (show (0 : unitInterval) ≤ s from s.property.1),
    by simpa only [affineUnitTime_one] using hm (show s ≤ (1 : unitInterval) from s.property.2)⟩

noncomputable def meshResidual {n : ℕ} (w : PlanarPath) : MeshPaths n :=
  fun i => localResidual (meshLeft i) (meshRight i) w

theorem measurable_meshResidual (n : ℕ) : Measurable (meshResidual (n := n)) :=
  Measurable.of_eval fun i => measurable_localResidual (meshLeft i) (meshRight i)

theorem measurable_meshVertices (n : ℕ) :
    Measurable (fun w : PlanarPath => meshVertices w n) :=
  Measurable.of_eval fun j => ContinuousMap.measurable_eval (meshTime n j)

theorem meshResidual_component_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (i : MeshCell n) :
    Measure.map (fun w => meshResidual w i) μ = bridgeLaw μ (meshStep n) 0 0 := by
  change Measure.map (localResidual (meshLeft i) (meshRight i)) μ = _
  rw [localResidual_law hμ (meshEndpoints_lt i), meshEndpoints_sub i]

private theorem residual_observation {a b s : unitInterval} (L : StrongDual ℝ ℂ) :
    (fun w : PlanarPath => L (localResidual a b w s)) =
      (fun w => L (w (affineUnitTime a b s))) -
        ((1 - (s : ℝ)) • (fun w => L (w a)) + (s : ℝ) • (fun w => L (w b))) := by
  funext w
  change L (w (affineUnitTime a b s) - ((1 - (s : ℝ)) • w a + (s : ℝ) • w b)) =
    L (w (affineUnitTime a b s)) - ((1 - (s : ℝ)) • L (w a) + (s : ℝ) • L (w b))
  rw [map_sub, map_add, map_smul, map_smul]

private theorem wiener_eval_memLp {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (q : unitInterval) (M : StrongDual ℝ ℂ) :
    MemLp (fun w : PlanarPath => M (w q)) 2 μ :=
  (((wiener_isGaussianProcess hμ).hasGaussianLaw_eval q).map M).memLp_two

/-- A local centered bridge has zero cross covariance with Wiener evaluations outside the cell. -/
theorem localResidual_eval_covariance_zero {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {a b s q : unitInterval} (hab : a ≤ b) (hq : q ≤ a ∨ b ≤ q)
    (L M : StrongDual ℝ ℂ) :
    cov[fun w : PlanarPath => L (localResidual a b w s), fun w => M (w q); μ] = 0 := by
  have := hμ.probability
  let u := affineUnitTime a b s
  have ha : a ≤ u := (affineUnitTime_bounds hab s).1
  have hb : u ≤ b := (affineUnitTime_bounds hab s).2
  have hp (v : unitInterval) (A : StrongDual ℝ ℂ) := wiener_eval_memLp hμ v A
  rw [residual_observation,
    covariance_sub_left (hp u L)
      (((hp a L).const_smul _).add ((hp b L).const_smul _)) (hp q M),
    covariance_add_left ((hp a L).const_smul _) ((hp b L).const_smul _) (hp q M),
    covariance_smul_left, covariance_smul_left,
    wiener_eval_covariance hμ u q L M, wiener_eval_covariance hμ a q L M,
    wiener_eval_covariance hμ b q L M]
  rcases hq with h | h
  · rw [min_eq_right (show (q : ℝ) ≤ (u : ℝ) from h.trans ha),
      min_eq_right (show (q : ℝ) ≤ (a : ℝ) from h),
      min_eq_right (show (q : ℝ) ≤ (b : ℝ) from h.trans hab)]
    ring
  · rw [min_eq_left (show (u : ℝ) ≤ (q : ℝ) from hb.trans h),
      min_eq_left (show (a : ℝ) ≤ (q : ℝ) from hab.trans h),
      min_eq_left (show (b : ℝ) ≤ (q : ℝ) from h)]
    simp only [u, coe_affineUnitTime]
    ring


private theorem gaussian_mesh_vertices_residual {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (n : ℕ) :
    IsGaussianProcess (Sum.elim
      (fun j w => meshVertices w n j)
      (fun p : MeshCell n × unitInterval => fun w => meshResidual w p.1 p.2)) μ := by
  classical
  let E (J : Finset unitInterval) (t : unitInterval) (ht : t ∈ J) : (J → ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.proj ⟨t, ht⟩
  apply (wiener_isGaussianProcess hμ).of_isGaussianProcess
  rintro (j | ⟨i, s⟩)
  · exact ⟨{meshTime n j}, E {meshTime n j} (meshTime n j) (by simp), by simp [meshVertices, E]⟩
  · let a := meshLeft i
    let b := meshRight i
    let u := affineUnitTime a b s
    let J : Finset unitInterval := {u, a, b}
    refine ⟨J, E J u (by simp [J]) -
      ((1 - (s : ℝ)) • E J a (by simp [J]) + (s : ℝ) • E J b (by simp [J])), ?_⟩
    simp [meshResidual, localResidual, E, u, a, b]


private theorem meshPathsEval_comap (n : ℕ) :
    (inferInstance : MeasurableSpace (MeshCell n × unitInterval → ℂ)).comap
        (fun w : MeshPaths n => fun p => w p.1 p.2) =
      (inferInstance : MeasurableSpace (MeshPaths n)) := by
  calc
    _ = ⨆ (i : MeshCell n) (s : unitInterval),
        (inferInstance : MeasurableSpace ℂ).comap (fun w : MeshPaths n => w i s) := by
      simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
        iSup_prod]
      rfl
    _ = ⨆ (i : MeshCell n), (inferInstance : MeasurableSpace PlanarPath).comap
        (fun w : MeshPaths n => w i) := by
      apply iSup_congr
      intro i
      rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp, Function.comp_def]
    _ = _ := rfl

/-- The mesh vertex vector is independent of the complete family of residual paths. -/
theorem meshVertices_indep_residual {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (n : ℕ) : IndepFun (fun w : PlanarPath => meshVertices w n) (meshResidual (n := n)) μ := by
  have hM (p : MeshCell n × unitInterval) :
      Measurable (fun w : PlanarPath => meshResidual w p.1 p.2) :=
    (ContinuousMap.measurable_eval p.2).comp
      (measurable_localResidual (meshLeft p.1) (meshRight p.1))
  have hC (j : Fin (meshSize n + 1)) (p : MeshCell n × unitInterval)
      (L M : StrongDual ℝ ℂ) :
      cov[fun w : PlanarPath => L (meshVertices w n j),
        fun w => M (meshResidual w p.1 p.2); μ] = 0 := by
    rw [covariance_comm]
    exact localResidual_eval_covariance_zero hμ (meshEndpoints_lt p.1).le
      (meshVertex_outside p.1 j) M L
  have hI := (gaussian_mesh_vertices_residual hμ n).indepFun_of_covariance_strongDual
    (fun j => (ContinuousMap.measurable_eval (meshTime n j)).aemeasurable)
    (fun p => (hM p).aemeasurable) hC
  change IndepFun (fun w : PlanarPath => meshVertices w n)
    ((fun (w : MeshPaths n) (p : MeshCell n × unitInterval) => w p.1 p.2) ∘ meshResidual) μ at hI
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp, meshPathsEval_comap] at hI
  exact (IndepFun_iff_Indep _ _ _).2 hI


private theorem meshCells_ordered {n : ℕ} {i j : MeshCell n} (hij : i ≠ j) :
    meshRight i ≤ meshLeft j ∨ meshRight j ≤ meshLeft i := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · left
    change (i.succ.val : ℝ) / meshSize n ≤ (j.val : ℝ) / meshSize n
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) (by positivity)
  · right
    change (j.succ.val : ℝ) / meshSize n ≤ (i.val : ℝ) / meshSize n
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) (by positivity)

private theorem residual_observation_memLp {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (a b s : unitInterval) (L : StrongDual ℝ ℂ) :
    MemLp (fun w : PlanarPath => L (localResidual a b w s)) 2 μ := by
  rw [residual_observation]
  exact (wiener_eval_memLp hμ (affineUnitTime a b s) L).sub
    (((wiener_eval_memLp hμ a L).const_smul (1 - (s : ℝ))).add
      ((wiener_eval_memLp hμ b L).const_smul (s : ℝ)))

private theorem meshResidual_cross_covariance_zero {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {n : ℕ} {i j : MeshCell n} (hij : i ≠ j)
    (s t : unitInterval) (L M : StrongDual ℝ ℂ) :
    cov[fun w : PlanarPath => L (meshResidual w i s), fun w => M (meshResidual w j t); μ] = 0 := by
  letI := hμ.probability
  let a := meshLeft i
  let b := meshRight i
  let c := meshLeft j
  let d := meshRight j
  let v := affineUnitTime c d t
  have hab : a ≤ b := (meshEndpoints_lt i).le
  have hcd : c ≤ d := (meshEndpoints_lt j).le
  have hcv : c ≤ v := (affineUnitTime_bounds hcd t).1
  have hvd : v ≤ d := (affineUnitTime_bounds hcd t).2
  have hout (q : unitInterval) (hcq : c ≤ q) (hqd : q ≤ d) : q ≤ a ∨ b ≤ q :=
    (meshCells_ordered hij).elim (fun h => Or.inr (h.trans hcq)) (fun h => Or.inl (hqd.trans h))
  have hp := residual_observation_memLp hμ a b s L
  have he (q : unitInterval) := wiener_eval_memLp hμ q M
  change cov[fun w : PlanarPath => L (localResidual a b w s),
    fun w => M (localResidual c d w t); μ] = 0
  rw [residual_observation M,
    covariance_sub_right hp (he v) (((he c).const_smul (1 - (t : ℝ))).add
      ((he d).const_smul (t : ℝ))),
    covariance_add_right hp ((he c).const_smul (1 - (t : ℝ))) ((he d).const_smul (t : ℝ)),
    covariance_smul_right, covariance_smul_right,
    localResidual_eval_covariance_zero hμ hab (hout v hcv hvd) L M,
    localResidual_eval_covariance_zero hμ hab (hout c le_rfl hcd) L M,
    localResidual_eval_covariance_zero hμ hab (hout d hcd le_rfl) L M]
  simp

set_option maxHeartbeats 800000 in
/-- The continuous residual paths in the individual mesh cells are mutually independent. -/
theorem meshResidual_iIndepFun {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) (n : ℕ) :
    iIndepFun (fun i : MeshCell n => fun w : PlanarPath => meshResidual w i) μ := by
  let e : ((i : MeshCell n) × unitInterval) →
      Sum (Fin (meshSize n + 1)) (MeshCell n × unitInterval) := fun p => Sum.inr (p.1, p.2)
  have hG := (gaussian_mesh_vertices_residual hμ n).comp_right e
  change IsGaussianProcess (fun (p : (i : MeshCell n) × unitInterval) w => meshResidual w p.1 p.2) μ at hG
  have hM (i : MeshCell n) (s : unitInterval) :
      Measurable (fun w : PlanarPath => meshResidual w i s) :=
    (ContinuousMap.measurable_eval (Y := ℂ) s).comp (measurable_localResidual (meshLeft i) (meshRight i))
  have hI : iIndepFun (fun i : MeshCell n => planarEvalFamily ∘ fun w => meshResidual w i) μ :=
    hG.iIndepFun_of_covariance_strongDual (fun i s => (hM i s).aemeasurable)
      (fun _ _ hij => meshResidual_cross_covariance_zero hμ hij)
  rw [iIndepFun_iff_iIndep] at hI ⊢
  simpa only [← MeasurableSpace.comap_comp, planarEvalFamily_comap] using hI

/-- Add the chord with the indicated endpoints to a given local residual path. -/
noncomputable def reattachChord (x z : ℂ) (r : PlanarPath) : PlanarPath :=
  ⟨fun t => (1 - (t : ℝ)) • x + (t : ℝ) • z + r t, by fun_prop⟩

/-- Add the appropriate mesh chord to every local residual. -/
noncomputable def reattachMesh {n : ℕ} (p : Vertices n × MeshPaths n) : MeshPaths n :=
  fun i => reattachChord (p.1 i.castSucc) (p.1 i.succ) (p.2 i)


theorem reattachMesh_residual {n : ℕ} (w : PlanarPath) :
    reattachMesh (meshVertices w n, meshResidual w) = meshRestriction w := by
  funext i
  ext s
  have hd : (meshSize n : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  have he : w (affineUnitTime (meshLeft i) (meshRight i) s) = meshRestriction w i s := by
    unfold meshRestriction
    change w (affineUnitTime (meshLeft i) (meshRight i) s) =
      w ⟨((i.val : ℝ) + (s : ℝ)) / meshSize n, _⟩
    congr 1
    apply Subtype.ext
    rw [coe_affineUnitTime, meshEndpoints_sub]
    change (i.val : ℝ) / (meshSize n : ℝ) + 1 / (meshSize n : ℝ) * (s : ℝ) =
      ((i.val : ℝ) + (s : ℝ)) / (meshSize n : ℝ)
    field_simp [hd] <;> ring
  rw [← he]
  change (1 - (s : ℝ)) • w (meshLeft i) + (s : ℝ) • w (meshRight i) +
    (w (affineUnitTime (meshLeft i) (meshRight i) s) -
      ((1 - (s : ℝ)) • w (meshLeft i) + (s : ℝ) • w (meshRight i))) = _
  abel


private theorem unitBridge_at (w : PlanarPath) (s : unitInterval) :
    bridgePath 1 0 0 w s = w s - (s : ℝ) • w 1 := by
  change (1 - (s : ℝ)) • (0 : ℂ) + (s : ℝ) • (0 : ℂ) +
    Real.sqrt 1 • (w s - (s : ℝ) • w 1) = _
  simp


/-- Pinning the entire path to a loop subtracts a global linear path, which leaves all
local chord residuals unchanged. -/
theorem meshResidual_pinned {n : ℕ} (w : PlanarPath) :
    meshResidual (n := n) (bridgePath 1 0 0 w) = meshResidual w := by
  funext i
  ext s
  let a := meshLeft i
  let b := meshRight i
  let t := affineUnitTime a b s
  change bridgePath 1 0 0 w t -
    ((1 - (s : ℝ)) • bridgePath 1 0 0 w a + (s : ℝ) • bridgePath 1 0 0 w b) =
    w t - ((1 - (s : ℝ)) • w a + (s : ℝ) • w b)
  have ht : (t : ℝ) = (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) := rfl
  simp only [unitBridge_at, smul_sub, smul_smul, ht, add_smul]
  abel


/-- The likelihood factor in the Brownian-loop first-half comparison. Time in
the half path is rescaled to `[0,1]` but its spatial coordinates are unchanged. -/
noncomputable def halfLoopLikelihood (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.exp (-‖z‖ ^ 2))

theorem halfLoopLikelihood_eq_heatKernel_ratio (z : ℂ) :
    halfLoopLikelihood z = ENNReal.ofReal (heatKernel (1 / 2) z 0 / heatKernel 1 0 0) := by
  unfold halfLoopLikelihood heatKernel
  congr 1
  simp only [sub_zero, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, neg_zero,
    zero_div, Real.exp_zero, mul_one]
  rw [show -(‖z‖ ^ 2) / (2 * (1 / 2 : ℝ)) = -‖z‖ ^ 2 by ring]
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem measurable_halfLoopLikelihood : Measurable halfLoopLikelihood := by
  unfold halfLoopLikelihood
  fun_prop

theorem halfLoopLikelihood_le_two (z : ℂ) : halfLoopLikelihood z ≤ 2 := by
  have h : Real.exp (-‖z‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  change ENNReal.ofReal (2 * Real.exp (-‖z‖ ^ 2)) ≤ 2
  simpa only [mul_one, ENNReal.ofReal_ofNat] using
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))

/-- The midpoint variance is `1/4` for the loop and `1/2` for motion.
Their exact density ratio is the likelihood in the paper. -/
theorem gaussianIncrement_quarter_eq_half_withDensity :
    gaussianIncrement (1 / 4) =
      (gaussianIncrement (1 / 2)).withDensity halfLoopLikelihood := by
  let p (z : ℂ) : ℝ≥0∞ :=
    ENNReal.ofReal (planarGaussianDensity ((1 / 2 : ℝ≥0) : ℝ) 0 z)
  have hp : Measurable p := by
    unfold p planarGaussianDensity
    fun_prop
  rw [gaussianIncrement_density _ (by norm_num), gaussianIncrement_density _ (by norm_num)]
  change (volume : Measure ℂ).withDensity (fun z =>
    ENNReal.ofReal (planarGaussianDensity ((1 / 4 : ℝ≥0) : ℝ) 0 z)) =
       ((volume : Measure ℂ).withDensity p).withDensity halfLoopLikelihood
  rw [← withDensity_mul _ hp measurable_halfLoopLikelihood]
  congr 1
  funext z
  change ENNReal.ofReal (planarGaussianDensity ((1 / 4 : ℝ≥0) : ℝ) 0 z) =
    ENNReal.ofReal (planarGaussianDensity ((1 / 2 : ℝ≥0) : ℝ) 0 z) *
      ENNReal.ofReal (2 * Real.exp (-‖z‖ ^ 2))
  have hp₀ : 0 ≤ planarGaussianDensity ((1 / 2 : ℝ≥0) : ℝ) 0 z := by
    unfold planarGaussianDensity
    positivity
  rw [← ENNReal.ofReal_mul hp₀]
  congr 1
  simp only [planarGaussianDensity, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat,
    zero_sub, norm_neg]
  have hexp : -(‖z‖ ^ 2) / (2 * (1 / 4 : ℝ)) =
      -(‖z‖ ^ 2) / (2 * (1 / 2 : ℝ)) + -(‖z‖ ^ 2) := by ring
  rw [hexp, Real.exp_add]
  field_simp [Real.pi_ne_zero]
  <;> ring

private theorem map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (m : Measure α) {g : α → β} (hg : Measurable g) {f : β → ℝ≥0∞} (hf : Measurable f) :
    Measure.map g (m.withDensity (f ∘ g)) = (Measure.map g m).withDensity f := by
  ext A hA
  rw [Measure.map_apply hg hA, withDensity_apply _ (hA.preimage hg), withDensity_apply _ hA,
    ← lintegral_indicator (hA.preimage hg), ← lintegral_indicator hA,
    lintegral_map (hf.indicator hA) hg]
  apply lintegral_congr
  intro p
  by_cases h : g p ∈ A
  · simp [Set.indicator_of_mem, h]
  · simp [Set.indicator_of_notMem, h]

/-- Adding the random midpoint to an independent centered residual transfers
the Gaussian density ratio to the full continuous half path. -/
theorem reattachTerminal_half_density {ρ : Measure PlanarPath} [SFinite ρ]
    (hρ : ∀ᵐ r ∂ρ, r 1 = 0) :
    Measure.map reattachTerminal ((gaussianIncrement (1 / 4)).prod ρ) =
      (Measure.map reattachTerminal ((gaussianIncrement (1 / 2)).prod ρ)).withDensity
        (fun w => halfLoopLikelihood (w 1)) := by
  let ν := gaussianIncrement (1 / 2)
  let G : PlanarPath → ℝ≥0∞ := fun w => halfLoopLikelihood (w 1)
  have : IsGaussian ν := gaussianIncrement_isGaussian _
  have hG : Measurable G := measurable_halfLoopLikelihood.comp (ContinuousMap.measurable_eval 1)
  have hf : (halfLoopLikelihood ∘ Prod.fst : ℂ × PlanarPath → ℝ≥0∞) =ᵐ[ν.prod ρ]
      G ∘ reattachTerminal := by
    have hAE : ∀ᵐ p : ℂ × PlanarPath ∂ν.prod ρ, p.2 1 = 0 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((ContinuousMap.measurable_eval 1).comp measurable_snd) measurable_const)).2
        (ae_of_all _ fun _ => hρ)
    filter_upwards [hAE] with p hp
    change halfLoopLikelihood p.1 = halfLoopLikelihood (reattachTerminal p 1)
    simp [reattachTerminal, hp]
  rw [gaussianIncrement_quarter_eq_half_withDensity,
    prod_withDensity_left measurable_halfLoopLikelihood]
  change Measure.map reattachTerminal ((ν.prod ρ).withDensity (halfLoopLikelihood ∘ Prod.fst)) = _
  rw [withDensity_congr_ae hf, map_withDensity_comp _ measurable_reattachTerminal hG]

/-- The first half with unit time parameter and no spatial rescaling. -/
noncomputable def firstHalfPath (w : PlanarPath) : PlanarPath :=
  meshRestriction (n := 1) w ⟨0, by decide⟩

theorem firstHalfPath_apply (w : PlanarPath) (s : unitInterval) :
    firstHalfPath w s = w ⟨(s : ℝ) / 2, div_nonneg s.property.1 (by norm_num),
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (s.property.2.trans (by norm_num))⟩ := by
  unfold firstHalfPath meshRestriction
  simp only [ContinuousMap.coe_mk]
  apply congrArg w
  apply Subtype.ext
  norm_num [meshSize]

theorem measurable_firstHalfPath : Measurable firstHalfPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  unfold firstHalfPath meshRestriction
  apply ContinuousMap.measurable_eval

private theorem unitBridge_at_halfProof (w : PlanarPath) (t : unitInterval) :
    bridgePath 1 0 0 w t = w t - (t : ℝ) • w 1 := by
  simp [bridgePath]

/-- Decomposition of the first half into its endpoint and the independent
centered residual, for the actual motion and for the actual pinned loop. -/
theorem firstHalfPath_map_eq_endpoint_residual {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) (loop : Bool) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    let v : ℝ≥0 := if loop then 1 / 4 else 1 / 2
    Measure.map firstHalfPath P =
      Measure.map reattachTerminal ((gaussianIncrement v).prod (bridgeLaw μ (1 / 2) 0 0)) := by
  have := hμ.probability
  let i : MeshCell 1 := ⟨0, by decide⟩
  let t : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  let j := Fin.last (meshSize 1)
  let V (w : PlanarPath) := meshVertices w 1
  let R (w : PlanarPath) := meshResidual w i
  let B (w : PlanarPath) := if loop then bridgePath 1 0 0 w else w
  let M (z : Vertices 1) : ℂ := if loop then z i.succ - (1 / 2 : ℝ) • z j else z i.succ
  let v : ℝ≥0 := if loop then 1 / 4 else 1 / 2
  have h₀ : meshTime 1 i.castSucc = 0 := by
    apply Subtype.ext
    change (i.castSucc.val : ℝ) / (meshSize 1 : ℝ) = 0
    simp [i]
  have h₁ : meshTime 1 j = 1 := by
    apply Subtype.ext
    change (j.val : ℝ) / (meshSize 1 : ℝ) = 1
    norm_num [j, meshSize]
  have hmid : meshTime 1 i.succ = t := by
    apply Subtype.ext
    change (i.succ.val : ℝ) / (meshSize 1 : ℝ) = (1 / 2 : ℝ)
    norm_num [i, meshSize]
  have hM : Measurable M := by
    cases loop <;> simp only [M, Bool.false_eq_true, ite_false, ite_true]
    · exact measurable_pi_apply _
    · exact (measurable_pi_apply i.succ).sub ((measurable_pi_apply j).const_smul (1 / 2 : ℝ))
  have hV : Measurable V := measurable_meshVertices 1
  have hR : Measurable R := (measurable_pi_apply i).comp (measurable_meshResidual 1)
  have hB : Measurable B := by
    cases loop
    · exact measurable_id
    · exact measurable_bridgePath 1 0 0
  have hMidEq (w : PlanarPath) : M (V w) = B w t := by
    cases loop
    · change w (meshTime 1 i.succ) = w t
      rw [hmid]
    · change w (meshTime 1 i.succ) - (1 / 2 : ℝ) • w (meshTime 1 j) =
        bridgePath 1 0 0 w t
      rw [hmid, h₁, unitBridge_at_halfProof] <;> rfl
  have hMid : Measure.map (M ∘ V) μ = gaussianIncrement v := by
    rw [show M ∘ V = fun w => B w t from funext hMidEq]
    cases loop
    · have hlaw := (wiener_eval_law hμ t).map_eq
      change Measure.map (fun w : PlanarPath => w t) μ = gaussianIncrement (1 / 2)
      rw [hlaw]
      congr 1
      apply NNReal.eq
      norm_num [t, Real.coe_toNNReal _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), NNReal.coe_div]
    · change Measure.map (fun w : PlanarPath => bridgePath 1 0 0 w t) μ =
        gaussianIncrement (1 / 4)
      rw [centeredBridge_marginal_law hμ]
      congr 1
      apply NNReal.eq
      norm_num [t, Real.coe_toNNReal _ (by norm_num : 0 ≤ (1 / 4 : ℝ)), NNReal.coe_div]
  have hRem : Measure.map R μ = bridgeLaw μ (1 / 2) 0 0 := by
    unfold R
    rw [meshResidual_component_law hμ] <;> norm_num [meshStep, meshSize]
  have hInd : IndepFun (M ∘ V) R μ :=
    (meshVertices_indep_residual hμ 1).comp hM (measurable_pi_apply i)
  have hJoint : Measure.map (fun w => ((M ∘ V) w, R w)) μ =
      (gaussianIncrement v).prod (bridgeLaw μ (1 / 2) 0 0) := by
    rw [hInd.map_prod_eq_prod_map_map (hM.comp hV).aemeasurable hR.aemeasurable, hMid, hRem]
  have hCut : ∀ᵐ w ∂μ,
      firstHalfPath (B w) = reattachTerminal (M (V w), R w) := by
    filter_upwards [hμ.startsAtZero] with w hw
    have hStart : B w (meshTime 1 i.castSucc) = 0 := by
      rw [h₀]
      cases loop
      · exact hw
      · exact bridgePath_zero 1 0 0 w hw
    have hResid : meshResidual (B w) i = R w := by
      cases loop
      · rfl
      · exact congrFun (meshResidual_pinned (n := 1) w) i
    have h := congrFun (reattachMesh_residual (n := 1) (B w)) i
    change reattachChord (B w (meshTime 1 i.castSucc)) (B w (meshTime 1 i.succ))
      (meshResidual (B w) i) = firstHalfPath (B w) at h
    rw [hStart, hmid, ← hMidEq w, hResid] at h
    rw [← h]
    ext s
    change (1 - (s : ℝ)) • (0 : ℂ) + (s : ℝ) • M (V w) + R w s =
      (s : ℝ) • M (V w) + R w s
    simp
  have hP : (if loop then bridgeLaw μ 1 0 0 else μ) = Measure.map B μ := by
    cases loop
    · change μ = Measure.map id μ
      rw [Measure.map_id]
    · rfl
  change Measure.map firstHalfPath (if loop then bridgeLaw μ 1 0 0 else μ) = _
  rw [hP, Measure.map_map measurable_firstHalfPath hB, ← hJoint,
    Measure.map_map measurable_reattachTerminal ((hM.comp hV).prodMk hR)]
  exact Measure.map_congr hCut

/-- The exact first-half law as a density over the first half of motion. -/
theorem firstHalfPath_bridge_eq_withDensity {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    Measure.map firstHalfPath (bridgeLaw μ 1 0 0) =
      (Measure.map firstHalfPath μ).withDensity (fun w => halfLoopLikelihood (w 1)) := by
  have hEnd : ∀ᵐ r ∂bridgeLaw μ (1 / 2) 0 0, r 1 = 0 := by
    unfold bridgeLaw
    exact (ae_map_iff (measurable_bridgePath (1 / 2) 0 0).aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 1) measurable_const)).2
      (ae_of_all _ (fun r => bridgePath_one (1 / 2) 0 0 r))
  have := hμ.probability
  have hprob : IsProbabilityMeasure (bridgeLaw μ (1 / 2) 0 0) := by
    unfold bridgeLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_bridgePath (1 / 2) 0 0).aemeasurable).2 inferInstance
  have hL := firstHalfPath_map_eq_endpoint_residual hμ true
  have hM := firstHalfPath_map_eq_endpoint_residual hμ false
  simp only [ite_true, Bool.false_eq_true, ite_false] at hL hM
  rw [hL, hM, reattachTerminal_half_density hEnd]

theorem firstHalfPath_bridge_le_twice_wiener {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    Measure.map firstHalfPath (bridgeLaw μ 1 0 0) ≤
      (2 : ℝ≥0∞) • Measure.map firstHalfPath μ := by
  rw [firstHalfPath_bridge_eq_withDensity hμ, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun w => halfLoopLikelihood_le_two (w 1))


/-- Reverse time without altering the spatial values. -/
noncomputable def reversePlanarPath (w : PlanarPath) : PlanarPath :=
  ⟨fun t => w (unitInterval.symm t), w.continuous.comp unitInterval.continuous_symm⟩

theorem measurable_reversePlanarPath : Measurable reversePlanarPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ContinuousMap.measurable_eval (unitInterval.symm t)

/-- Reverse time and translate the new initial value to the origin. -/
noncomputable def reverseWienerPath (w : PlanarPath) : PlanarPath :=
  ⟨fun t => w (unitInterval.symm t) - w 1,
    (w.continuous.comp unitInterval.continuous_symm).sub continuous_const⟩

theorem measurable_reverseWienerPath : Measurable reverseWienerPath := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)

private theorem reverseWiener_increments {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    (m : ℕ) (t : Fin (m + 1) → unitInterval) (ht : Monotone t) :
    iIndepFun (fun (i : Fin m) (w : PlanarPath) =>
      reverseWienerPath w (t i.succ) - reverseWienerPath w (t i.castSucc)) μ := by
  let τ (j : Fin (m + 1)) := unitInterval.symm (t j.rev)
  have hτ : Monotone τ := by
    intro a b hab
    exact unitInterval.symm_le_symm.2 (ht (Fin.rev_le_rev.2 hab))
  have h : iIndepFun (fun (i : Fin m) (w : PlanarPath) =>
      w (τ i.rev.succ) - w (τ i.rev.castSucc)) μ :=
    (hμ.indepIncrements m τ hτ).precomp (g := Fin.rev) Fin.rev_injective
  let N : Fin m → ℂ → ℂ := fun _ z => -z
  have hN (i : Fin m) : Measurable (N i) := by
    change Measurable (fun z : ℂ => -z)
    exact continuous_neg.measurable
  have hn := h.comp N hN
  refine hn.congr fun i => ae_of_all μ fun w => ?_
  change -(w (τ i.rev.succ) - w (τ i.rev.castSucc)) =
    (w (unitInterval.symm (t i.succ)) - w 1) -
      (w (unitInterval.symm (t i.castSucc)) - w 1)
  simp only [τ, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
  abel

/-- Reversed, recentered Wiener motion has the original continuous-path law. -/
theorem reverseWienerPath_map_eq {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    Measure.map reverseWienerPath μ = μ := by
  have := hμ.probability
  let U := reverseWienerPath
  have hU : Measurable U := measurable_reverseWienerPath
  apply planarWienerLaw_unique _ hμ
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [ae_map_iff hU.aemeasurable
      (measurableSet_eq_fun (ContinuousMap.measurable_eval 0) measurable_const)]
    exact ae_of_all μ (fun w => by simp [U, reverseWienerPath])
  · intro m t ht
    let X (i : Fin m) (w : PlanarPath) := w (t i.succ) - w (t i.castSucc)
    have hX (i : Fin m) : Measurable (X i) :=
      (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)
    change iIndepFun X (μ.map U)
    have h := (reverseWiener_increments hμ m t ht).map_fun_eq_pi_map
      (fun i => ((hX i).comp hU).aemeasurable)
    have hMap (i : Fin m) : Measure.map (X i) (Measure.map U μ) =
        Measure.map (X i ∘ U) μ := Measure.map_map (hX i) hU
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable),
      Measure.map_map (Measurable.of_eval hX) hU]
    simp_rw [hMap]
    exact h
  · intro s t hst
    let J (w : PlanarPath) : ℂ := w t - w s
    let D (w : PlanarPath) : ℂ := w (unitInterval.symm s) - w (unitInterval.symm t)
    have hJ : Measurable J :=
      (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)
    have hD : Measurable D :=
      (ContinuousMap.measurable_eval (Y := ℂ) _).sub (ContinuousMap.measurable_eval (Y := ℂ) _)
    have hDₜ : unitInterval.symm t ≤ unitInterval.symm s := unitInterval.symm_le_symm.2 hst
    have hNeg : Measurable (fun z : ℂ => (-1 : ℝ) • z) :=
      by simpa only [neg_one_smul] using (measurable_neg : Measurable (fun z : ℂ => -z))
    have heq : J ∘ U = (fun z : ℂ => (-1 : ℝ) • z) ∘ D := by
      funext w
      change (w (unitInterval.symm t) - w 1) -
        (w (unitInterval.symm s) - w 1) =
          (-1 : ℝ) • (w (unitInterval.symm s) - w (unitInterval.symm t))
      rw [neg_one_smul]
      abel
    change Measure.map J (Measure.map U μ) = _
    rw [Measure.map_map hJ hU, heq, ← Measure.map_map hNeg hD,
      hμ.gaussianIncrements _ _ hDₜ]
    let v : ℝ≥0 := NNReal.mk ((unitInterval.symm s : ℝ) - unitInterval.symm t)
      (sub_nonneg.mpr hDₜ)
    change Measure.map (fun z : ℂ => (-1 : ℝ) • z) (gaussianIncrement v) = _
    refine (gaussianIncrement_map_real_smul v (-1)).trans (congrArg gaussianIncrement ?_)
    apply NNReal.eq
    simp only [v, NNReal.coe_mk, neg_sq, one_pow, one_mul]
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hDₜ)]
    change (unitInterval.symm s : ℝ) - (unitInterval.symm t : ℝ) = (t : ℝ) - (s : ℝ)
    simp only [unitInterval.coe_symm_eq]
    ring

/-- The rooted unit Brownian loop is invariant under time reversal. -/
theorem reversePlanarPath_bridge_map_eq {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    Measure.map reversePlanarPath (bridgeLaw μ 1 0 0) = bridgeLaw μ 1 0 0 := by
  let P := bridgePath 1 0 0
  have hP : Measurable P := measurable_bridgePath 1 0 0
  have hAE : reversePlanarPath ∘ P =ᵐ[μ] P ∘ reverseWienerPath := by
    filter_upwards [hμ.startsAtZero] with w hw
    ext t
    change bridgePath 1 0 0 w (unitInterval.symm t) =
      bridgePath 1 0 0 (reverseWienerPath w) t
    simp only [bridgePath, ContinuousMap.coe_mk, smul_zero, zero_add, one_smul,
      Real.sqrt_one, reverseWienerPath, unitInterval.symm_one, unitInterval.coe_symm_eq,
      hw, zero_sub, sub_smul, smul_neg]
    abel
  change Measure.map reversePlanarPath (Measure.map P μ) = Measure.map P μ
  rw [Measure.map_map measurable_reversePlanarPath hP, Measure.map_congr hAE,
    ← Measure.map_map hP measurable_reverseWienerPath, reverseWienerPath_map_eq hμ]

/-- The first half and the time-reversed second half of the loop each obey
the same exact density over the first half of Brownian motion. -/
theorem unitLoop_bothHalves_eq_withDensity {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    let L := (Measure.map firstHalfPath μ).withDensity (fun w => halfLoopLikelihood (w 1))
    Measure.map firstHalfPath (bridgeLaw μ 1 0 0) = L ∧
      Measure.map (firstHalfPath ∘ reversePlanarPath) (bridgeLaw μ 1 0 0) = L := by
  refine ⟨firstHalfPath_bridge_eq_withDensity hμ, ?_⟩
  rw [← Measure.map_map measurable_firstHalfPath measurable_reversePlanarPath,
    reversePlanarPath_bridge_map_eq hμ, firstHalfPath_bridge_eq_withDensity hμ]

/-- The transported density bound controls every measurable half-path event,
including tests of several different times on the same path. -/
theorem unitLoop_bothHalves_le_twice_wiener {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) :
    let ν := Measure.map firstHalfPath μ
    Measure.map firstHalfPath (bridgeLaw μ 1 0 0) ≤ (2 : ℝ≥0∞) • ν ∧
      Measure.map (firstHalfPath ∘ reversePlanarPath) (bridgeLaw μ 1 0 0) ≤ (2 : ℝ≥0∞) • ν := by
  refine ⟨firstHalfPath_bridge_le_twice_wiener hμ, ?_⟩
  rw [← Measure.map_map measurable_firstHalfPath measurable_reversePlanarPath,
    reversePlanarPath_bridge_map_eq hμ]
  exact firstHalfPath_bridge_le_twice_wiener hμ

end BrownianWinding
