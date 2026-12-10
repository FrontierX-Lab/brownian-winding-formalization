import BrownianWinding.LoopHalfComparison
import Mathlib.MeasureTheory.Integral.Prod

namespace BrownianWinding

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

private theorem measurable_reattachMesh (n : ℕ) : Measurable (reattachMesh (n := n)) := by
  apply Measurable.of_eval
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun p : Vertices n × MeshPaths n =>
    (1 - (t : ℝ)) • p.1 i.castSucc + (t : ℝ) • p.1 i.succ + p.2 i t)
  have hL : Measurable (fun p : Vertices n × MeshPaths n => p.1 i.castSucc) :=
    (measurable_pi_apply i.castSucc).comp measurable_fst
  have hR : Measurable (fun p : Vertices n × MeshPaths n => p.1 i.succ) :=
    (measurable_pi_apply i.succ).comp measurable_fst
  have hP : Measurable (fun p : Vertices n × MeshPaths n => p.2 i t) :=
    (ContinuousMap.measurable_eval (Y := ℂ) t).comp ((measurable_pi_apply i).comp measurable_snd)
  exact ((hL.const_smul (1 - (t : ℝ))).add (hR.const_smul (t : ℝ))).add hP

private theorem measurable_reattachChord (x z : ℂ) : Measurable (reattachChord x z) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  change Measurable (fun r : PlanarPath => (1 - (s : ℝ)) • x + (s : ℝ) • z + r s)
  exact measurable_const.add (ContinuousMap.measurable_eval (Y := ℂ) s)

private theorem reattachChord_map_bridgeLaw (μ : Measure PlanarPath) (h : ℝ) (x z : ℂ) :
    Measure.map (reattachChord x z) (bridgeLaw μ h 0 0) = bridgeLaw μ h x z := by
  unfold bridgeLaw
  rw [Measure.map_map (measurable_reattachChord x z) (measurable_bridgePath h 0 0)]
  congr 1
  funext w
  ext s
  change (1 - (s : ℝ)) • x + (s : ℝ) • z +
    ((1 - (s : ℝ)) • (0 : ℂ) + (s : ℝ) • (0 : ℂ) +
      Real.sqrt h • (w s - (s : ℝ) • w 1)) =
    (1 - (s : ℝ)) • x + (s : ℝ) • z + Real.sqrt h • (w s - (s : ℝ) • w 1)
  simp

private theorem meshResidual_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ) (n : ℕ) :
    Measure.map (meshResidual (n := n)) μ =
      Measure.pi (fun _ : MeshCell n => bridgeLaw μ (meshStep n) 0 0) := by
  letI := hμ.probability
  have hm (i : MeshCell n) : AEMeasurable (fun w : PlanarPath => meshResidual w i) μ :=
    (measurable_localResidual (meshLeft i) (meshRight i)).aemeasurable
  calc
    _ = Measure.pi (fun i : MeshCell n => Measure.map (fun w => meshResidual w i) μ) :=
      (meshResidual_iIndepFun hμ n).map_fun_eq_pi_map hm
    _ = _ := congrArg Measure.pi (funext (meshResidual_component_law hμ))

private theorem bridgeLaw_isProbabilityMeasure (μ : Measure PlanarPath) [IsProbabilityMeasure μ]
    (h : ℝ) (x z : ℂ) : IsProbabilityMeasure (bridgeLaw μ h x z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_bridgePath h x z).aemeasurable).2 inferInstance

private theorem reattachMesh_map_pi (μ : Measure PlanarPath) [IsProbabilityMeasure μ] {n : ℕ}
    (z : Vertices n) :
    Measure.map (fun r => reattachMesh (z, r))
        (Measure.pi (fun _ : MeshCell n => bridgeLaw μ (meshStep n) 0 0)) =
      Measure.pi (meshBridgeLaw μ z) := by
  let f (i : MeshCell n) : PlanarPath → PlanarPath := reattachChord (z i.castSucc) (z i.succ)
  have hf (i : MeshCell n) : Measurable (f i) := measurable_reattachChord _ _
  have hMap (i : MeshCell n) :
      Measure.map (f i) (bridgeLaw μ (meshStep n) 0 0) = meshBridgeLaw μ z i :=
    reattachChord_map_bridgeLaw μ _ _ _
  letI : ∀ i : MeshCell n, SigmaFinite (Measure.map (f i) (bridgeLaw μ (meshStep n) 0 0)) :=
    fun i => by
      rw [hMap]
      letI := bridgeLaw_isProbabilityMeasure μ (meshStep n) (z i.castSucc) (z i.succ)
      exact inferInstanceAs (SigmaFinite (bridgeLaw μ (meshStep n) (z i.castSucc) (z i.succ)))
  change Measure.map (fun r i => f i (r i))
      (Measure.pi (fun _ : MeshCell n => bridgeLaw μ (meshStep n) 0 0)) = _
  rw [Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
  simp_rw [hMap]

private theorem meshTime_last_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    meshTime n (Fin.last (meshSize n)) = 1 := by
  have hp : 0 < n ^ 10 := pow_pos (by omega : 0 < n) _
  have hsize : 0 < meshSize n := by unfold meshSize; omega
  have hd : (meshSize n : ℝ) ≠ 0 := by exact_mod_cast hsize.ne'
  apply Subtype.ext
  change (meshSize n : ℝ) / (meshSize n : ℝ) = (1 : ℝ)
  exact div_self hd

private noncomputable def pinMeshVertices {n : ℕ} (z : Vertices n) : Vertices n :=
  fun j => z j - (meshTime n j : ℝ) • z (Fin.last (meshSize n))

private theorem measurable_pinMeshVertices (n : ℕ) : Measurable (pinMeshVertices (n := n)) := by
  apply Measurable.of_eval
  intro j
  change Measurable (fun z : Vertices n => z j - (meshTime n j : ℝ) • z (Fin.last (meshSize n)))
  exact (measurable_pi_apply j).sub ((measurable_pi_apply _).const_smul (meshTime n j : ℝ))

private theorem meshVertices_pinned {n : ℕ} (hn : 3 ≤ n) (w : PlanarPath) :
    meshVertices (bridgePath 1 0 0 w) n = pinMeshVertices (meshVertices w n) := by
  funext j
  change bridgePath 1 0 0 w (meshTime n j) =
    w (meshTime n j) - (meshTime n j : ℝ) • w (meshTime n (Fin.last (meshSize n)))
  rw [meshTime_last_of_three_le hn]
  simp [bridgePath]

/-- The mesh vertices and the entire residual vector have a joint product law
for both the original motion and its endpoint-pinned loop. -/
theorem mesh_joint_residual_law {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (hn : 3 ≤ n) (loop : Bool) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    Measure.map (fun w => (meshVertices w n, meshResidual w)) P =
      (Measure.map (fun w => meshVertices w n) P).prod
        (Measure.pi (fun _ : MeshCell n => bridgeLaw μ (meshStep n) 0 0)) := by
  letI := hμ.probability
  let V : PlanarPath → Vertices n := fun w => meshVertices w n
  let R : PlanarPath → MeshPaths n := meshResidual
  have hV : Measurable V := measurable_meshVertices n
  have hR : Measurable R := measurable_meshResidual n
  cases loop
  · change Measure.map (fun w => (V w, R w)) μ = _
    rw [← meshResidual_law hμ n]
    exact (meshVertices_indep_residual hμ n).map_prod_eq_prod_map_map hV.aemeasurable hR.aemeasurable
  · let B : PlanarPath → PlanarPath := bridgePath 1 0 0
    have hB : Measurable B := measurable_bridgePath 1 0 0
    have hVB : V ∘ B = pinMeshVertices ∘ V := funext (meshVertices_pinned hn)
    have hRB : R ∘ B = R := funext meshResidual_pinned
    have hI : IndepFun (V ∘ B) R μ := by
      rw [hVB]
      exact (meshVertices_indep_residual hμ n).comp (measurable_pinMeshVertices n) measurable_id
    change Measure.map (fun w => (V w, R w)) (Measure.map B μ) =
      (Measure.map V (Measure.map B μ)).prod (Measure.pi (fun _ : MeshCell n => bridgeLaw μ (meshStep n) 0 0))
    rw [← meshResidual_law hμ n, Measure.map_map (hV.prodMk hR) hB, Measure.map_map hV hB]
    have hPair : (fun w => (V w, R w)) ∘ B = fun w => ((V ∘ B) w, R w) := by
      funext w
      exact congrArg (Prod.mk (V (B w))) (congrFun hRB w)
    rw [hPair]
    exact hI.map_prod_eq_prod_map_map (hV.comp hB).aemeasurable hR.aemeasurable

/-- Exact bounded-test mesh disintegration for the actual Wiener law or pinned loop law. -/
theorem meshBridgeDisintegration_proof (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    (n : ℕ) (hn : 3 ≤ n) (loop : Bool)
    (F : Vertices n → (Fin (meshSize n) → PlanarPath) → ℝ)
    (hF : Measurable (fun p : Vertices n × (Fin (meshSize n) → PlanarPath) => F p.1 p.2))
    (hBound : ∃ K : ℝ, ∀ z w, |F z w| ≤ K) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    (∫ w, F (meshVertices w n) (meshRestriction w) ∂P) =
      ∫ z, (∫ w, F z w ∂Measure.pi (meshBridgeLaw μ z))
        ∂Measure.map (fun w => meshVertices w n) P := by
  letI := hμ.probability
  let P := if loop then bridgeLaw μ 1 0 0 else μ
  let V : PlanarPath → Vertices n := fun w => meshVertices w n
  let R : PlanarPath → MeshPaths n := meshResidual
  let ν := Measure.map V P
  let ρ := Measure.pi (fun _ : MeshCell n => bridgeLaw μ (meshStep n) 0 0)
  have hV : Measurable V := measurable_meshVertices n
  have hR : Measurable R := measurable_meshResidual n
  letI : IsProbabilityMeasure P := by
    cases loop
    · exact hμ.probability
    · exact bridgeLaw_isProbabilityMeasure μ 1 0 0
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  letI : ∀ _ : MeshCell n, IsProbabilityMeasure (bridgeLaw μ (meshStep n) 0 0) :=
    fun _ => bridgeLaw_isProbabilityMeasure μ _ _ _
  letI : IsProbabilityMeasure ρ := by
    dsimp only [ρ]
    infer_instance
  let G (p : Vertices n × MeshPaths n) : ℝ := F p.1 (reattachMesh p)
  have hG : Measurable G := hF.comp (measurable_fst.prodMk (measurable_reattachMesh n))
  obtain ⟨K, hK⟩ := hBound
  have hInt : Integrable G (ν.prod ρ) :=
    (integrable_const K).mono' hG.aestronglyMeasurable
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hK p.1 (reattachMesh p))
  have hJoint : Measure.map (fun w => (V w, R w)) P = ν.prod ρ := mesh_joint_residual_law hμ hn loop
  change (∫ w, F (V w) (meshRestriction w) ∂P) =
    ∫ z, (∫ w, F z w ∂Measure.pi (meshBridgeLaw μ z)) ∂ν
  calc
    _ = ∫ p, G p ∂ν.prod ρ := by
      rw [← hJoint, integral_map (hV.prodMk hR).aemeasurable hG.aestronglyMeasurable]
      apply integral_congr_ae
      exact ae_of_all _ fun w => by simp [G, V, R, reattachMesh_residual]
    _ = ∫ z, (∫ r, G (z, r) ∂ρ) ∂ν := integral_prod _ hInt
    _ = _ := integral_congr_ae (ae_of_all _ fun z => by
      have hm : Measurable (fun r : MeshPaths n => reattachMesh (z, r)) :=
        (measurable_reattachMesh n).comp (measurable_const.prodMk measurable_id)
      have hFz : Measurable (F z) := hF.comp (measurable_const.prodMk measurable_id)
      change (∫ r, F z (reattachMesh (z, r)) ∂ρ) = _
      rw [← integral_map hm.aemeasurable hFz.aestronglyMeasurable, reattachMesh_map_pi μ z])

end BrownianWinding
