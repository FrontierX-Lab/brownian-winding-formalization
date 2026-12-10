import BrownianWinding.BridgeMarginal
import BrownianWinding.EndpointLaw
import BrownianWinding.MeshBridgeExit
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Abel

namespace BrownianWinding

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

/-- The two finite, vertex-measurable range and increment conditions of (5.2). -/
def meshRangeIncrementEvent {n : ℕ} (κ : ℝ) : Set (Vertices n) :=
  {z | (∀ j, ‖z j‖ ≤ meshRange κ n) ∧
    (∀ i : Fin (meshSize n), ‖z i.succ - z i.castSucc‖ ≤ meshRadius κ n / 2)}

theorem measurableSet_meshRangeIncrementEvent (n : ℕ) (κ : ℝ) :
    MeasurableSet (meshRangeIncrementEvent (n := n) κ) := by
  have hRange (j : Fin (meshSize n + 1)) :
      MeasurableSet {z : Vertices n | ‖z j‖ ≤ meshRange κ n} :=
    measurableSet_le (measurable_pi_apply j).norm measurable_const
  have hInc (i : Fin (meshSize n)) :
      MeasurableSet {z : Vertices n | ‖z i.succ - z i.castSucc‖ ≤ meshRadius κ n / 2} :=
    measurableSet_le ((measurable_pi_apply i.succ).sub
      (measurable_pi_apply i.castSucc)).norm measurable_const
  simpa only [meshRangeIncrementEvent, ← Set.ofPred_forall, ← Set.ofPred_and] using
    (MeasurableSet.iInter hRange).inter (MeasurableSet.iInter hInc)

private theorem mesh_step_time_diff {n : ℕ} (i : Fin (meshSize n)) :
    (meshTime n i.succ : ℝ) - (meshTime n i.castSucc : ℝ) = meshStep n := by
  change ((i.val + 1 : ℕ) : ℝ) / meshSize n - (i.val : ℝ) / meshSize n = 1 / meshSize n
  rw [← sub_div, Nat.cast_add, Nat.cast_one]
  ring

private theorem mesh_step_le_one {n : ℕ} (hn : 0 < n) :
    0 < meshStep n ∧ meshStep n ≤ 1 := by
  have hpow : 0 < n ^ 10 := pow_pos hn _
  have hmesh : 0 < meshSize n := by unfold meshSize; omega
  have hmesh' : 1 ≤ meshSize n := hmesh
  have hcast : (1 : ℝ) ≤ meshSize n := by exact_mod_cast hmesh'
  unfold meshStep
  exact ⟨div_pos one_pos (by positivity), (div_le_one (by positivity)).2 hcast⟩

/-- A Wiener increment measured in units of its standard deviation has the
unit-time endpoint law. -/
theorem wiener_scaled_increment_map_eq {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {s t : unitInterval} (hst : s < t) :
    Measure.map (fun w : PlanarPath =>
      (Real.sqrt ((t : ℝ) - (s : ℝ)))⁻¹ • (w t - w s)) μ = gaussianIncrement 1 := by
  let d : ℝ := (t : ℝ) - (s : ℝ)
  let c : ℝ := (Real.sqrt d)⁻¹
  have hd : 0 < d := sub_pos.mpr hst
  have heq : c ^ 2 * d = 1 := by
    dsimp only [c]
    rw [inv_pow, Real.sq_sqrt hd.le, inv_mul_cancel₀ hd.ne']
  have hs : Measurable (fun z : ℂ => c • z) := measurable_id.const_smul c
  have hX : Measurable (fun w : PlanarPath => w t - w s) :=
    (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  change Measure.map ((fun z : ℂ => c • z) ∘ (fun w : PlanarPath => w t - w s)) μ = _
  rw [← Measure.map_map hs hX, hμ.gaussianIncrements s t hst.le]
  let variance : ℝ≥0 := NNReal.mk d hd.le
  change Measure.map (fun z : ℂ => c • z) (gaussianIncrement variance) = _
  refine (gaussianIncrement_map_real_smul variance c).trans (congrArg gaussianIncrement ?_)
  change (c ^ 2 * d).toNNReal = 1
  rw [heq, Real.toNNReal_one]

/-- A standard-deviation bound for an individual increment. It uses the
same Wiener maximal input as the uniform range estimate. -/
theorem wiener_increment_tail {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {s t : unitInterval} (hst : s < t) {a : ℝ} (ha : 0 ≤ a) :
    μ {w | a * Real.sqrt ((t : ℝ) - (s : ℝ)) ≤ ‖w t - w s‖} ≤
      ENNReal.ofReal (4 * Real.exp (-a ^ 2 / 8)) := by
  let d : ℝ := (t : ℝ) - (s : ℝ)
  let c : ℝ := (Real.sqrt d)⁻¹
  let X (w : PlanarPath) : ℂ := c • (w t - w s)
  let S : Set ℂ := {z | a ≤ ‖z‖}
  have hd : 0 < d := sub_pos.mpr hst
  have hroot := Real.sqrt_pos.2 hd
  have hc : 0 ≤ c := inv_nonneg.mpr hroot.le
  have hm : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hX : Measurable X := ((ContinuousMap.measurable_eval _).sub
    (ContinuousMap.measurable_eval _)).const_smul c
  have hEvent : {w : PlanarPath | a * Real.sqrt d ≤ ‖w t - w s‖} = X ⁻¹' S := by
    ext w
    change a * Real.sqrt d ≤ ‖w t - w s‖ ↔ a ≤ ‖c • (w t - w s)‖
    rw [norm_smul, Real.norm_of_nonneg hc]
    change a * Real.sqrt d ≤ ‖w t - w s‖ ↔ a ≤ (Real.sqrt d)⁻¹ * ‖w t - w s‖
    rw [mul_comm ((Real.sqrt d)⁻¹), ← div_eq_mul_inv, le_div_iff₀ hroot]
  rw [hEvent, ← Measure.map_apply hX hm, wiener_scaled_increment_map_eq hμ hst,
    ← wiener_terminal_law hμ, Measure.map_apply (ContinuousMap.measurable_eval _) hm]
  refine (measure_mono (t := {w : PlanarPath | a ≤ ‖w‖}) fun w hw => ?_).trans
    (wiener_sup_tail μ hμ ha)
  have hw' : a ≤ ‖w 1‖ := hw
  exact hw'.trans (w.norm_coe_le_norm 1)

private theorem centered_bridge_increment {s t : unitInterval} (w : PlanarPath) :
    bridgePath 1 0 0 w t - bridgePath 1 0 0 w s =
      (w t - w s) - ((t : ℝ) - (s : ℝ)) • w 1 := by
  simp only [bridgePath, ContinuousMap.coe_mk, smul_zero, zero_add,
    Real.sqrt_one, one_smul, sub_smul]
  abel

/-- The joint range/increment failure probability for either path law.
For the bridge, the endpoint correction uses the same Wiener sample. -/
theorem meshRangeIncrements_exponential (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {n : ℕ} (hn : 0 < n) (κ : ℝ) (loop : Bool) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    P ((fun w => meshVertices w n) ⁻¹' meshRangeIncrementEvent κ)ᶜ ≤
      ENNReal.ofReal (4 * ((meshSize n : ℝ) + 1) *
        Real.exp (-(meshRange κ n) ^ 2 / 128)) := by
  classical
  let R := meshRange κ n
  let h := meshStep n
  let B : Set PlanarPath := ((fun w => meshVertices w n) ⁻¹' meshRangeIncrementEvent κ)ᶜ
  let B₀ : Set PlanarPath := {w | R / 4 ≤ ‖w‖}
  let Bᵢ (i : Fin (meshSize n)) : Set PlanarPath :=
    {w | (R / 4) * Real.sqrt h ≤ ‖w (meshTime n i.succ) - w (meshTime n i.castSucc)‖}
  let E := ENNReal.ofReal (4 * Real.exp (-R ^ 2 / 128))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hh := mesh_step_le_one hn
  have hhroot : h ≤ Real.sqrt h := Real.le_sqrt_self_iff.mpr hh.2
  have hB : MeasurableSet B := by
    have hv : Measurable (fun w : PlanarPath => meshVertices w n) :=
      Measurable.of_eval fun j => ContinuousMap.measurable_eval (meshTime n j)
    exact ((measurableSet_meshRangeIncrementEvent n κ).preimage hv).compl
  have hBad (w : PlanarPath) (hw : w ∉ B₀ ∪ ⋃ i, Bᵢ i) :
      w ∉ B ∧ bridgePath 1 0 0 w ∉ B := by
    have hw₀ : ‖w‖ < R / 4 := lt_of_not_ge fun hw₀ => hw (.inl hw₀)
    have hwᵢ (i : Fin (meshSize n)) :
        ‖w (meshTime n i.succ) - w (meshTime n i.castSucc)‖ < (R / 4) * Real.sqrt h :=
      lt_of_not_ge fun hi => hw (.inr (Set.mem_iUnion.2 ⟨i, hi⟩))
    have hy : (R / 4) * Real.sqrt h ≤ meshRadius κ n / 2 := by
      change (R / 4) * Real.sqrt h ≤ R * Real.sqrt h / 2
      nlinarith only [mul_nonneg hR (Real.sqrt_nonneg h)]
    have hm : meshVertices w n ∈ meshRangeIncrementEvent κ := by
      refine ⟨fun j => (w.norm_coe_le_norm _).trans (by linarith),
        fun i => (hwᵢ i).le.trans hy⟩
    have hbridge : meshVertices (bridgePath 1 0 0 w) n ∈ meshRangeIncrementEvent κ := by
      constructor
      · intro j
        have hdist := bridgePath_dist_le 1 0 0 w (meshTime n j)
        simp only [dist_zero_right, sub_zero, norm_zero, Real.sqrt_one, one_mul, zero_add] at hdist
        exact hdist.trans (by linarith)
      · intro i
        change ‖bridgePath 1 0 0 w (meshTime n i.succ) -
          bridgePath 1 0 0 w (meshTime n i.castSucc)‖ ≤ R * Real.sqrt h / 2
        rw [centered_bridge_increment, mesh_step_time_diff]
        change ‖(w (meshTime n i.succ) - w (meshTime n i.castSucc)) - h • w 1‖ ≤ _
        calc
          _ ≤ ‖w (meshTime n i.succ) - w (meshTime n i.castSucc)‖ + ‖h • w 1‖ :=
            norm_sub_le _ _
          _ ≤ (R / 4) * Real.sqrt h + h * (R / 4) := by
            rw [norm_smul, Real.norm_of_nonneg hh.1.le]
            exact add_le_add (hwᵢ i).le
              (mul_le_mul_of_nonneg_left ((w.norm_coe_le_norm 1).trans hw₀.le) hh.1.le)
          _ ≤ R * Real.sqrt h / 2 := by
            have hmul := mul_le_mul_of_nonneg_right hhroot (by positivity : 0 ≤ R / 4)
            linarith only [hmul]
    exact ⟨fun hwB => hwB hm, fun hwB => hwB hbridge⟩
  have hB₀ : μ B₀ ≤ E := by
    have h := wiener_sup_tail μ hμ (by positivity : 0 ≤ R / 4)
    simpa only [B₀, E, show -(R / 4) ^ 2 / 8 = -R ^ 2 / 128 by ring] using h
  have hBᵢ (i : Fin (meshSize n)) : μ (Bᵢ i) ≤ E := by
    have ht : meshTime n i.castSucc < meshTime n i.succ := by
      change (meshTime n i.castSucc : ℝ) < (meshTime n i.succ : ℝ)
      apply sub_pos.mp
      rw [mesh_step_time_diff]
      exact hh.1
    have hBound := wiener_increment_tail hμ ht (by positivity : 0 ≤ R / 4)
    simpa only [Bᵢ, E, h, mesh_step_time_diff,
      show -(R / 4) ^ 2 / 8 = -R ^ 2 / 128 by ring] using hBound
  have hUnion : μ (B₀ ∪ ⋃ i, Bᵢ i) ≤ E + ∑ _i : Fin (meshSize n), E :=
    (measure_union_le _ _).trans (add_le_add hB₀ (
      (measure_iUnion_le Bᵢ).trans (by
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun i _ => hBᵢ i)))
  have hSum : E + ∑ _i : Fin (meshSize n), E =
      ENNReal.ofReal (4 * ((meshSize n : ℝ) + 1) * Real.exp (-R ^ 2 / 128)) := by
    have hreal : 0 ≤ 4 * Real.exp (-R ^ 2 / 128) := by positivity
    have hsum : (∑ _i : Fin (meshSize n), E) =
        ENNReal.ofReal (∑ _i : Fin (meshSize n), 4 * Real.exp (-R ^ 2 / 128)) := by
      simp only [E, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hreal)]
    rw [hsum]
    have hs : 0 ≤ ∑ _i : Fin (meshSize n), 4 * Real.exp (-R ^ 2 / 128) :=
      Finset.sum_nonneg fun _ _ => hreal
    unfold E
    rw [← ENNReal.ofReal_add hreal hs]
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  change (if loop then bridgeLaw μ 1 0 0 else μ) B ≤ _
  cases loop
  · change μ B ≤ _
    refine (measure_mono fun w hw => ?_).trans (hUnion.trans_eq hSum)
    exact not_not.mp (fun h => (hBad w h).1 hw)
  · change (Measure.map (bridgePath 1 0 0) μ) B ≤ _
    rw [Measure.map_apply (measurable_bridgePath 1 0 0) hB]
    refine (measure_mono fun w hw => ?_).trans (hUnion.trans_eq hSum)
    exact not_not.mp (fun h => (hBad w h).2 hw)

/-- The range and increment conditions hold outside a polynomially small
event, uniformly in mesh size, in the motion and in the unit bridge. -/
theorem meshRangeIncrementsProbability (μ : Measure PlanarPath) (hμ : IsPlanarWienerLaw μ)
    {β κ : ℝ} (hβ : 0 < β) (hκ : 128 * (β + 10) ≤ κ) {n : ℕ} (hn : 3 ≤ n)
    (loop : Bool) :
    let P := if loop then bridgeLaw μ 1 0 0 else μ
    P ((fun w => meshVertices w n) ⁻¹' meshRangeIncrementEvent κ)ᶜ ≤
      ENNReal.ofReal (12 * (n : ℝ) ^ (-β)) := by
  have hn' : 0 < n := by omega
  refine (meshRangeIncrements_exponential μ hμ hn' κ loop).trans (ENNReal.ofReal_le_ofReal ?_)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn'
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hκ₀ : 0 ≤ κ := by linarith
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn₁
  have hTnat : meshSize n ≤ n ^ 10 + 1 := by unfold meshSize; omega
  have hT : (meshSize n : ℝ) ≤ (n : ℝ) ^ 10 + 1 := by exact_mod_cast hTnat
  have hp : 1 ≤ (n : ℝ) ^ 10 := one_le_pow₀ hn₁
  have hA : 4 * ((meshSize n : ℝ) + 1) ≤ 12 * (n : ℝ) ^ 10 := by linarith
  have hExpo : Real.exp (-(meshRange κ n) ^ 2 / 128) ≤ (n : ℝ) ^ (-(β + 10)) := by
    rw [meshRange, Real.sq_sqrt (mul_nonneg hκ₀ hlog), Real.rpow_def_of_pos hn₀]
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hκ hlog
    nlinarith only [hm]
  calc
    _ ≤ (12 * (n : ℝ) ^ 10) * (n : ℝ) ^ (-(β + 10)) :=
      mul_le_mul hA hExpo (Real.exp_pos _).le (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_natCast (n : ℝ) 10, ← Real.rpow_add hn₀]
      norm_num only [Nat.cast_ofNat]
      rw [show (10 : ℝ) + -(β + 10) = -β by ring]

#print axioms wiener_scaled_increment_map_eq
#print axioms meshRangeIncrementsProbability

end BrownianWinding
