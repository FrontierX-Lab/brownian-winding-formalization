import BrownianWinding.GluedInactive
import BrownianWinding.AffineChord
import BrownianWinding.MeshCore
import BrownianWinding.BridgeKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Maximum planar radius of the path. -/
noncomputable def pathRadius (w : PlanarPath) : ℝ := sSup (range fun s => ‖w s‖)

/-- Target index for angular and Werner sectors, computed from the principal
angle of the endpoint chord and, for Werner's convention, the initial angle. -/
noncomputable def targetIndex (w : PlanarPath) (c : Convention) (k : ℤ) (y : ℂ) : ℤ :=
  let φ := bridgePhi (w 0) (w 1) y
  let φ₀ := Complex.arg (w 0 - y)
  match c with
  | .chord => k
  | .angle => k + if φ < 0 then 1 else 0
  | .werner => k - ⌊(φ + (if φ₀ < 0 then φ₀ + 2 * Real.pi else φ₀)) /
      (2 * Real.pi)⌋

private theorem angularInterval_iff_floor (a : ℝ) (k : ℤ) :
    (2 * Real.pi * (k : ℝ) ≤ a ∧ a < 2 * Real.pi * ((k : ℝ) + 1)) ↔
      ⌊a / (2 * Real.pi)⌋ = k := by
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [Int.floor_eq_iff, le_div_iff₀ hπ, div_lt_iff₀ hπ]
  simp only [mul_comm (2 * Real.pi)]

private theorem floor_principal_chord (w : PlanarPath) (y : ℂ) :
    ⌊bridgePhi (w 0) (w 1) y / (2 * Real.pi)⌋ =
      (if bridgePhi (w 0) (w 1) y < 0 then -1 else 0) := by
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hlo : -Real.pi < bridgePhi (w 0) (w 1) y := Complex.neg_pi_lt_arg _
  have hup : bridgePhi (w 0) (w 1) y ≤ Real.pi := Complex.arg_le_pi _
  split_ifs with hh <;> rw [Int.floor_eq_iff]
  · norm_num
    constructor
    · apply (le_div_iff₀ hπ).2
      linarith [Real.pi_pos]
    · exact div_neg_of_neg_of_pos hh hπ
  · norm_num
    exact ⟨div_nonneg (le_of_not_gt hh) hπ.le,
      (div_lt_iff₀ hπ).2 (by linarith [Real.pi_pos])⟩

/-- The sector condition written as a target chord-closed index. The
geometric equivalence is used off the path and its endpoint segment. -/
theorem mem_sector_iff_targetIndex (w : PlanarPath) (c : Convention) (k : ℤ) (y : ℂ)
    (htrace : y ∉ pathTrace w) (hchord : y ∉ closingChord w) :
    y ∈ sector c w k ↔ chordClosedIndex w y = targetIndex w c k y := by
  let φ := bridgePhi (w 0) (w 1) y
  let j := chordClosedIndex w y
  have hangle : angularIncrement w y = φ + (j : ℝ) * (2 * Real.pi) :=
    angularIncrement_eq_arg_add_index w y htrace
  have hshift (u : ℝ) :
      (angularIncrement w y + u) / (2 * Real.pi) = (j : ℝ) + (φ + u) / (2 * Real.pi) := by
    rw [hangle]
    field_simp [Real.pi_ne_zero]
    <;> ring
  cases c with
  | chord => simp [sector, targetIndex, htrace, hchord]
  | angle =>
    change (_ ∧ _) ↔ j = k + if φ < 0 then 1 else 0
    rw [show (y ∉ pathTrace w ∧ _ : Prop) ↔ _ from ⟨And.right, fun hr => ⟨htrace, hr⟩⟩,
      angularInterval_iff_floor]
    have hu := hshift 0
    simp only [add_zero] at hu
    rw [hu, Int.floor_intCast_add, show ⌊φ / (2 * Real.pi)⌋ = if φ < 0 then -1 else 0
      from floor_principal_chord w y]
    split_ifs <;> omega
  | werner =>
    let φ₀ := Complex.arg (w 0 - y)
    let u := if φ₀ < 0 then φ₀ + 2 * Real.pi else φ₀
    change (y ∉ pathTrace w ∧ (2 * Real.pi * (k : ℝ) ≤ angularIncrement w y + u ∧
      angularIncrement w y + u < 2 * Real.pi * ((k : ℝ) + 1))) ↔
        j = k - ⌊(φ + u) / (2 * Real.pi)⌋
    rw [show (y ∉ pathTrace w ∧ _ : Prop) ↔ _ from ⟨And.right, fun hr => ⟨htrace, hr⟩⟩,
      angularInterval_iff_floor]
    rw [hshift u, Int.floor_intCast_add]
    omega

/-- Werner's normalization changes the target chord index by at most one. -/
theorem wernerTargetIndex_near (w : PlanarPath) (k : ℤ) (y : ℂ) :
    (targetIndex w .werner k y - k).natAbs ≤ 1 := by
  let φ := bridgePhi (w 0) (w 1) y
  let θ := Complex.arg (w 0 - y)
  let u := if θ < 0 then θ + 2 * Real.pi else θ
  have hπ : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hφlo : -Real.pi < φ := Complex.neg_pi_lt_arg _
  have hφhi : φ ≤ Real.pi := Complex.arg_le_pi _
  have hθlo : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hθhi : θ ≤ Real.pi := Complex.arg_le_pi _
  have hu : 0 ≤ u ∧ u < 2 * Real.pi := by
    dsimp [u]
    split_ifs <;> constructor <;> linarith [Real.pi_pos]
  obtain ⟨hulo, huhi⟩ := hu
  let x := (φ + u) / (2 * Real.pi)
  have hxlo : (-1 : ℝ) ≤ x := (le_div_iff₀ hπ).2 (by linarith [Real.pi_pos])
  have hxhi : x < (2 : ℝ) := (div_lt_iff₀ hπ).2 (by linarith [Real.pi_pos])
  have hklo : (-1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by simpa using hxlo)
  have hkhi : ⌊x⌋ < (2 : ℤ) := Int.floor_lt.mpr (by simpa using hxhi)
  change (k - ⌊x⌋ - k).natAbs ≤ 1
  omega

private theorem glueMesh_affineChords {n : ℕ} (z : Vertices n) :
    glueMesh z (fun i => affineChordPath (z i.castSucc) (z i.succ)) = meshPolygon z := by
  ext t
  change meshPolygon z t + (∑ i : Fin (meshSize n),
    let v := cellTime i t
    let w := affineChordPath (z i.castSucc) (z i.succ)
    w v - ((1 - (v : ℝ)) • w 0 + (v : ℝ) • w 1)) = meshPolygon z t
  have hsum : (∑ i : Fin (meshSize n),
      let v := cellTime i t
      let w := affineChordPath (z i.castSucc) (z i.succ)
      w v - ((1 - (v : ℝ)) • w 0 + (v : ℝ) • w 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp only [affineChordPath_zero, affineChordPath_one]
    exact sub_self _
  rw [hsum, add_zero]

private theorem meshCellParameter_first_zero {n : ℕ} (hn : 0 < meshSize n) :
    meshCellParameter (⟨0, hn⟩ : Fin (meshSize n)) 0 = 0 := by
  apply Subtype.ext
  simp [meshCellParameter]

private def lastMeshCell {n : ℕ} (hn : 0 < meshSize n) : Fin (meshSize n) :=
  ⟨meshSize n - 1, by omega⟩

private theorem meshCellParameter_last_one {n : ℕ} (hn : 0 < meshSize n) :
    meshCellParameter (lastMeshCell hn) 1 = 1 := by
  apply Subtype.ext
  change (((meshSize n - 1 : ℕ) : ℝ) + (1 : ℝ)) / (meshSize n : ℝ) = 1
  rw [Nat.cast_sub (by omega : 1 ≤ meshSize n), Nat.cast_one, sub_add_cancel,
    div_self (show (meshSize n : ℝ) ≠ 0 by exact_mod_cast hn.ne')]

open Classical in
/-- The chord-closed degree of a glued path decomposes into the polygon
degree plus the degrees of the active bridges as in (6.2). -/
theorem gluedIndex_eq_sum {n : ℕ} {κ : ℝ} (z : Vertices n)
    (w : Fin (meshSize n) → PlanarPath)
    (hEnds : ∀ i, w i 0 = z i.castSucc ∧ w i 1 = z i.succ)
    (hConfined : ∀ i, w i ∈ staysIn (confinementDisk κ z i)) (y : ℂ)
    (hTube : y ∉ polygonTube z) (hTrace : y ∉ pathTrace (glueMesh z w)) :
    chordClosedIndex (glueMesh z w) y = chordClosedIndex (meshPolygon z) y +
      ∑ i : Fin (meshSize n), if y ∈ confinementDisk κ z i
        then chordClosedIndex (w i) y else 0 := by
  by_cases hn : 0 < meshSize n
  · let e (i : Fin (meshSize n)) := affineChordPath (z i.castSucc) (z i.succ)
    let j₀ : Fin (meshSize n) := ⟨0, hn⟩
    let j₁ := lastMeshCell hn
    have hEndsE (i : Fin (meshSize n)) : e i 0 = z i.castSucc ∧ e i 1 = z i.succ :=
      ⟨affineChordPath_zero _ _, affineChordPath_one _ _⟩
    have hPolygon : glueMesh z e = meshPolygon z := glueMesh_affineChords z
    have hParam0 : meshCellParameter j₀ 0 = 0 := meshCellParameter_first_zero hn
    have hParam1 : meshCellParameter j₁ 1 = 1 := meshCellParameter_last_one hn
    have hzero : glueMesh z w 0 = meshPolygon z 0 := by
      calc
        _ = w j₀ 0 := by simpa only [hParam0] using glueMesh_meshCellParameter z w hEnds j₀ 0
        _ = z j₀.castSucc := (hEnds j₀).1
        _ = e j₀ 0 := (hEndsE j₀).1.symm
        _ = glueMesh z e 0 := by
          simpa only [hParam0] using (glueMesh_meshCellParameter z e hEndsE j₀ 0).symm
        _ = _ := by rw [hPolygon]
    have hone : glueMesh z w 1 = meshPolygon z 1 := by
      calc
        _ = w j₁ 1 := by simpa only [hParam1] using glueMesh_meshCellParameter z w hEnds j₁ 1
        _ = z j₁.succ := (hEnds j₁).2
        _ = e j₁ 1 := (hEndsE j₁).2.symm
        _ = glueMesh z e 1 := by
          simpa only [hParam1] using (glueMesh_meshCellParameter z e hEndsE j₁ 1).symm
        _ = _ := by rw [hPolygon]
    have hTraceP : y ∉ pathTrace (meshPolygon z) := by
      intro hy
      apply hTube
      refine ⟨y, Or.inl hy, ?_⟩
      rw [dist_self]
      unfold tubeRadius
      positivity
    have hTraceE : y ∉ pathTrace (glueMesh z e) := hPolygon.symm ▸ hTraceP
    have hAngW := gluedAngularIncrement_eq_sum hn z w hEnds y hTrace
    have hAngP := gluedAngularIncrement_eq_sum hn z e hEndsE y hTraceE
    rw [hPolygon] at hAngP
    have hstep (i : Fin (meshSize n)) :
        angularIncrement (w i) y - angularIncrement (e i) y =
          (chordClosedIndex (w i) y : ℝ) * (2 * Real.pi) := by
      have hwi := angularIncrement_eq_arg_add_index (w i) y
        (not_mem_pathTrace_of_not_mem_glueMesh hEnds hTrace i)
      have hei : angularIncrement (e i) y = Complex.arg ((z i.succ - y) / (z i.castSucc - y)) :=
        angularIncrement_affineChordPath _ _ _ (not_mem_pathTrace_of_not_mem_glueMesh hEndsE hTraceE i)
      rw [(hEnds i).1, (hEnds i).2] at hwi
      rw [hwi, hei]
      ring
    have hsum : angularIncrement (glueMesh z w) y - angularIncrement (meshPolygon z) y =
        (∑ i : Fin (meshSize n), (chordClosedIndex (w i) y : ℝ)) * (2 * Real.pi) := by
      rw [hAngW, hAngP, ← Finset.sum_sub_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun i _ => hstep i)
    have hangleW := angularIncrement_eq_arg_add_index (glueMesh z w) y hTrace
    have hangleP := angularIncrement_eq_arg_add_index (meshPolygon z) y hTraceP
    rw [hzero, hone] at hangleW
    have hscaled : ((chordClosedIndex (glueMesh z w) y : ℝ) -
        (chordClosedIndex (meshPolygon z) y : ℝ)) * (2 * Real.pi) =
        (∑ i : Fin (meshSize n), (chordClosedIndex (w i) y : ℝ)) * (2 * Real.pi) := by
      calc
        _ = angularIncrement (glueMesh z w) y - angularIncrement (meshPolygon z) y := by
          rw [hangleW, hangleP]
          ring
        _ = _ := hsum
    have hreal := mul_right_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) hscaled
    have hreal' : (chordClosedIndex (glueMesh z w) y : ℝ) =
        (chordClosedIndex (meshPolygon z) y : ℝ) + ∑ i : Fin (meshSize n), (chordClosedIndex (w i) y : ℝ) := by
      linarith only [hreal]
    have hInt : chordClosedIndex (glueMesh z w) y = chordClosedIndex (meshPolygon z) y +
        ∑ i : Fin (meshSize n), chordClosedIndex (w i) y := by exact_mod_cast hreal'
    rw [hInt, sum_bridgeIndices_eq_active_sum z w hConfined y]
  · have hn₀ : meshSize n = 0 := Nat.eq_zero_of_not_pos hn
    letI : IsEmpty (Fin (meshSize n)) := by rw [hn₀]; infer_instance
    have hzero : glueMesh z w = meshPolygon z := by
      ext t
      change meshPolygon z t + (∑ i : Fin (meshSize n),
        let u := cellTime i t
        w i u - ((1 - (u : ℝ)) • w i 0 + (u : ℝ) • w i 1)) = meshPolygon z t
      rw [Fintype.sum_empty, add_zero]
    rw [hzero, Fintype.sum_empty, add_zero]

open Classical in
/-- The total leading coefficient at a location contributed by the active
bridges in §6. -/
noncomputable def activeCoefficient {n : ℕ} (κ : ℝ) (z : Vertices n) (y : ℂ) : ℝ :=
  ∑ i : Fin (meshSize n), if y ∈ confinementDisk κ z i
    then bridgeCoefficient (meshStep n) (z i.castSucc) (z i.succ) y else 0


end BrownianWinding
