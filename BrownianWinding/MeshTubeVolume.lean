import BrownianWinding.GluedPieces
import BrownianWinding.SegmentTube
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Every normalized time is in at least one closed mesh cell. -/
private theorem meshTime_in_cell {n : ℕ} (hT : 0 < meshSize n) (t : unitInterval) :
    ∃ (i : Fin (meshSize n)) (s : unitInterval), meshCellParameter i s = t := by
  let T := meshSize n
  let a : ℝ := (T : ℝ) * (t : ℝ)
  let j := min ⌊a⌋₊ (T - 1)
  have hj : j < T := (min_le_right _ _).trans_lt (by omega)
  have hT₀ : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have ha₀ : 0 ≤ a := mul_nonneg hT₀.le t.2.1
  have haT : a ≤ T := by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left t.2.2 hT₀.le
  have hja : (j : ℝ) ≤ a := by
    have hjFloor : (j : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
    exact hjFloor.trans (Nat.floor_le ha₀)
  have haj : a ≤ (j : ℝ) + 1 := by
    dsimp only [j]
    rcases le_total ⌊a⌋₊ (T - 1) with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one a).le
    · rw [min_eq_right h, Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_one, sub_add_cancel]
      exact haT
  let s : unitInterval := ⟨a - (j : ℝ), ⟨sub_nonneg.mpr hja, sub_le_iff_le_add'.2 haj⟩⟩
  refine ⟨⟨j, hj⟩, s, Subtype.ext ?_⟩
  change ((j : ℝ) + (a - (j : ℝ))) / (T : ℝ) = (t : ℝ)
  rw [show (j : ℝ) + (a - (j : ℝ)) = a by ring]
  exact mul_div_cancel_left₀ _ hT₀.ne'

private theorem meshPolygon_zero_last {n : ℕ} (hT : 0 < meshSize n) (z : Vertices n) :
    meshPolygon z 0 = z 0 ∧ meshPolygon z 1 = z (Fin.last (meshSize n)) := by
  let first : Fin (meshSize n) := ⟨0, hT⟩
  let last : Fin (meshSize n) := ⟨meshSize n - 1, by omega⟩
  have hf : meshCellParameter first 0 = 0 := by
    apply Subtype.ext
    change ((first.val : ℝ) + 0) / (meshSize n : ℝ) = 0
    simp [first]
  have hl : meshCellParameter last 1 = 1 := by
    apply Subtype.ext
    change ((last.val : ℝ) + 1) / (meshSize n : ℝ) = 1
    have hlast : last.val + 1 = meshSize n := by dsimp [last]; omega
    have hlastReal : (last.val : ℝ) + 1 = meshSize n := by exact_mod_cast hlast
    rw [hlastReal, div_self (by exact_mod_cast hT.ne')]
  have hfz : first.castSucc = (0 : Fin (meshSize n + 1)) := Fin.ext rfl
  have hlz : last.succ = Fin.last (meshSize n) := by
    apply Fin.ext
    change meshSize n - 1 + 1 = meshSize n
    omega
  constructor
  · simpa [hf, hfz] using meshPolygon_meshCellParameter z first 0
  · simpa [hl, hlz] using meshPolygon_meshCellParameter z last 1

private theorem meshPolygon_trace_subset {n : ℕ} (hT : 0 < meshSize n) (z : Vertices n) :
    pathTrace (meshPolygon z) ⊆
      ⋃ i : Fin (meshSize n), segment ℝ (z i.castSucc) (z i.succ) := by
  rintro x ⟨t, rfl⟩
  obtain ⟨i, s, rfl⟩ := meshTime_in_cell hT t
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rw [meshPolygon_meshCellParameter, segment_eq_image]
  exact ⟨(s : ℝ), s.property, rfl⟩

private theorem polygonTube_subset_segmentTubes {n : ℕ} (hT : 0 < meshSize n) (z : Vertices n) :
    polygonTube z ⊆
      (⋃ i : Fin (meshSize n), segmentTube (z i.castSucc) (z i.succ) (tubeRadius n)) ∪
        segmentTube (z 0) (z (Fin.last (meshSize n))) (tubeRadius n) := by
  rintro w ⟨u, hu, hw⟩
  rcases hu with hu | hu
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (meshPolygon_trace_subset hT z hu)
    exact Or.inl (Set.mem_iUnion.mpr ⟨i, u, hi, hw⟩)
  · obtain ⟨h₀, h₁⟩ := meshPolygon_zero_last hT z
    rw [closingChord, h₀, h₁] at hu
    exact Or.inr ⟨u, hu, hw⟩

private theorem closedDiskVolume {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (pow_nonneg hr _),
    NNReal.coe_real_pi, mul_comm (r ^ 2)]

/-- Sum the exact rectangle-and-caps bounds for the cells and the closing chord. -/
theorem polygonTube_volume_le_length {n : ℕ} (hT : 0 < meshSize n) (z : Vertices n) :
    (volume (polygonTube z)).toReal ≤
      2 * tubeRadius n * ((∑ i : Fin (meshSize n), ‖z i.succ - z i.castSucc‖) +
        ‖z (Fin.last (meshSize n)) - z 0‖) +
      Real.pi * ((meshSize n : ℝ) + 1) * tubeRadius n ^ 2 := by
  let r := tubeRadius n
  have hr : 0 ≤ r := by unfold r tubeRadius; positivity
  let L (i : Fin (meshSize n)) := ‖z i.succ - z i.castSucc‖
  let lastL := ‖z (Fin.last (meshSize n)) - z 0‖
  let cap := Real.pi * r ^ 2
  let bound (s : ℝ) := 2 * r * s + cap
  let cells (i : Fin (meshSize n)) := segmentTube (z i.castSucc) (z i.succ) r
  let closing := segmentTube (z 0) (z (Fin.last (meshSize n))) r
  have hCap : 0 ≤ cap := by dsimp [cap]; positivity
  have hSeg (a b : ℂ) :
      volume (segmentTube a b r) ≤ ENNReal.ofReal (bound ‖b - a‖) := by
    have h := volume_segmentTube_le hr a b
    rw [closedDiskVolume hr, ← ENNReal.ofReal_add (by positivity) hCap] at h
    exact h
  have hBound (x : ℝ) (hx : 0 ≤ x) : 0 ≤ bound x := by dsimp [bound]; positivity
  have hVol :
      volume (polygonTube z) ≤ ENNReal.ofReal ((∑ i, bound (L i)) + bound lastL) := by
    calc
      _ ≤ volume ((⋃ i, cells i) ∪ closing) := measure_mono (polygonTube_subset_segmentTubes hT z)
      _ ≤ (∑ i, volume (cells i)) + volume closing := (measure_union_le _ _).trans
        (add_le_add (measure_iUnion_fintype_le (volume : Measure ℂ) cells) le_rfl)
      _ ≤ (∑ i, ENNReal.ofReal (bound (L i))) + ENNReal.ofReal (bound lastL) :=
        add_le_add (Finset.sum_le_sum fun i _ => hSeg _ _) (hSeg _ _)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hBound (L i) (norm_nonneg _)),
          ← ENNReal.ofReal_add (Finset.sum_nonneg (fun i _ => hBound (L i) (norm_nonneg _)))
            (hBound lastL (norm_nonneg _))]
  have hTotal : 0 ≤ (∑ i, bound (L i)) + bound lastL :=
    add_nonneg (Finset.sum_nonneg fun i _ => hBound (L i) (norm_nonneg _))
      (hBound lastL (norm_nonneg _))
  apply (ENNReal.toReal_mono ENNReal.ofReal_ne_top hVol).trans
  rw [ENNReal.toReal_ofReal hTotal]
  apply le_of_eq
  simp only [bound, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, cap, L, lastL, r]
  ring

/-- Multiply the square-root time step by the number of cells. -/
private theorem meshSize_mul_sqrt_step {n : ℕ} (hT : 0 < meshSize n) :
    (meshSize n : ℝ) * Real.sqrt (meshStep n) = Real.sqrt (meshSize n) := by
  have ht : 0 < (meshSize n : ℝ) := by exact_mod_cast hT
  have hs : 0 < Real.sqrt (meshSize n : ℝ) := Real.sqrt_pos.2 ht
  rw [meshStep, one_div, Real.sqrt_inv, ← div_eq_mul_inv,
    div_eq_iff hs.ne', Real.mul_self_sqrt ht.le]

/-- The sum of the polygon's mesh-edge lengths and closing-chord length. -/
theorem polygonLength_le_of_vertex_bounds {n : ℕ} (hT : 0 < meshSize n)
    (κ : ℝ) (z : Vertices n) (hOrigin : z 0 = 0)
    (hRange : ∀ i, ‖z i‖ ≤ meshRange κ n)
    (hStep : ∀ i : Fin (meshSize n), ‖z i.succ - z i.castSucc‖ ≤ meshRadius κ n / 2) :
    (∑ i : Fin (meshSize n), ‖z i.succ - z i.castSucc‖) +
        ‖z (Fin.last (meshSize n)) - z 0‖ ≤
      meshRange κ n * Real.sqrt (meshSize n) / 2 + meshRange κ n := by
  have hSum : (∑ i : Fin (meshSize n), ‖z i.succ - z i.castSucc‖) ≤
      meshRange κ n * Real.sqrt (meshSize n) / 2 := by
    calc
      _ ≤ ∑ _ : Fin (meshSize n), meshRadius κ n / 2 :=
        Finset.sum_le_sum fun i _ => hStep i
      _ = (meshSize n : ℝ) * (meshRadius κ n / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by
        rw [meshRadius, show (meshSize n : ℝ) * (meshRange κ n * Real.sqrt (meshStep n) / 2) =
          meshRange κ n * ((meshSize n : ℝ) * Real.sqrt (meshStep n)) / 2 by ring,
          meshSize_mul_sqrt_step hT]
  have hClose : ‖z (Fin.last (meshSize n)) - z 0‖ ≤ meshRange κ n := by
    rw [hOrigin, sub_zero]
    exact hRange _
  exact add_le_add hSum hClose

/-- The good-mesh tube bound from the two vertex bounds in Lemma 5.1. -/
theorem polygonTube_volume_le_of_vertex_bounds {n : ℕ} (hT : 0 < meshSize n)
    (κ : ℝ) (z : Vertices n) (hOrigin : z 0 = 0)
    (hRange : ∀ i, ‖z i‖ ≤ meshRange κ n)
    (hStep : ∀ i : Fin (meshSize n), ‖z i.succ - z i.castSucc‖ ≤ meshRadius κ n / 2) :
    (volume (polygonTube z)).toReal ≤
      2 * tubeRadius n * (meshRange κ n * Real.sqrt (meshSize n) / 2 + meshRange κ n) +
        Real.pi * ((meshSize n : ℝ) + 1) * tubeRadius n ^ 2 := by
  have hScale : 0 ≤ 2 * tubeRadius n := by
    unfold tubeRadius
    positivity
  apply (polygonTube_volume_le_length hT z).trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (polygonLength_le_of_vertex_bounds hT κ z hOrigin hRange hStep)
      hScale) le_rfl

/-- The deterministic expression in Lemma 5.1 is at most a fixed κ-dependent
multiple of n⁻³⁵√log n. -/
theorem meshTubeBound_asymptotic {κ : ℝ} (hκ : 0 ≤ κ) {n : ℕ} (hn : 3 ≤ n) :
    2 * tubeRadius n * (meshRange κ n * Real.sqrt (meshSize n) / 2 + meshRange κ n) +
      Real.pi * ((meshSize n : ℝ) + 1) * tubeRadius n ^ 2 ≤
      (4 * Real.sqrt κ + 6 * Real.pi) * (1 / (n : ℝ) ^ 35) * Real.sqrt (Real.log n) := by
  let x : ℝ := n
  let T : ℝ := meshSize n
  let s := Real.sqrt (Real.log x)
  have hx : 1 ≤ x := by
    change 1 ≤ (n : ℝ)
    exact_mod_cast (show 1 ≤ n by omega)
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hs : (1 / 2 : ℝ) ≤ s := by
    have h₂ : (0 : ℝ) < 2 := by norm_num
    have hx₂ : (2 : ℝ) ≤ x := by
      change (2 : ℝ) ≤ (n : ℝ)
      exact_mod_cast (show 2 ≤ n by omega)
    have hLog := (Real.one_sub_inv_le_log_of_pos h₂).trans (Real.log_le_log h₂ hx₂)
    have hquarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    calc
      _ = Real.sqrt (1 / 4 : ℝ) := hquarter.symm
      _ ≤ Real.sqrt (1 - (2 : ℝ)⁻¹) := Real.sqrt_le_sqrt (by norm_num)
      _ ≤ s := by exact Real.sqrt_le_sqrt hLog
  have hTupper : T ≤ x ^ 10 + 1 := by
    have h : meshSize n ≤ n ^ 10 + 1 := by unfold meshSize; omega
    change (meshSize n : ℝ) ≤ (n : ℝ) ^ 10 + 1
    exact_mod_cast h
  have hpow (k : ℕ) : 1 ≤ x ^ k := one_le_pow₀ hx
  have hT₂ : T + 1 ≤ 3 * x ^ 10 := by linarith only [hTupper, hpow 10]
  have hSqrtT : Real.sqrt T ≤ 2 * x ^ 5 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · calc
        _ ≤ x ^ 10 + 1 := hTupper
        _ ≤ 4 * x ^ 10 := by linarith only [hpow 10]
        _ = _ := by ring
  have hg : meshRange κ n = Real.sqrt κ * s := by rw [meshRange, Real.sqrt_mul hκ]
  have hLen : meshRange κ n * Real.sqrt T / 2 + meshRange κ n ≤
      2 * (Real.sqrt κ * s) * x ^ 5 := by
    rw [hg]
    have hR : 0 ≤ Real.sqrt κ * s := by dsimp [s]; positivity
    have h1 := mul_le_mul_of_nonneg_left hSqrtT hR
    have h2 := mul_le_mul_of_nonneg_left (hpow 5) hR
    nlinarith only [h1, h2]
  have hexact₁ : 2 * (1 / x ^ 40) * (2 * (Real.sqrt κ * s) * x ^ 5) =
      4 * Real.sqrt κ * (1 / x ^ 35) * s := by
    rw [show x ^ 40 = x ^ 5 * x ^ 35 by rw [← pow_add]]
    field_simp [hx₀.ne']
    ring
  have hexact₂ : Real.pi * (3 * x ^ 10) * (1 / x ^ 40) ^ 2 =
      3 * Real.pi * (1 / x ^ 70) := by
    rw [div_pow, one_pow, ← pow_mul, show x ^ (40 * 2) = x ^ 10 * x ^ 70 by rw [← pow_add]]
    field_simp [hx₀.ne']
  have hPower : (1 / x ^ 70) ≤ 1 / x ^ 35 :=
    one_div_le_one_div_of_le (pow_pos hx₀ _) (pow_le_pow_right₀ hx (by decide))
  have hTr := mul_le_mul_of_nonneg_left hLen (show 0 ≤ 2 * (1 / x ^ 40) by positivity)
  have hCap := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT₂ Real.pi_pos.le)
    (sq_nonneg (1 / x ^ 40))
  have hC₁ := mul_le_mul_of_nonneg_left hPower (show 0 ≤ 3 * Real.pi by positivity)
  have hC₂ := mul_le_mul_of_nonneg_left hs (show 0 ≤ 6 * Real.pi * (1 / x ^ 35) by positivity)
  change 2 * (1 / x ^ 40) * (meshRange κ n * Real.sqrt T / 2 + meshRange κ n) +
    Real.pi * (T + 1) * (1 / x ^ 40) ^ 2 ≤
      (4 * Real.sqrt κ + 6 * Real.pi) * (1 / x ^ 35) * s
  rw [hexact₁] at hTr
  rw [hexact₂] at hCap
  nlinarith only [hTr, hCap, hC₁, hC₂]

/-- Both tube-volume inequalities of Lemma 5.1 follow pointwise from the
vertex range, consecutive vertex distances, and the initial vertex at zero. -/
theorem polygonTube_bounds_of_vertex_bounds {n : ℕ} (hn : 3 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ)
    (z : Vertices n) (hOrigin : z 0 = 0)
    (hRange : ∀ i, ‖z i‖ ≤ meshRange κ n)
    (hStep : ∀ i : Fin (meshSize n), ‖z i.succ - z i.castSucc‖ ≤ meshRadius κ n / 2) :
    let α := (volume (polygonTube z)).toReal
    α ≤ 2 * tubeRadius n * (meshRange κ n * Real.sqrt (meshSize n) / 2 + meshRange κ n) +
          Real.pi * ((meshSize n : ℝ) + 1) * tubeRadius n ^ 2 ∧
      α ≤ (4 * Real.sqrt κ + 6 * Real.pi) * (1 / (n : ℝ) ^ 35) * Real.sqrt (Real.log n) := by
  have ht : 0 < meshSize n := by
    have hp : 0 < n ^ 10 := pow_pos (by omega : 0 < n) _
    unfold meshSize
    omega
  have h := polygonTube_volume_le_of_vertex_bounds ht κ z hOrigin hRange hStep
  exact ⟨h, h.trans (meshTubeBound_asymptotic hκ hn)⟩

end BrownianWinding
