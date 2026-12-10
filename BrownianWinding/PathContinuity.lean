import BrownianWinding.Paths
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

namespace BrownianWinding

open Set MeasureTheory
open scoped Topology ENNReal

/-- The path-observation pairs which avoid each other. -/
def AdmissiblePoint : Set (PlanarPath × ℂ) :=
  {q | q.2 ∉ pathTrace q.1}

private theorem avoid_ne (q : AdmissiblePoint) (t : unitInterval) :
    q.val.1 t - q.val.2 ≠ 0 :=
  sub_ne_zero.mpr fun ht => q.prop ⟨t, ht⟩

/-- Normalizing by the initial displacement makes the lift start at a
fixed point of the exponential cover for every admissible pair. -/
noncomputable def normalizedPathFamily :
    C(unitInterval × AdmissiblePoint, {z : ℂ // z ≠ 0}) := by
  have hEval : Continuous (fun p : unitInterval × AdmissiblePoint => p.2.val.1 p.1) := by
    exact continuous_eval.comp
      (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk continuous_fst)
  have hEvalZero : Continuous (fun p : unitInterval × AdmissiblePoint => p.2.val.1 0) := by
    exact (continuous_eval_const 0).comp
      ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)
  have hy : Continuous (fun p : unitInterval × AdmissiblePoint => p.2.val.2) :=
    (continuous_snd.comp continuous_subtype_val).comp continuous_snd
  exact ⟨fun p => ⟨(p.2.val.1 p.1 - p.2.val.2) / (p.2.val.1 0 - p.2.val.2),
      div_ne_zero (avoid_ne p.2 p.1) (avoid_ne p.2 0)⟩,
    ((hEval.sub hy).div (hEvalZero.sub hy) (fun p => avoid_ne p.2 0)).subtype_mk _⟩

private theorem normalizedPathFamily_zero (q : AdmissiblePoint) :
    normalizedPathFamily (0, q) = ⟨Complex.exp 0, Complex.exp_ne_zero 0⟩ := by
  apply Subtype.ext
  change (q.val.1 0 - q.val.2) / (q.val.1 0 - q.val.2) = Complex.exp 0
  rw [div_self (avoid_ne q 0), Complex.exp_zero]

/-- The covering homotopy lift is continuous jointly in path and observation
point throughout the admissible set. -/
noncomputable def normalizedLiftFamily : C(unitInterval × AdmissiblePoint, ℂ) :=
  Complex.isCoveringMap_exp.liftHomotopy normalizedPathFamily
    (.const AdmissiblePoint 0) normalizedPathFamily_zero

private theorem exp_normalizedLiftFamily (t : unitInterval) (q : AdmissiblePoint) :
    Complex.exp (normalizedLiftFamily (t, q)) =
      (q.val.1 t - q.val.2) / (q.val.1 0 - q.val.2) := by
  unfold normalizedLiftFamily
  exact congrArg (fun z : {z : ℂ // z ≠ 0} => (z : ℂ))
    (congr_fun (Complex.isCoveringMap_exp.liftHomotopy_lifts normalizedPathFamily
      (.const AdmissiblePoint 0) normalizedPathFamily_zero) (t, q))

private theorem normalizedLiftFamily_zero (q : AdmissiblePoint) :
    normalizedLiftFamily (0, q) = 0 :=
  Complex.isCoveringMap_exp.liftHomotopy_zero normalizedPathFamily
    (.const AdmissiblePoint 0) normalizedPathFamily_zero q

theorem angularIncrement_eq_normalizedLift (q : AdmissiblePoint) :
    angularIncrement q.val.1 q.val.2 = (normalizedLiftFamily (1, q)).im := by
  let H : PlanarPath :=
    ⟨fun t => normalizedLiftFamily (t, q) + Complex.log (q.val.1 0 - q.val.2), by
      exact (normalizedLiftFamily.continuous.comp
        (continuous_id.prodMk continuous_const)).add continuous_const⟩
  have hH : H = logLift q.val.1 q.val.2 q.prop := by
    unfold logLift
    apply (Complex.isCoveringMap_exp.eq_liftPath_iff' _).2
    constructor
    · funext t
      apply Subtype.ext
      change Complex.exp (normalizedLiftFamily (t, q) + Complex.log (q.val.1 0 - q.val.2))
        = q.val.1 t - q.val.2
      rw [Complex.exp_add, exp_normalizedLiftFamily, Complex.exp_log (avoid_ne q 0),
        div_mul_cancel₀ _ (avoid_ne q 0)]
    · change normalizedLiftFamily (0, q) + Complex.log (q.val.1 0 - q.val.2) =
        Complex.log (q.val.1 0 - q.val.2)
      rw [normalizedLiftFamily_zero, zero_add]
  have havoid : q.val.2 ∉ pathTrace q.val.1 := q.prop
  rw [angularIncrement, dif_pos havoid, ← hH]
  change ((normalizedLiftFamily (1, q) + Complex.log (q.val.1 0 - q.val.2)) -
    (normalizedLiftFamily (0, q) + Complex.log (q.val.1 0 - q.val.2))).im = _
  rw [normalizedLiftFamily_zero, zero_add, add_sub_cancel_right]

theorem continuousOn_angularIncrement :
    ContinuousOn (fun q : PlanarPath × ℂ => angularIncrement q.1 q.2) AdmissiblePoint := by
  apply continuousOn_iff_continuous_restrict.2
  have h : Continuous (fun q : AdmissiblePoint => (normalizedLiftFamily (1, q)).im) :=
    Complex.continuous_im.comp (normalizedLiftFamily.continuous.comp
      ((continuous_const : Continuous (fun _ : AdmissiblePoint => (1 : unitInterval))).prodMk continuous_id))
  convert h using 1
  funext q
  exact angularIncrement_eq_normalizedLift q

/-- Upgrade an almost-everywhere identity of continuous endpoint formulas to
a pointwise identity on their open endpoint domain. -/
theorem endpoint_eq_of_ae {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (h : f =ᵐ[(volume : Measure ℂ).restrict U] g) :
    EqOn f g U :=
  Measure.eqOn_open_of_ae_eq h hU hf hg

theorem isClosed_pathTrace_joint : IsClosed {p : PlanarPath × ℂ | p.2 ∈ pathTrace p.1} := by
  let A : Set ((PlanarPath × ℂ) × unitInterval) := {q | q.1.1 q.2 = q.1.2}
  have hA : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
  have heq : {p : PlanarPath × ℂ | p.2 ∈ pathTrace p.1} = Prod.fst '' A := by
    ext p
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨(p, t), ht, rfl⟩
    · rintro ⟨⟨p', t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hA

theorem isClosed_closingChord_joint : IsClosed {p : PlanarPath × ℂ | p.2 ∈ closingChord p.1} := by
  let A : Set ((PlanarPath × ℂ) × unitInterval) :=
    {q | (1 - (q.2 : ℝ)) • q.1.1 0 + (q.2 : ℝ) • q.1.1 1 = q.1.2}
  have hA : IsClosed A := isClosed_eq (by fun_prop) (by fun_prop)
  have heq : {p : PlanarPath × ℂ | p.2 ∈ closingChord p.1} = Prod.fst '' A := by
    ext p
    change p.2 ∈ segment ℝ (p.1 0) (p.1 1) ↔ p ∈ Prod.fst '' A
    rw [segment_eq_image]
    constructor
    · rintro ⟨t, ht, ht'⟩
      exact ⟨(p, ⟨t, ht⟩), ht', rfl⟩
    · rintro ⟨⟨p', t⟩, ht, rfl⟩
      exact ⟨(t : ℝ), t.property, ht⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hA


theorem isOpen_admissiblePoint : IsOpen AdmissiblePoint :=
  isClosed_pathTrace_joint.isOpen_compl

theorem measurable_angularIncrement_joint :
    Measurable (fun p : PlanarPath × ℂ => angularIncrement p.1 p.2) := by
  classical
  have h := continuousOn_angularIncrement.measurable_piecewise
    (g := fun _ => (0 : ℝ)) continuousOn_const isOpen_admissiblePoint.measurableSet
  convert h using 1
  funext p
  by_cases hp : p ∈ AdmissiblePoint
  · simp [Set.piecewise, hp]
  · have h' : ¬ p.2 ∉ pathTrace p.1 := hp
    simp [Set.piecewise, hp, angularIncrement, h']

theorem measurable_chordClosedIndex_joint :
    Measurable (fun p : PlanarPath × ℂ => chordClosedIndex p.1 p.2) := by
  unfold chordClosedIndex
  apply Int.measurable_floor.comp
  have hEval (t : unitInterval) : Measurable (fun p : PlanarPath × ℂ => p.1 t) :=
    (ContinuousMap.measurable_eval t).comp measurable_fst
  have hEndpoint : Measurable (fun p : PlanarPath × ℂ =>
      Complex.arg ((p.1 1 - p.2) / (p.1 0 - p.2))) :=
    Complex.measurable_arg.comp (((hEval 1).sub measurable_snd).div
      ((hEval 0).sub measurable_snd))
  exact ((measurable_angularIncrement_joint.sub hEndpoint).div measurable_const).add
    measurable_const

theorem measurableSet_chordSector_joint (n : ℤ) :
    MeasurableSet {p : PlanarPath × ℂ | p.2 ∈ sector .chord p.1 n} :=
  isClosed_pathTrace_joint.measurableSet.compl.inter
    (isClosed_closingChord_joint.measurableSet.compl.inter
      (measurableSet_eq_fun measurable_chordClosedIndex_joint measurable_const))

theorem measurableSet_chordSector (w : PlanarPath) (n : ℤ) :
    MeasurableSet (sector .chord w n) :=
  (measurableSet_chordSector_joint n).preimage (measurable_const.prodMk measurable_id)

theorem measurableSet_sector_joint (c : Convention) (n : ℤ) :
    MeasurableSet {p : PlanarPath × ℂ | p.2 ∈ sector c p.1 n} := by
  cases c with
  | chord => exact measurableSet_chordSector_joint n
  | angle =>
    exact isOpen_admissiblePoint.measurableSet.inter
      ((measurableSet_le measurable_const measurable_angularIncrement_joint).inter
        (measurableSet_lt measurable_angularIncrement_joint measurable_const))
  | werner =>
    let φ (p : PlanarPath × ℂ) := Complex.arg (p.1 0 - p.2)
    have hEval : Measurable (fun p : PlanarPath × ℂ => p.1 0) :=
      (ContinuousMap.measurable_eval 0).comp measurable_fst
    have hφ : Measurable φ := Complex.measurable_arg.comp (hEval.sub measurable_snd)
    have hShift : Measurable (fun p : PlanarPath × ℂ =>
        if φ p < 0 then φ p + 2 * Real.pi else φ p) :=
      Measurable.ite (measurableSet_lt hφ measurable_const) (hφ.add measurable_const) hφ
    have hA := measurable_angularIncrement_joint.add hShift
    exact isOpen_admissiblePoint.measurableSet.inter
      ((measurableSet_le measurable_const hA).inter
        (measurableSet_lt hA measurable_const))

theorem measurable_sectorArea (c : Convention) (n : ℤ) :
    Measurable (fun w : PlanarPath => sectorArea c w n) :=
  (measurable_measure_prodMk_left (ν := (volume : Measure ℂ))
    (measurableSet_sector_joint c n)).ennreal_toReal

theorem measurable_cumulativeArea (N : ℕ) :
    Measurable (fun w : PlanarPath => cumulativeArea w N) := by
  have h : MeasurableSet {p : PlanarPath × ℂ | p.2 ∈ cumulativeSector p.1 N} :=
    isOpen_admissiblePoint.measurableSet.inter
      (isClosed_closingChord_joint.measurableSet.compl.inter
        (measurableSet_le measurable_const measurable_chordClosedIndex_joint))
  exact (measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) h).ennreal_toReal

end BrownianWinding
