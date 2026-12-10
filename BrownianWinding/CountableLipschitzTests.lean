import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

namespace BrownianWinding

open scoped BoundedContinuousFunction

open Set MeasureTheory Filter
open scoped NNReal Topology

variable {X : Type*} [MetricSpace X]

private theorem lipschitz_bounded_mul {f g : X →ᵇ ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    LipschitzWith (‖f‖₊ * L + ‖g‖₊ * K) (f * g : X →ᵇ ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (f x * g x) (f y * g y) ≤ _
  rw [Real.dist_eq, show f x * g x - f y * g y =
    f x * (g x - g y) + (f x - f y) * g y by ring]
  have hfd := hf.dist_le_mul x y
  have hgd := hg.dist_le_mul x y
  rw [Real.dist_eq] at hfd hgd
  have hF : |f x| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
  have hG : |g y| ≤ ‖g‖ := by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm y
  calc
    _ ≤ |f x| * |g x - g y| + |f x - f y| * |g y| := by
      simpa only [abs_mul] using abs_add_le (f x * (g x - g y)) ((f x - f y) * g y)
    _ ≤ ‖f‖ * ((L : ℝ) * dist x y) + ((K : ℝ) * dist x y) * ‖g‖ := by
      exact add_le_add (mul_le_mul hF hgd (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul hfd hG (abs_nonneg _) (by positivity))
    _ = _ := by push_cast; ring

private def disconnectTest (x : X) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => min (dist y x) 1, (continuous_id.dist continuous_const).min continuous_const⟩
    1 (fun u v => by
      change dist (min (dist u x) 1) (min (dist v x) 1) ≤ 1
      rw [Real.dist_eq, abs_le]
      have h (z : X) : 0 ≤ min (dist z x) 1 ∧ min (dist z x) 1 ≤ 1 :=
        ⟨le_min dist_nonneg zero_le_one, min_le_right _ _⟩
      constructor <;> linarith [(h u).1, (h u).2, (h v).1, (h v).2])

private theorem lipschitz_disconnectTest (x : X) : LipschitzWith 1 (disconnectTest x) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (min (dist u x) 1) (min (dist v x) 1) ≤ (1 : ℝ) * dist u v
  rw [one_mul, Real.dist_eq, abs_le]
  have huv := dist_triangle u v x
  have hvu := dist_triangle v u x
  rw [dist_comm v u] at hvu
  by_cases hu : dist u x ≤ 1 <;> by_cases hv : dist v x ≤ 1 <;>
    simp only [min_def, hu, hv, if_true, if_false] <;> constructor <;>
    linarith [show 0 ≤ dist u v from dist_nonneg]

private def restrictedTest (K : Set X) (f : X →ᵇ ℝ) : C(K, ℝ) :=
  ⟨fun x => f x, f.continuous.comp continuous_subtype_val⟩

private def LipschitzRestrictions (K : Set X) : Subalgebra ℝ C(K, ℝ) where
  carrier := {u | ∃ (f : X →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f ∧ restrictedTest K f = u}
  mul_mem' := by
    rintro _ _ ⟨f, F, hF, rfl⟩ ⟨g, G, hG, rfl⟩
    exact ⟨f * g, _, lipschitz_bounded_mul hF hG, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, F, hF, rfl⟩ ⟨g, G, hG, rfl⟩
    exact ⟨f + g, _, hF.add hG, rfl⟩
  zero_mem' := ⟨0, 0, LipschitzWith.const 0, rfl⟩
  one_mem' := ⟨1, 0, LipschitzWith.const 1, rfl⟩
  algebraMap_mem' a :=
    ⟨BoundedContinuousFunction.const X a, 0, LipschitzWith.const a, rfl⟩

private theorem lipschitzRestrictions_separates (K : Set X) : (LipschitzRestrictions K).SeparatesPoints := by
  intro x y hxy
  let f := disconnectTest (x : X)
  refine ⟨⇑(restrictedTest K f), ⟨restrictedTest K f, ⟨f, 1, lipschitz_disconnectTest (x : X), rfl⟩, rfl⟩, ?_⟩
  have hxy' : (y : X) ≠ x := fun he => hxy (Subtype.ext he.symm)
  change min (dist (x : X) x) 1 ≠ min (dist (y : X) x) 1
  rw [dist_self, min_eq_left zero_le_one]
  exact (lt_min (dist_pos.mpr hxy') zero_lt_one).ne

/-- On every compact set there is one countable family of globally bounded
Lipschitz functions uniformly approximating all the restricted bounded
continuous functions. The compact may later be chosen path by path. -/
theorem exists_countable_lipschitz_tests [SecondCountableTopology X]
    (K : Set X) (hK : IsCompact K) :
    ∃ S : Set (X →ᵇ ℝ), S.Countable ∧
      (∀ f ∈ S, ∃ L, LipschitzWith L f) ∧
      (∀ (f : X →ᵇ ℝ) {ε : ℝ}, 0 < ε → ∃ g ∈ S, ∀ x ∈ K, |g x - f x| < ε) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let A := LipschitzRestrictions K
  have hDense : ∀ u : C(K, ℝ), u ∈ closure (A : Set C(K, ℝ)) := by
    intro u
    exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A
      (lipschitzRestrictions_separates K) u
  obtain ⟨T, hT, hTA, hAT⟩ := TopologicalSpace.exists_countable_dense_subset (A : Set C(K, ℝ))
  have hlift (v : T) : ∃ g : X →ᵇ ℝ, (∃ L, LipschitzWith L g) ∧ restrictedTest K g = v.1 := by
    obtain ⟨g, L, hg, hEq⟩ := hTA v.2
    exact ⟨g, ⟨L, hg⟩, hEq⟩
  choose g hg hEq using hlift
  haveI := hT.to_subtype
  refine ⟨range g, countable_range g, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hg v
  · intro f ε hε
    have hU : restrictedTest K f ∈ closure T := closure_minimal hAT isClosed_closure (hDense _)
    obtain ⟨v, hvT, hvClose⟩ := Metric.mem_closure_iff.mp hU ε hε
    refine ⟨g ⟨v,hvT⟩, mem_range_self _, ?_⟩
    intro x hx
    let z : K := ⟨x, hx⟩
    have hDiff := (v - restrictedTest K f).norm_coe_le_norm z
    have hSmall : ‖v - restrictedTest K f‖ < ε := by
      rwa [dist_comm, dist_eq_norm] at hvClose
    have hz : (v - restrictedTest K f) z = g ⟨v,hvT⟩ x - f x := by
      change v z - f x = _
      exact congrArg (fun u : C(K, ℝ) => u z - f x) (hEq ⟨v,hvT⟩).symm
    rw [hz, Real.norm_eq_abs] at hDiff
    exact hDiff.trans_lt hSmall

/-- Uniform approximation on an almost-sure support bounds the difference
of the two test integrals by the mass times the approximation error. -/
theorem boundedTest_integral_error [MeasurableSpace X] [BorelSpace X]
    {P : Measure X} [IsFiniteMeasure P] {K : Set X} (hK : ∀ᵐ x ∂P, x ∈ K)
    {f g : X →ᵇ ℝ} {ε : ℝ} (hε : ∀ x ∈ K, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂P) - ∫ x, g x ∂P| ≤ ε * P.real univ := by
  rw [← integral_sub (f.integrable (μ := P)) (g.integrable (μ := P))]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ _ : X, ε ∂P := by
      refine integral_mono_ae (((f.integrable (μ := P)).sub (g.integrable (μ := P))).abs)
        (integrable_const _) ?_
      refine hK.mono fun x hx => ?_
      change |f x - g x| ≤ ε
      exact hε x hx
    _ = _ := by rw [integral_const]; simp [mul_comm]

/-- Almost-sure convergence for each fixed Lipschitz test implies a single
full-measure event for all bounded continuous tests when the measures are
eventually supported on one compact set of a countable exhaustion. -/
theorem ae_tendsto_all_boundedTests [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Filter ι}
    (P : Ω → ι → Measure X) (Q : Ω → Measure X) (K : ℕ → Set X)
    (hK : ∀ m, IsCompact (K m))
    (hSupport : ∀ᵐ w ∂μ, ∃ (m : ℕ) (C : ℝ), 0 < C ∧ IsFiniteMeasure (Q w) ∧
      (∀ᵐ x ∂Q w, x ∈ K m) ∧ (Q w).real univ ≤ C ∧
      (∀ᶠ i in F, IsFiniteMeasure (P w i) ∧ (∀ᵐ x ∂P w i, x ∈ K m) ∧ (P w i).real univ ≤ C))
    (hTest : ∀ (f : X →ᵇ ℝ) (L : ℝ≥0), LipschitzWith L f →
      ∀ᵐ w ∂μ, Tendsto (fun i => ∫ x, f x ∂P w i) F (𝓝 (∫ x, f x ∂Q w))) :
    ∀ᵐ w ∂μ, ∀ f : X →ᵇ ℝ, Tendsto (fun i => ∫ x, f x ∂P w i) F (𝓝 (∫ x, f x ∂Q w)) := by
  classical
  choose S SCount SLip SApprox using fun m => exists_countable_lipschitz_tests (K m) (hK m)
  have hSimul : ∀ᵐ w ∂μ, ∀ m, ∀ g ∈ S m,
      Tendsto (fun i => ∫ x, g x ∂P w i) F (𝓝 (∫ x, g x ∂Q w)) := by
    apply ae_all_iff.2
    intro m
    letI : Countable (S m) := (SCount m).to_subtype
    have hSubtype : ∀ᵐ w ∂μ, ∀ g : S m,
        Tendsto (fun i => ∫ x, (g.1 : X →ᵇ ℝ) x ∂P w i) F (𝓝 (∫ x, (g.1 : X →ᵇ ℝ) x ∂Q w)) := by
      apply ae_all_iff.2
      intro g
      obtain ⟨L, hL⟩ := SLip m g.1 g.2
      exact hTest g.1 L hL
    exact hSubtype.mono fun _ hw g hg => hw ⟨g, hg⟩
  filter_upwards [hSimul, hSupport] with w hSim hw
  obtain ⟨m, C, hC, hQ, hQK, hQMass, hPS⟩ := hw
  letI : IsFiniteMeasure (Q w) := hQ
  intro f
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / (4 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hgS, hApprox⟩ := SApprox m f hδ
  have hApprox' : ∀ x ∈ K m, |f x - g x| ≤ δ := by
    intro x hx
    rw [abs_sub_comm]
    exact (hApprox x hx).le
  have hQErr := boundedTest_integral_error hQK hApprox'
  have hδC : δ * C = ε / 4 := by dsimp [δ]; field_simp [hC.ne']
  have hlQ : dist (∫ x, g x ∂Q w) (∫ x, f x ∂Q w) ≤ ε / 4 := by
    rw [dist_comm, Real.dist_eq, ← hδC]
    exact hQErr.trans (mul_le_mul_of_nonneg_left hQMass hδ.le)
  have hG := Metric.tendsto_nhds.1 (hSim m g hgS) (ε / 2) (by positivity)
  filter_upwards [hPS, hG] with i hi hg
  letI : IsFiniteMeasure (P w i) := hi.1
  have hlP : dist (∫ x, f x ∂P w i) (∫ x, g x ∂P w i) ≤ ε / 4 := by
    rw [Real.dist_eq, ← hδC]
    exact (boundedTest_integral_error hi.2.1 hApprox').trans (mul_le_mul_of_nonneg_left hi.2.2 hδ.le)
  have htriangle := dist_triangle4 (∫ x, f x ∂P w i) (∫ x, g x ∂P w i)
    (∫ x, g x ∂Q w) (∫ x, f x ∂Q w)
  linarith only [htriangle, hlP, hg, hlQ]

#print axioms ae_tendsto_all_boundedTests

end BrownianWinding
