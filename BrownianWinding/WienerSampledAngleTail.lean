import BrownianWinding.FreedmanSums
import BrownianWinding.WienerAngularConditional

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- The principal argument attached to one edge of a sampled path. -/
noncomputable def sampledAngleIncrement (t : ℕ → unitInterval) (y : ℂ) (j : ℕ) (w : PlanarPath) : ℝ :=
  Complex.arg ((w (t (j + 1)) - y) / (w (t j) - y))

/-- The predictable angular second-moment cap at the left endpoint. -/
noncomputable def sampledAngleVarianceCap (t : ℕ → unitInterval) (y : ℂ) (C : ℝ)
    (j : ℕ) (w : PlanarPath) : ℝ :=
  C * min 1 (((t (j + 1) : ℝ) - (t j : ℝ)) / ‖w (t j) - y‖ ^ 2)

/-- The actual sampled Wiener angles satisfy the finite-sum Freedman bound. -/
theorem sampledWienerAngle_freedman :
    ∃ C > 0, ∀ {μ : Measure PlanarPath}, IsPlanarWienerLaw μ → ∀ N : ℕ,
      ∀ t : ℕ → unitInterval, Monotone t → (∀ j < N, t j < t (j + 1)) →
      ∀ y : ℂ, y ≠ 0 → ∀ {x v : ℝ}, 0 ≤ x → 0 < v → (x / (2 * v)) * Real.pi ≤ 1 →
      μ {w | x ≤ |∑ j ∈ Finset.range N, sampledAngleIncrement t y j w| ∧
          (∑ j ∈ Finset.range N, sampledAngleVarianceCap t y C j w) ≤ v} ≤
        ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (4 * v)))) := by
  obtain ⟨C, hC, hStep⟩ := wiener_angularIncrement_condExp_bounds
  refine ⟨C, hC, ?_⟩
  intro μ hμ N t ht hStrict y hy x v hx hv hCut
  letI : IsProbabilityMeasure μ := hμ.probability
  let m := wienerClippedFiltration ∘ t
  let X := sampledAngleIncrement t y
  let D := sampledAngleVarianceCap t y C
  have hLocal (j : ℕ) (hj : j < N) :=
    hStep hμ (hStrict j hj) y (ae_wiener_eval_ne_grid_anchor hμ (t j) hy)
  have hMono : Monotone m := wienerClippedFiltration_mono.comp ht
  have hm : ∀ j ≤ N, m j ≤ (inferInstance : MeasurableSpace PlanarPath) :=
    fun j _ => wienerClippedFiltration_le (t j)
  exact measure_abs_sum_le_freedman μ N m hMono hm X D
    (fun j hj => (hLocal j hj).1) (fun j hj => (hLocal j hj).2.1)
    (fun j hj => (hLocal j hj).2.2.2.1) (fun j hj => (hLocal j hj).2.2.2.2)
    hx hv (fun j hj => ae_of_all _ (hLocal j hj).2.2.1) hCut

/-- Remove the good-variation condition by adding the actual variation tail. -/
theorem measure_sampledAngle_abs_tail_of_freedman {μ : Measure PlanarPath} {N : ℕ}
    {t : ℕ → unitInterval} {y : ℂ} {C x v : ℝ} {p q : ℝ≥0∞}
    (hFred : μ {w | x ≤ |∑ j ∈ Finset.range N, sampledAngleIncrement t y j w| ∧
        (∑ j ∈ Finset.range N, sampledAngleVarianceCap t y C j w) ≤ v} ≤ p)
    (hVar : μ {w | v < ∑ j ∈ Finset.range N, sampledAngleVarianceCap t y C j w} ≤ q) :
    μ {w | x < |∑ j ∈ Finset.range N, sampledAngleIncrement t y j w|} ≤ p + q := by
  let A : Set PlanarPath := {w | x ≤ |∑ j ∈ Finset.range N, sampledAngleIncrement t y j w| ∧
    (∑ j ∈ Finset.range N, sampledAngleVarianceCap t y C j w) ≤ v}
  let B : Set PlanarPath := {w | v < ∑ j ∈ Finset.range N, sampledAngleVarianceCap t y C j w}
  have hSub : {w | x < |∑ j ∈ Finset.range N, sampledAngleIncrement t y j w|} ⊆ A ∪ B := by
    intro w hw
    change x < |∑ j ∈ Finset.range N, sampledAngleIncrement t y j w| at hw
    by_cases h : (∑ j ∈ Finset.range N, sampledAngleVarianceCap t y C j w) ≤ v
    · exact Or.inl ⟨hw.le, h⟩
    · exact Or.inr (lt_of_not_ge h)
  exact (measure_mono hSub).trans ((measure_union_le A B).trans (add_le_add hFred hVar))

end BrownianWinding
