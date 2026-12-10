import BrownianWinding.Paths
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace BrownianWinding

open MeasureTheory
open scoped BigOperators

/-- Standard planar Gaussian walk realized by its independent steps. -/
noncomputable def gaussianWalkLaw (T : ℕ) : Measure (Fin T → ℂ) :=
  Measure.pi (fun _ => gaussianIncrement 1)

noncomputable def gaussianWalkPosition {T : ℕ} (x : ℂ) (v : Fin T → ℂ) (j : ℕ) : ℂ :=
  x + ∑ i : Fin T, if i.val < j then v i else 0

noncomputable def walkPotential (T : ℕ) (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  ∫ v, ∑ j : Fin T, f (gaussianWalkPosition x v j.val) ∂gaussianWalkLaw T

/-- The singular potential test in the proof of Lemma 5.1. Its value at
zero is the continuous extension of the capped inverse square. -/
noncomputable def inverseSquareTest (z : ℂ) : ℝ :=
  if z = 0 then 1 else min 1 (1 / ‖z‖ ^ 2)

end BrownianWinding
