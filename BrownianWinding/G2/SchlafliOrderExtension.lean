import BrownianWinding.G2.BesselSeriesRecurrence
import BrownianWinding.G2.SchlafliSmallOrderNormalization
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

namespace BrownianWinding

open Filter MeasureTheory Set
open scoped Topology

private theorem schlafli_eq_bessel_raise_step
    (hSchlafli : ∀ {ν u : ℝ}, 0 < ν → 0 < u →
      HasDerivAt (schlafliI ν) (ν / u * schlafliI ν u + schlafliI (ν + 1) u) u)
    {ν : ℝ} (hν : 0 < ν) (hEqual : ∀ u : ℝ, 0 < u → schlafliI ν u = besselIFirst ν u) :
    ∀ u : ℝ, 0 < u → schlafliI (ν + 1) u = besselIFirst (ν + 1) u := by
  intro u hu
  have hEq : besselIFirst ν =ᶠ[𝓝 u] schlafliI ν := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact (hEqual x hx).symm
  have hDeriv := (hSchlafli hν hu).congr_of_eventuallyEq hEq
  have hDifference := hDeriv.unique (hasDerivAt_besselIFirst_raise hν.le hu)
  rw [hEqual u hu] at hDifference
  exact add_left_cancel hDifference

/-- The exact identity at nonintegral positive orders follows by order raising
from the interval `(0, 1)`. -/
theorem schlafli_eq_bessel_noninteger_of_base
    (hSchlafli : ∀ {ν u : ℝ}, 0 < ν → 0 < u →
      HasDerivAt (schlafliI ν) (ν / u * schlafliI ν u + schlafliI (ν + 1) u) u)
    (hBase : ∀ {ν u : ℝ}, 0 < ν → ν < 1 → 0 < u → schlafliI ν u = besselIFirst ν u)
    {ν u : ℝ} (hν : 0 < ν) (hInteger : ν ∉ range ((↑) : ℕ → ℝ)) (hu : 0 < u) :
    schlafliI ν u = besselIFirst ν u := by
  let n := ⌊ν⌋₊
  let v := ν - (n : ℝ)
  have hv : 0 < v := by
    have hNe : (n : ℝ) ≠ ν := fun he => hInteger ⟨n, he⟩
    exact sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hν.le) hNe)
  have hv' : v < 1 := by
    dsimp [v, n]
    linarith only [Nat.lt_floor_add_one ν]
  have hAll (j : ℕ) : ∀ x : ℝ, 0 < x → schlafliI (v + (j : ℝ)) x = besselIFirst (v + (j : ℝ)) x := by
    induction j with
    | zero => simpa only [Nat.cast_zero, add_zero] using fun x hx => hBase hv hv' hx
    | succ j ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact schlafli_eq_bessel_raise_step hSchlafli (by positivity) ih
  simpa only [v, sub_add_cancel] using hAll n u hu

/-- The nonintegral positive orders suffice for the Schläfli identity under
the Lebesgue integral in Fourier inversion. -/
theorem ae_schlafli_eq_bessel_of_base
    (hSchlafli : ∀ {ν u : ℝ}, 0 < ν → 0 < u →
      HasDerivAt (schlafliI ν) (ν / u * schlafliI ν u + schlafliI (ν + 1) u) u)
    (hBase : ∀ {ν u : ℝ}, 0 < ν → ν < 1 → 0 < u → schlafliI ν u = besselIFirst ν u)
    {u : ℝ} (hu : 0 < u) :
    ∀ᵐ ν ∂(volume : Measure ℝ).restrict (Ioi (0 : ℝ)), schlafliI ν u = besselIFirst ν u := by
  have hNe : ∀ᵐ ν ∂(volume : Measure ℝ), ν ∉ range ((↑) : ℕ → ℝ) := by
    rw [ae_iff]
    rw [show {ν : ℝ | ¬ ν ∉ range ((↑) : ℕ → ℝ)} = range ((↑) : ℕ → ℝ) by ext; simp]
    exact (countable_range ((↑) : ℕ → ℝ)).measure_zero (volume : Measure ℝ)
  filter_upwards [ae_restrict_of_ae hNe, ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))]
    with ν hn (hν : 0 < ν)
  exact schlafli_eq_bessel_noninteger_of_base hSchlafli hBase hν hn hu

#print axioms ae_schlafli_eq_bessel_of_base

end BrownianWinding
