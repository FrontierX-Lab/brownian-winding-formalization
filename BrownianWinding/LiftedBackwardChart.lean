import BrownianWinding.BesselLaplaceTest
import BrownianWinding.LiftedChartLaplacian

namespace BrownianWinding

/-- The backward Fourier–Laplace test in the principal chart centered at `c`.
The phase accumulated before the current step is a separate constant factor. -/
noncomputable def liftedBackwardLaplaceChart (ξ rate T : ℝ) (c : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  angularChartPower (decide (ξ < 0)) c |ξ| z *
    (squaredBesselLaplaceTest (2 * (|ξ| + 1)) rate T s (Complex.normSq z) : ℂ)

/-- The normalized angular chart preserves the terminal Gaussian factor. -/
theorem liftedBackwardLaplaceChart_terminal (ξ rate T : ℝ) (c z : ℂ) :
    liftedBackwardLaplaceChart ξ rate T c T z =
      angularChartPower (decide (ξ < 0)) c |ξ| z *
        (Real.exp (-(rate * Complex.normSq z)) : ℂ) := by
  rw [liftedBackwardLaplaceChart, squaredBesselLaplaceTest_terminal]

/-- The time derivative and Cartesian Laplacian cancel in the backward heat equation.
The statement uses the actual normalized chart and allows either sign of the frequency. -/
theorem liftedBackwardLaplaceChart_heat {ξ rate T s : ℝ} {c z : ℂ}
    (hrate : 0 ≤ rate) (hs : s ≤ T) (hz : z / c ∈ Complex.slitPlane) :
    let U := liftedBackwardLaplaceChart ξ rate T c
    HasDerivAt (fun u => U u z) (-(cartesianLaplacian (U s) z / 2)) s := by
  let δ := 2 * (|ξ| + 1)
  let F := squaredBesselLaplaceTest δ rate T
  let k := rate / laplaceDenom rate T s
  let y := Complex.normSq z
  let P := angularChartPower (decide (ξ < 0)) c |ξ| z
  let d₀ := (δ * k - 2 * y * k ^ 2) * F s y
  let d₁ := -k * F s y
  let d₂ := k ^ 2 * F s y
  have hChart := angularChartCoordinate_ratio_mem_slitPlane (decide (ξ < 0)) hz
  have hScalar := squaredBesselLaplaceTest_derivatives (δ := δ) (y := y) hrate hs
  have hTime : HasDerivAt (fun t => F t y) d₀ s := hScalar.1
  have hSpace (u : ℝ) : HasDerivAt (F s) (-k * F s u) u :=
    (squaredBesselLaplaceTest_derivatives (δ := δ) (y := u) hrate hs).2.1
  have hSecond : HasDerivAt (fun u => -k * F s u) d₂ y := hScalar.2.2.1
  have hIdentity : d₀ + δ * d₁ + 2 * y * d₂ = 0 := hScalar.2.2.2
  have hLap :
      cartesianLaplacian (liftedBackwardLaplaceChart ξ rate T c s) z =
        P * ((4 * y * d₂ + 4 * (|ξ| + 1) * d₁ : ℝ) : ℂ) :=
    cartesianLaplacian_radial_angularChartPower |ξ| hChart hSpace hSecond
  have hTimeChart : HasDerivAt (fun t => liftedBackwardLaplaceChart ξ rate T c t z) (P * (d₀ : ℂ)) s :=
    hTime.ofReal_comp.const_mul P
  have hCancel :
      P * (d₀ : ℂ) + cartesianLaplacian (liftedBackwardLaplaceChart ξ rate T c s) z / 2 = 0 := by
    rw [hLap]
    calc
      _ = P * ((d₀ + δ * d₁ + 2 * y * d₂ : ℝ) : ℂ) := by
        dsimp only [δ]
        push_cast
        ring
      _ = 0 := by rw [hIdentity, Complex.ofReal_zero, mul_zero]
  change HasDerivAt (fun t => liftedBackwardLaplaceChart ξ rate T c t z)
    (-(cartesianLaplacian (liftedBackwardLaplaceChart ξ rate T c s) z / 2)) s
  rw [← add_eq_zero_iff_eq_neg.mp hCancel]
  exact hTimeChart

end BrownianWinding
