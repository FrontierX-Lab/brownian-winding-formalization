import BrownianWinding.LiftedDensityFromGrid
import BrownianWinding.YorAtomPointwise
import BrownianWinding.YorExteriorBesselTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

private theorem sq_norm_sub_eq_bridge_radii {x z y : ℂ} (hxy : x ≠ y) :
    ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 + ‖z - y‖ ^ 2 -
      2 * (‖x - y‖ * ‖z - y‖) * Real.cos (bridgePhi x z y) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hcos := Complex.norm_mul_cos_arg ((z - y) / (x - y))
  rw [norm_div] at hcos
  have hCosRadius : ‖z - y‖ * Real.cos (bridgePhi x z y) =
      ‖x - y‖ * (((z - y) / (x - y)).re) := by
    dsimp [bridgePhi]
    calc
      _ = ‖x - y‖ * ((‖z - y‖ / ‖x - y‖) * Real.cos (((z - y) / (x - y)).arg)) := by
        field_simp [hr.ne']
      _ = _ := by rw [hcos]
  have hScalarProduct : ‖x - y‖ * ‖z - y‖ * Real.cos (bridgePhi x z y) =
      (z - y).re * (x - y).re + (z - y).im * (x - y).im := by
    rw [mul_assoc, hCosRadius, ← mul_assoc, ← pow_two, Complex.div_re, Complex.normSq_eq_norm_sq]
    field_simp [hr.ne']
  rw [mul_assoc, hScalarProduct]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Dividing the lifted polar area density by the planar heat kernel cancels
the radial term and leaves twice the exterior cosine integral. -/
theorem liftedEndpointDensity_div_heatKernel {h : ℝ} {x z y : ℂ}
    (hh : 0 < h) (hxy : x ≠ y) (θ : ℝ) :
    liftedEndpointDensity h ‖x - y‖ ‖z - y‖ θ / heatKernel h x z =
      2 * Real.exp (-bridgeU h x z y * Real.cos (bridgePhi x z y)) *
        (∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * besselIFirst ν (bridgeU h x z y)) := by
  let E := -‖x - z‖ ^ 2 / (2 * h)
  let A := -bridgeU h x z y * Real.cos (bridgePhi x z y)
  let J := ∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * besselIFirst ν (bridgeU h x z y)
  have hE : -(‖x - y‖ ^ 2 + ‖z - y‖ ^ 2) / (2 * h) = A + E := by
    dsimp [E, A, bridgeU]
    rw [sq_norm_sub_eq_bridge_radii (z := z) hxy]
    field_simp [hh.ne'] <;> ring
  change Real.exp (-(‖x - y‖ ^ 2 + ‖z - y‖ ^ 2) / (2 * h)) / (Real.pi * h) * J /
    ((2 * Real.pi * h)⁻¹ * Real.exp E) = 2 * Real.exp A * J
  rw [hE, Real.exp_add]
  field_simp [Real.pi_ne_zero, hh.ne', (Real.exp_pos E).ne'] <;> ring

theorem yorBridgeAtom_from_exactDensity_and_exteriorTransform {μ : Measure PlanarPath}
    (hμ : IsPlanarWienerLaw μ) {h : ℝ} {x z y : ℂ} (hh : 0 < h)
    (hy : y ∉ segment ℝ x z) {k : ℤ} (hk : k ≠ 0)
    (hDensity : (Measure.map (terminalLiftObservable h x y) μ =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p =>
        if 0 < p.1 then ENNReal.ofReal (p.1 * liftedEndpointDensity h ‖x - y‖ p.1 p.2) else 0)) ∧
      (∀ r : ℝ, 0 < r → ∀ θ : ℝ, 0 ≤ liftedEndpointDensity h ‖x - y‖ r θ))
    (hExterior : ∀ u θ : ℝ, 0 < u → Real.pi < |θ| →
      (∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * besselIFirst ν u) =
        (1 / 2 : ℝ) * (External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi))) :
    let u := bridgeU h x z y
    let φ := bridgePhi x z y
    let θ := 2 * Real.pi * (k : ℝ) + φ
    (bridgeLaw μ h x z).real {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k} =
      Real.exp (-u * Real.cos φ) *
        (External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi)) := by
  have hxy : x ≠ y := fun he => hy (by rw [← he]; exact left_mem_segment ℝ x z)
  apply yorBridgeAtom_of_lifted_and_analytic hμ hh hy hk hDensity.1
  filter_upwards [ae_restrict_mem (isOpen_offTerminalChord x y).measurableSet] with q hq
  let u := bridgeU h x q y
  let φ := bridgePhi x q y
  let θ := 2 * Real.pi * (k : ℝ) + φ
  let d := liftedEndpointDensity h ‖x - y‖ ‖q - y‖ θ
  let a := External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi)
  have hu : 0 < u := bridgeU_pos hh hq
  have hθ : Real.pi < |θ| := pi_lt_abs_noncentral_angle hq hk
  have hRatio : d / heatKernel h x q = Real.exp (-u * Real.cos φ) * a := by
    dsimp only [d, a]
    rw [liftedEndpointDensity_div_heatKernel hh hxy θ]
    change 2 * Real.exp (-u * Real.cos φ) *
      (∫ ν in Ioi (0 : ℝ), Real.cos (ν * θ) * besselIFirst ν u) = _
    rw [hExterior u θ hu hθ]
    ring
  have hqy : q ≠ y := fun he => hq (by rw [← he]; exact right_mem_segment ℝ x q)
  have hr : 0 < ‖q - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hqy)
  have hNonneg : 0 ≤ d := hDensity.2 _ hr θ
  change max d 0 / heatKernel h x q = Real.exp (-u * Real.cos φ) * a
  rw [max_eq_left hNonneg, hRatio]

/-- Once the scalar Schläfli representation is available, the exact
nonzero bridge atom follows from the lifted density and endpoint continuity. -/
theorem yorBridgeAtom_from_grid_of_schlafli {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x z y : ℂ} (hh : 0 < h) (hy : y ∉ segment ℝ x z) {k : ℤ} (hk : k ≠ 0)
    (hSchlafli : ∀ u : ℝ, 0 < u → ∀ᵐ ν : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      besselIFirst ν u = (1 / Real.pi) *
        (∫ t in Icc (0 : ℝ) Real.pi, Real.exp (u * Real.cos t) * Real.cos (ν * t)) -
        (Real.sin (Real.pi * ν) / Real.pi) *
        (∫ t in Ioi (0 : ℝ), Real.exp (-u * Real.cosh t - ν * t))) :
    let u := bridgeU h x z y
    let φ := bridgePhi x z y
    let θ := 2 * Real.pi * (k : ℝ) + φ
    (bridgeLaw μ h x z).real {v | y ∉ pathTrace v ∧ chordClosedIndex v y = k} =
      Real.exp (-u * Real.cos φ) *
        (External.yorPhi u (θ - Real.pi) - External.yorPhi u (θ + Real.pi)) := by
  have hxy : x ≠ y := fun he => hy (by rw [← he]; exact left_mem_segment ℝ x z)
  apply yorBridgeAtom_from_exactDensity_and_exteriorTransform hμ hh hy hk
  · refine ⟨liftedEndpointLaw_eq_density_from_grid hμ hh hxy, ?_⟩
    intro r hr θ
    exact nonneg_of_mul_nonneg_right
      (liftedEndpointDensity_weight_nonnegative_of_wiener hμ hh hxy hr θ) hr
  · intro u θ hu hθ
    exact integral_besselIFirst_cos_eq_yorPhi_difference hu hθ (hSchlafli u hu)

end BrownianWinding
