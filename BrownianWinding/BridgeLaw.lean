import BrownianWinding.BridgeEstimates
import BrownianWinding.BridgeAnalytic
import BrownianWinding.External.BridgeDensity
import BrownianWinding.External.YorBridgeLaw
import BrownianWinding.YorReduction

noncomputable section

open MeasureTheory Set

namespace BrownianWinding

/-- The atom at `k` of a normalized-duration bridge's chord-closed winding index. -/
def bridgeWindingMass (μ : Measure PlanarPath) (h : ℝ) (x z y : ℂ) (k : ℤ) : ℝ :=
  ((bridgeLaw μ h x z) {w | y ∉ pathTrace w ∧ chordClosedIndex w y = k}).toReal

/-- Proposition 2.1, the exact bridge winding law at all nonzero integer indices. -/
theorem bridgeWindingMass_eq_kernel {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x z y : ℂ} (hh : 0 < h) (hy : y ∉ segment ℝ x z)
    {k : ℤ} (hk : k ≠ 0) :
    bridgeWindingMass μ h x z y k =
      2 * Real.exp (-bridgeU h x z y * Real.cos (bridgePhi x z y)) *
      ∫ s in Ioi (0 : ℝ), Real.exp (-bridgeU h x z y * Real.cosh s) *
        windingKernel (2 * Real.pi * (k : ℝ) + bridgePhi x z y) s := by
  let φ := bridgePhi x z y
  let θ := 2 * Real.pi * (k : ℝ) + φ
  have hφ : -Real.pi < φ ∧ φ < Real.pi := bridgePhi_mem_Ioo hy
  have hθ : θ - Real.pi ≠ 0 ∧ θ + Real.pi ≠ 0 := by
    have hc : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hc with hkneg | hkpos
    · have hcR : (k : ℝ) ≤ -1 := by exact_mod_cast hkneg
      have hmul := mul_le_mul_of_nonneg_left hcR (by positivity : 0 ≤ 2 * Real.pi)
      have ht : θ < -Real.pi := by dsimp [θ]; linarith [hφ.2]
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    · have hcR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
      have hmul := mul_le_mul_of_nonneg_left hcR (by positivity : 0 ≤ 2 * Real.pi)
      have ht : Real.pi < θ := by dsimp [θ]; linarith [hφ.1]
      exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  change (bridgeLaw μ h x z).real {w | y ∉ pathTrace w ∧ chordClosedIndex w y = k} =
    2 * Real.exp (-bridgeU h x z y * Real.cos φ) *
      ∫ s in Ioi (0 : ℝ), Real.exp (-bridgeU h x z y * Real.cosh s) * windingKernel θ s
  rw [External.yorBridgeAtom hμ hh hy hk,
    yorPhi_sub_eq_two_kernel_integral (bridgeU_pos hh hy) hθ.1 hθ.2]
  ring

/-- Lemma 2.2, the refined and unshifted uniform expansions and both coefficient bounds. -/
theorem bridgeWindingMass_uniform_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure PlanarPath), IsPlanarWienerLaw μ →
      ∀ (h : ℝ) (x z y : ℂ) (k : ℤ), 0 < h → y ∉ segment ℝ x z → 2 ≤ k.natAbs →
      let p := bridgeWindingMass μ h x z y k
      let c := bridgeCoefficient h x z y
      let u := bridgeU h x z y
      let φ := bridgePhi x z y
      let a := (k : ℝ)
      |p - c / (a + φ / (2 * Real.pi)) ^ 2| ≤ C * c * (1 + (logPlus (1 / u)) ^ 2) / a ^ 4 ∧
      |p - c / a ^ 2| ≤ C * c / a ^ 2 * (1 / |a| + (1 + (logPlus (1 / u)) ^ 2) / a ^ 2) ∧
      p ≤ C * c / a ^ 2 ∧ c ≤ C * (1 + logPlus (1 / u)) := by
  obtain ⟨C, hC, hestimate⟩ := bridgeKernelMass_uniform_expansion
  refine ⟨C, hC, ?_⟩
  intro μ hμ h x z y k hh hy hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    norm_num at hk
  have hkR : (2 : ℝ) ≤ |(k : ℝ)| := by
    have hcast : (2 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hcast
  have hmass : bridgeWindingMass μ h x z y k =
      bridgeKernelMass (bridgeU h x z y) (bridgePhi x z y) (k : ℝ) :=
    bridgeWindingMass_eq_kernel hμ hh hy hk0
  simpa only [hmass, bridgeCoefficient] using
    hestimate (bridgeU h x z y) (bridgePhi x z y) (k : ℝ)
      (bridgeU_pos hh hy) (abs_bridgePhi_le_pi x z y) hkR

end BrownianWinding
