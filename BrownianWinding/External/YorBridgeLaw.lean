import BrownianWinding.G2.SchlafliFirstKind
import BrownianWinding.YorBridgeFromGrid
import BrownianWinding.G2.YorKernel
import BrownianWinding.BridgeKernel
import BrownianWinding.Paths

namespace BrownianWinding.External

open MeasureTheory Set

/-- Noncentral angle atoms in the arbitrary-endpoint complex Brownian bridge.
Yor (1980), Theorem (6.2), equations (5.3) and (6.4), pp. 84, 89–90.
DOI 10.1007/BF00531612. The observation point is translated to zero,
and θ is the lifted increment at the indicated nonzero winding atom. -/
theorem yorBridgeAtom {μ : Measure PlanarPath} (hμ : IsPlanarWienerLaw μ)
    {h : ℝ} {x z y : ℂ} (hh : 0 < h) (hy : y ∉ segment ℝ x z)
    {k : ℤ} (hk : k ≠ 0) :
    let u := bridgeU h x z y
    let φ := bridgePhi x z y
    let θ := 2 * Real.pi * (k : ℝ) + φ
    (bridgeLaw μ h x z).real {w | y ∉ pathTrace w ∧ chordClosedIndex w y = k} =
      Real.exp (-u * Real.cos φ) * (yorPhi u (θ - Real.pi) - yorPhi u (θ + Real.pi)) := by
  exact BrownianWinding.yorBridgeAtom_from_grid_of_schlafli hμ hh hy hk
    (fun _ hu => BrownianWinding.ae_besselIFirst_eq_schlafli_abelform hu)

end BrownianWinding.External
