import BrownianWinding.LiftedBackwardChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.Compact

namespace BrownianWinding

open Filter Set
open scoped Topology ContDiff

/-- The angle-zero test, in coordinates (time, center, displacement).
Multiplying by the center radius power restores the original radial normalization. -/
noncomputable def centeredLiftedBackwardLaplaceChart (ξ rate T : ℝ) (v : ℝ × ℂ × ℂ) : ℂ :=
  ((‖v.2.1‖ ^ |ξ| : ℝ) : ℂ) * liftedBackwardLaplaceChart ξ rate T v.2.1 v.1 (v.2.1 + v.2.2)

/-- The centered chart has the squared-Bessel radial profile and the signed principal phase. -/
theorem centeredLiftedBackwardLaplaceChart_eq {ξ rate T : ℝ} {v : ℝ × ℂ × ℂ}
    (hv : ‖v.2.2‖ < ‖v.2.1‖) :
    centeredLiftedBackwardLaplaceChart ξ rate T v =
      ((‖v.2.1 + v.2.2‖ ^ |ξ| : ℝ) : ℂ) *
        Complex.exp (((ξ * Complex.arg ((v.2.1 + v.2.2) / v.2.1) : ℝ) : ℂ) * Complex.I) *
        (squaredBesselLaplaceTest (2 * (|ξ| + 1)) rate T v.1
          (Complex.normSq (v.2.1 + v.2.2)) : ℂ) := by
  let c := v.2.1
  let z := c + v.2.2
  have hC : 0 < ‖c‖ := (norm_nonneg v.2.2).trans_lt hv
  have hSlit : z / c ∈ Complex.slitPlane :=
    normalizedRatio_mem_slitPlane_of_norm_sub_lt (by simpa [c, z] using hv)
  have hRatio : 0 < ‖z / c‖ := norm_pos_iff.mpr (Complex.slitPlane_ne_zero hSlit)
  have hExp : Real.exp (|ξ| * Real.log ‖z / c‖) = ‖z / c‖ ^ |ξ| := by
    rw [Real.rpow_def_of_pos hRatio, mul_comm |ξ|]
  have hRadial : ‖c‖ ^ |ξ| * ‖z / c‖ ^ |ξ| = ‖z‖ ^ |ξ| := by
    rw [← Real.mul_rpow hC.le (norm_nonneg (z / c)), norm_div,
      mul_comm ‖c‖ (‖z‖ / ‖c‖), div_mul_cancel₀ _ hC.ne']
  change ((‖c‖ ^ |ξ| : ℝ) : ℂ) * liftedBackwardLaplaceChart ξ rate T c v.1 z = _
  rw [liftedBackwardLaplaceChart, angularChartPower_eq_signed_exp ξ hSlit, Complex.exp_add,
    ← Complex.ofReal_exp, hExp]
  simp only [← mul_assoc, ← Complex.ofReal_mul, hRadial, c, z]

private theorem contDiffAt_angularChartPower_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ∞ω} {p : E} {c z : E → ℂ} (conjugated : Bool) (a : ℝ)
    (hc : ContDiffAt ℝ n c p) (hz : ContDiffAt ℝ n z p)
    (hp : z p / c p ∈ Complex.slitPlane) :
    ContDiffAt ℝ n (fun u => angularChartPower conjugated (c u) a (z u)) p := by
  let A := angularChartCoordinate conjugated
  let Q (u : E) := A (z u) / A (c u)
  have hSlit : Q p ∈ Complex.slitPlane := angularChartCoordinate_ratio_mem_slitPlane conjugated hp
  have hC₀ : A (c p) ≠ 0 := fun h => Complex.slitPlane_ne_zero hSlit (by simp [Q, h])
  have hn : ContDiffAt ℝ n (fun u => A (z u)) p := A.contDiff.contDiffAt.comp p hz
  have hd : ContDiffAt ℝ n (fun u => A (c u)) p := A.contDiff.contDiffAt.comp p hc
  have hInv : ContDiffAt ℝ n (fun u => (A (c u))⁻¹) p :=
    (contDiffAt_inv ℝ hC₀).comp p hd
  have hQ : ContDiffAt ℝ n Q p := by
    simpa only [Q, div_eq_mul_inv] using hn.mul hInv
  have hLog : ContDiffAt ℝ n (fun u => Complex.log (Q u)) p :=
    ((Complex.contDiffAt_log hSlit).restrict_scalars ℝ).comp p hQ
  have hA : ContDiffAt ℝ n (fun _ : E => (a : ℂ)) p := contDiffAt_const
  apply (hLog.mul hA).cexp.congr_of_eventuallyEq
  have hEventually : ∀ᶠ u in 𝓝 p, Q u ∈ Complex.slitPlane :=
    hQ.continuousAt (Complex.isOpen_slitPlane.mem_nhds hSlit)
  filter_upwards [hEventually] with u hu
  exact Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hu) _

/-- Joint smoothness of the centered test on the principal chart. -/
theorem contDiffAt_centeredLiftedBackwardLaplaceChart {ξ rate T : ℝ} {n : ℕ∞ω} {p : ℝ × ℂ × ℂ}
    (hDenom : 0 < laplaceDenom rate T p.1) (hp : ‖p.2.2‖ < ‖p.2.1‖) :
    ContDiffAt ℝ n (centeredLiftedBackwardLaplaceChart ξ rate T) p := by
  let center (u : ℝ × ℂ × ℂ) := u.2.1
  let endpoint (u : ℝ × ℂ × ℂ) := u.2.1 + u.2.2
  have hTime : ContDiffAt ℝ n (Prod.fst : ℝ × ℂ × ℂ → ℝ) p := contDiffAt_fst
  have hc : ContDiffAt ℝ n center p := contDiffAt_fst.comp p contDiffAt_snd
  have hd : ContDiffAt ℝ n (fun u : ℝ × ℂ × ℂ => u.2.2) p :=
    contDiffAt_snd.comp p contDiffAt_snd
  have hz : ContDiffAt ℝ n endpoint p := hc.add hd
  have hC : 0 < ‖center p‖ := (norm_nonneg p.2.2).trans_lt hp
  have hC₀ : center p ≠ 0 := norm_pos_iff.mp hC
  have hRadius : ContDiffAt ℝ n (fun u => ‖center u‖ ^ |ξ|) p :=
    ((contDiffAt_norm ℝ hC₀).comp p hc).rpow_const_of_ne hC.ne'
  have hSlit : endpoint p / center p ∈ Complex.slitPlane :=
    normalizedRatio_mem_slitPlane_of_norm_sub_lt (by simpa [endpoint, center] using hp)
  have hAngular := contDiffAt_angularChartPower_comp (decide (ξ < 0)) |ξ| hc hz hSlit
  have hD : ContDiffAt ℝ n (fun u : ℝ × ℂ × ℂ => laplaceDenom rate T u.1) p := by
    unfold laplaceDenom
    exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub hTime))
  have hZ : ContDiffAt ℝ n (fun u => Complex.normSq (endpoint u)) p := by
    simpa only [Complex.normSq_eq_norm_sq, Function.comp_def] using
      (contDiff_norm_sq ℝ).contDiffAt.comp p hz
  have hRadial :
      ContDiffAt ℝ n (fun u : ℝ × ℂ × ℂ =>
        squaredBesselLaplaceTest (2 * (|ξ| + 1)) rate T u.1 (Complex.normSq (endpoint u))) p := by
    unfold squaredBesselLaplaceTest
    exact ((contDiffAt_const.mul (hD.log hDenom.ne')).sub
      ((contDiffAt_const.mul hZ).div hD hDenom.ne')).exp
  have hEq : centeredLiftedBackwardLaplaceChart ξ rate T = fun u : ℝ × ℂ × ℂ =>
      (‖center u‖ ^ |ξ| : ℝ) •
        ((squaredBesselLaplaceTest (2 * (|ξ| + 1)) rate T u.1 (Complex.normSq (endpoint u))) •
          angularChartPower (decide (ξ < 0)) (center u) |ξ| (endpoint u)) := by
    funext u
    simp only [centeredLiftedBackwardLaplaceChart, liftedBackwardLaplaceChart, center, endpoint,
      Complex.real_smul]
    ring
  rw [hEq]
  exact hRadius.smul (hRadial.smul hAngular)

/-- The denominator and normalized-displacement conditions define an open set. -/
theorem isOpen_centeredLiftedBackwardLaplaceChart (rate T : ℝ) :
    IsOpen {p : ℝ × ℂ × ℂ | 0 < laplaceDenom rate T p.1 ∧ ‖p.2.2‖ < ‖p.2.1‖} := by
  have hD : Continuous (fun p : ℝ × ℂ × ℂ => laplaceDenom rate T p.1) := by
    unfold laplaceDenom
    fun_prop
  exact (isOpen_lt continuous_const hD).inter
    (isOpen_lt (continuous_snd.snd.norm) (continuous_snd.fst.norm))

/-- All derivatives needed for the finite-step Taylor estimate are continuous
on the open domain of normalized displacements. -/
theorem contDiffOn_centeredLiftedBackwardLaplaceChart (ξ rate T : ℝ) (n : ℕ∞ω) :
    ContDiffOn ℝ n (centeredLiftedBackwardLaplaceChart ξ rate T)
      {p : ℝ × ℂ × ℂ | 0 < laplaceDenom rate T p.1 ∧ ‖p.2.2‖ < ‖p.2.1‖} :=
  fun _ hp => (contDiffAt_centeredLiftedBackwardLaplaceChart hp.1 hp.2).contDiffWithinAt

/-- On the time interval and each positive compact center annulus, all
displacements at most half the center radius have uniformly bounded derivatives. -/
theorem exists_centeredLiftedBackwardLaplaceChart_derivative_bound (ξ : ℝ)
    {rate T ε R : ℝ} (hrate : 0 ≤ rate) (hε : 0 < ε) (j : ℕ) :
    ∃ M ≥ 0, ∀ t ∈ Icc (0 : ℝ) T, ∀ (c d : ℂ), ε ≤ ‖c‖ → ‖c‖ ≤ R → ‖d‖ ≤ ‖c‖ / 2 →
      ‖iteratedFDeriv ℝ j (centeredLiftedBackwardLaplaceChart ξ rate T) (t, c, d)‖ ≤ M := by
  let K : Set (ℝ × ℂ × ℂ) :=
    {p | p.1 ∈ Icc 0 T ∧ ε ≤ ‖p.2.1‖ ∧ ‖p.2.1‖ ≤ R ∧ ‖p.2.2‖ ≤ ‖p.2.1‖ / 2}
  have hCenter : Continuous (fun p : ℝ × ℂ × ℂ => ‖p.2.1‖) := continuous_snd.fst.norm
  have hDisplacement : Continuous (fun p : ℝ × ℂ × ℂ => ‖p.2.2‖) := continuous_snd.snd.norm
  have hClosed : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const hCenter).inter
        ((isClosed_le hCenter continuous_const).inter
          (isClosed_le hDisplacement (hCenter.div_const 2))))
  have hK : IsCompact K := by
    have hTime : IsCompact (Icc (0 : ℝ) T) := isCompact_Icc
    refine (hTime.prod ((isCompact_closedBall (0 : ℂ) R).prod
      (isCompact_closedBall (0 : ℂ) (R / 2)))).of_isClosed_subset hClosed ?_
    intro p hp
    have hD : ‖p.2.2‖ ≤ R / 2 :=
      hp.2.2.2.trans (div_le_div_of_nonneg_right hp.2.2.1 (by norm_num))
    exact ⟨hp.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2.2.1,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using hD⟩
  let G (p : ℝ × ℂ × ℂ) := ‖iteratedFDeriv ℝ j (centeredLiftedBackwardLaplaceChart ξ rate T) p‖
  have hG : ContinuousOn G K := by
    intro p hp
    have hDenom : 0 < laplaceDenom rate T p.1 := by
      have hNonneg := mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hrate)
        (sub_nonneg.mpr hp.1.2)
      unfold laplaceDenom
      linarith
    have hChart : ‖p.2.2‖ < ‖p.2.1‖ := hp.2.2.2.trans_lt (half_lt_self (hε.trans_le hp.2.1))
    have hSmooth : ContDiffAt ℝ (j : ℕ∞ω) (centeredLiftedBackwardLaplaceChart ξ rate T) p :=
      contDiffAt_centeredLiftedBackwardLaplaceChart hDenom hChart
    exact (hSmooth.continuousAt_iteratedFDeriv (k := j) le_rfl).norm.continuousWithinAt
  obtain ⟨M, hM⟩ := hK.bddAbove_image hG
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro t ht c d hc hcR hd
  have hp : (t, c, d) ∈ K := ⟨ht, hc, hcR, hd⟩
  exact (hM (mem_image_of_mem G hp)).trans (le_max_left _ _)

private theorem cartesianLaplacian_const_mul_translate (f : ℂ → ℂ) (a c d : ℂ) :
    cartesianLaplacian (fun w => a * f (c + w)) d = a * cartesianLaplacian f (c + d) := by
  have hShift (v : ℂ) (t : ℝ) : c + complexLine d v t = complexLine (c + d) v t := by
    simp only [complexLine, add_assoc]
  simp only [cartesianLaplacian, hShift, deriv_const_mul_field', mul_add]

/-- The backward heat equation in the displacement coordinate, with the
center and accumulated phase held fixed for a single step. -/
theorem centeredLiftedBackwardLaplaceChart_heat {ξ rate T s : ℝ} {c d : ℂ}
    (hrate : 0 ≤ rate) (hs : s ≤ T) (hd : ‖d‖ < ‖c‖) :
    HasDerivAt (fun t => centeredLiftedBackwardLaplaceChart ξ rate T (t, c, d))
      (-(cartesianLaplacian (fun e => centeredLiftedBackwardLaplaceChart ξ rate T (s, c, e)) d / 2)) s := by
  have hSlit : (c + d) / c ∈ Complex.slitPlane :=
    normalizedRatio_mem_slitPlane_of_norm_sub_lt (by simpa using hd)
  let a : ℂ := (‖c‖ ^ |ξ| : ℝ)
  let F := liftedBackwardLaplaceChart ξ rate T c
  have h := (liftedBackwardLaplaceChart_heat (ξ := ξ) hrate hs hSlit).const_mul a
  change HasDerivAt (fun t => a * F t (c + d))
    (-(cartesianLaplacian (fun e => a * F s (c + e)) d / 2)) s
  rw [cartesianLaplacian_const_mul_translate]
  convert h using 1 <;> rw [mul_neg, mul_div_assoc]

end BrownianWinding
