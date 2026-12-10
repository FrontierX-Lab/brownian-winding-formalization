import BrownianWinding.G2.BesselKernel
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory Set

namespace BrownianWinding

open Filter Set
open scoped Topology

theorem gamma_ge_factorial_mul {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n.factorial : ℝ) * Real.Gamma (δ + 1) ≤ Real.Gamma ((n : ℝ) + δ + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : 0 < (n : ℝ) + δ + 1 := by positivity
    have h₂ : (n : ℝ) + 1 ≤ (n : ℝ) + δ + 1 := by linarith
    push_cast
    rw [show (n : ℝ) + 1 + δ + 1 = ((n : ℝ) + δ + 1) + 1 by ring, Real.Gamma_add_one h₁.ne']
    change ((n + 1).factorial : ℝ) * Real.Gamma (δ + 1) ≤ _
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_assoc]
    calc
      _ ≤ ((n : ℝ) + 1) * Real.Gamma ((n : ℝ) + δ + 1) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (Real.Gamma_pos_of_pos h₁).le

private theorem besselTerm_nonneg {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 ≤ u) (j : ℕ) :
    0 ≤ (u / 2) ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)) := by
  have hGamma := Real.Gamma_pos_of_pos (show 0 < (j : ℝ) + ν + 1 by positivity)
  positivity

private theorem besselTerm_le_expTerm {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) (j : ℕ) :
    (u / 2) ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1)) ≤
      ((u / 2) ^ ν / Real.Gamma (ν + 1)) * (((u / 2) ^ 2) ^ j / (j.factorial : ℝ)) := by
  let x := u / 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hGamma := Real.Gamma_pos_of_pos (show 0 < ν + 1 by positivity)
  have hFact : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hGammaLe : Real.Gamma (ν + 1) ≤ Real.Gamma ((j : ℝ) + ν + 1) := by
    refine (le_mul_of_one_le_left hGamma.le ?_).trans (gamma_ge_factorial_mul hν j)
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
  change x ^ (2 * (j : ℝ) + ν) / _ ≤ _
  calc
    _ ≤ x ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Real.Gamma (ν + 1)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_left hGammaLe hFact.le)
    _ = _ := by
      rw [Real.rpow_add hx, show (2 : ℝ) * (j : ℝ) = ((2 * j : ℕ) : ℝ) by norm_cast,
        Real.rpow_natCast, pow_mul]
      ring

/-- The positive series defining (I_ν(u)) converges for its required
domain of nonnegative order and positive argument. -/
theorem summable_besselIFirst_terms {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    Summable (fun j : ℕ => (u / 2) ^ (2 * (j : ℝ) + ν) /
      ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + ν + 1))) :=
  Summable.of_nonneg_of_le (besselTerm_nonneg hν hu.le) (besselTerm_le_expTerm hν hu)
    ((Real.summable_pow_div_factorial ((u / 2) ^ 2)).mul_left _)

theorem besselIFirst_nonnegative {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    0 ≤ besselIFirst ν u := tsum_nonneg (besselTerm_nonneg hν hu)

/-- An order-uniform upper bound that retains the Gamma factor needed for
convergence of the angular Fourier transform. -/
theorem besselIFirst_le_exp_div_gamma {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    besselIFirst ν u ≤ ((u / 2) ^ ν / Real.Gamma (ν + 1)) * Real.exp ((u / 2) ^ 2) := by
  let x := u / 2
  let A := x ^ ν / Real.Gamma (ν + 1)
  have hs := Real.summable_pow_div_factorial (x ^ 2)
  unfold besselIFirst
  calc
    _ ≤ ∑' j : ℕ, A * ((x ^ 2) ^ j / (j.factorial : ℝ)) :=
      (summable_besselIFirst_terms hν hu).tsum_le_tsum (besselTerm_le_expTerm hν hu) (hs.mul_left _)
    _ = A * Real.exp (x ^ 2) := by rw [hs.tsum_mul_left A, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- A single summable sequence bounds the Bessel function on unit orders
and bounded positive arguments. -/
theorem besselIFirst_unit_order_majorant {M : ℝ} (hM : 0 < M) :
    ∃ C > 0, ∀ (j : ℕ) (ν u : ℝ), (j : ℝ) ≤ ν → ν ≤ (j : ℝ) + 1 → 0 < u → u ≤ M →
      besselIFirst ν u ≤ C * (max 1 (M / 2)) ^ (j + 1) / (j.factorial : ℝ) := by
  have hΓ : ContinuousOn Real.Gamma (Icc 1 2) := by
    intro t ht
    have ht' : 0 < t := zero_lt_one.trans_le ht.1
    exact (Real.differentiableAt_Gamma (fun m h => not_lt_of_ge (by linarith [Nat.cast_nonneg (α := ℝ) m]) ht')).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hzMin⟩ := isCompact_Icc.exists_isMinOn (f := Real.Gamma) ⟨1,by norm_num⟩ hΓ
  let c := Real.Gamma z
  have hc : 0 < c := Real.Gamma_pos_of_pos (zero_lt_one.trans_le hz.1)
  let C := Real.exp ((M / 2) ^ 2) / c
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro j ν u hν₁ hν₂ hu huM
  let A := max 1 (M / 2)
  have hA : 1 ≤ A := le_max_left _ _
  let δ := ν - (j : ℝ)
  have hδ0 : 0 ≤ δ := sub_nonneg.mpr hν₁
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hν : 0 ≤ ν := (Nat.cast_nonneg _).trans hν₁
  have hΓlower : c * (j.factorial : ℝ) ≤ Real.Gamma (ν + 1) := by
    have hΓδ : c ≤ Real.Gamma (δ + 1) := hzMin ⟨by linarith, by linarith⟩
    have hEq : (j : ℝ) + δ + 1 = ν + 1 := by dsimp [δ]; ring
    have hGen := gamma_ge_factorial_mul hδ0 j
    rw [hEq] at hGen
    exact (mul_le_mul_of_nonneg_right hΓδ (by positivity)).trans (by simpa only [mul_comm] using hGen)
  have hFactorial : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hOrder : (u / 2) ^ ν ≤ A ^ (j + 1) := by
    calc
      _ ≤ A ^ ν := Real.rpow_le_rpow (by positivity) ((div_le_div_of_nonneg_right huM (by norm_num)).trans (le_max_right _ _)) hν
      _ ≤ A ^ ((j : ℝ) + 1) := Real.rpow_le_rpow_of_exponent_le hA hν₂
      _ = _ := by exact_mod_cast Real.rpow_natCast A (j + 1)
  have hx : Real.exp ((u / 2) ^ 2) ≤ Real.exp ((M / 2) ^ 2) := by gcongr
  calc
    _ ≤ (u / 2) ^ ν / Real.Gamma (ν + 1) * Real.exp ((u / 2) ^ 2) := besselIFirst_le_exp_div_gamma hν hu
    _ ≤ (A ^ (j + 1) / (c * (j.factorial : ℝ))) * Real.exp ((M / 2) ^ 2) := by
      refine mul_le_mul ?_ hx (Real.exp_pos _).le (by positivity)
      exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hΓlower).trans
        (div_le_div_of_nonneg_right hOrder (by positivity))
    _ = _ := by dsimp [C, A]; ring

end BrownianWinding

namespace BrownianWinding

def laplaceDenom (rate T s : ℝ) : ℝ := 1 + 2 * rate * (T - s)

/-- A bounded backward test that produces the Laplace transform of the
squared radial diffusion with dimension `δ`. -/
noncomputable def squaredBesselLaplaceTest (δ rate T s y : ℝ) : ℝ :=
  let A := laplaceDenom rate T s
  Real.exp (-(δ / 2) * Real.log A - rate * y / A)

/-- The terminal condition is the ordinary Laplace test. -/
theorem squaredBesselLaplaceTest_terminal (δ rate T y : ℝ) :
    squaredBesselLaplaceTest δ rate T T y = Real.exp (-(rate * y)) := by
  simp [squaredBesselLaplaceTest, laplaceDenom]

/-- Nonnegative dimension, scale and radius keep the backward test in `[0,1]`. -/
theorem squaredBesselLaplaceTest_bounds {δ rate T s y : ℝ}
    (hδ : 0 ≤ δ) (hrate : 0 ≤ rate) (hs : s ≤ T) (hy : 0 ≤ y) :
    0 < squaredBesselLaplaceTest δ rate T s y ∧ squaredBesselLaplaceTest δ rate T s y ≤ 1 := by
  have hA : 1 ≤ laplaceDenom rate T s := by
    unfold laplaceDenom
    have hp : 0 ≤ 2 * rate * (T - s) := by positivity
    linarith
  have hA0 : 0 < laplaceDenom rate T s := zero_lt_one.trans_le hA
  unfold squaredBesselLaplaceTest
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have hlog := Real.log_nonneg hA
  have hFirst : -(δ / 2) * Real.log (laplaceDenom rate T s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog
  have hSecond : 0 ≤ rate * y / laplaceDenom rate T s := div_nonneg (mul_nonneg hrate hy) hA0.le
  linarith only [hFirst, hSecond]

private theorem hasDerivAt_laplaceDenom (rate T s : ℝ) :
    HasDerivAt (laplaceDenom rate T) (-2 * rate) s := by
  change HasDerivAt (fun u : ℝ => 1 + 2 * rate * (T - u)) (-2 * rate) s
  have h := (((hasDerivAt_id s).const_sub T).const_mul (2 * rate)).const_add (1 : ℝ)
  have hd : 2 * rate * (-1) = -2 * rate := by ring
  simpa only [laplaceDenom, id_eq, hd] using h

/-- The explicit backward Laplace test solves the squared Bessel Kolmogorov
equation. All derivatives needed in the localized Itô formula are recorded. -/
theorem squaredBesselLaplaceTest_derivatives {δ rate T s y : ℝ}
    (hrate : 0 ≤ rate) (hs : s ≤ T) :
    let A := laplaceDenom rate T s
    let F := squaredBesselLaplaceTest δ rate T
    let c := rate / A
    HasDerivAt (fun t => F t y) ((δ * c - 2 * y * c ^ 2) * F s y) s ∧
      HasDerivAt (F s) (-c * F s y) y ∧
      HasDerivAt (fun q => -c * F s q) (c ^ 2 * F s y) y ∧
      (δ * c - 2 * y * c ^ 2) * F s y + δ * (-c * F s y) + 2 * y * (c ^ 2 * F s y) = 0 := by
  let A := laplaceDenom rate T s
  let F := squaredBesselLaplaceTest δ rate T
  let c := rate / A
  have hA : 0 < A := by
    have hp : 0 ≤ 2 * rate * (T - s) := by positivity
    dsimp [A, laplaceDenom]
    linarith
  have hg := hasDerivAt_laplaceDenom rate T s
  have ht : HasDerivAt (fun t => F t y) ((δ * c - 2 * y * c ^ 2) * F s y) s := by
    have hLog := (hg.log hA.ne').const_mul (-(δ / 2))
    have hInv := (hasDerivAt_const s (rate * y)).div hg hA.ne'
    have hExp := (hLog.sub hInv).exp
    have hExp' : HasDerivAt (fun t => F t y)
        (F s y * (-(δ / 2) * (-2 * rate / A) -
          (0 * A - rate * y * (-2 * rate)) / A ^ 2)) s := by
      simpa only [F, A, squaredBesselLaplaceTest, Pi.sub_apply, Pi.div_apply] using hExp
    convert hExp' using 1
    · dsimp only [c]
      field_simp [hA.ne']
      ring
  have hy : HasDerivAt (F s) (-c * F s y) y := by
    have hLinear := ((hasDerivAt_id y).const_mul rate).div_const A
    have hExp := ((hasDerivAt_const y (-(δ / 2) * Real.log A)).sub hLinear).exp
    have hExp' : HasDerivAt (F s) (F s y * (0 - rate * 1 / A)) y := by
      change HasDerivAt (fun q : ℝ => Real.exp (-(δ / 2) * Real.log A - rate * q / A))
        (Real.exp (-(δ / 2) * Real.log A - rate * y / A) * (0 - rate * 1 / A)) y
      simpa only [Pi.sub_apply, id_eq] using hExp
    convert hExp' using 1
    dsimp only [c]
    ring
  have hyy : HasDerivAt (fun q => -c * F s q) (c ^ 2 * F s y) y := by
    convert hy.const_mul (-c) using 1
    ring
  exact ⟨ht, hy, hyy, by ring⟩

end BrownianWinding

namespace BrownianWinding

open MeasureTheory Set

/-- Laplace transform of the positive Bessel series after squaring the radius. -/
theorem integral_bessel_laplace_series {α a b : ℝ} (hα : 0 ≤ α) (ha : 0 < a) (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), ∑' j : ℕ, a ^ j /
      ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + α + 1)) *
      (u ^ ((j : ℝ) + α) * Real.exp (-(b * u)))) =
        (1 / b) ^ (α + 1) * Real.exp (a / b) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let c (j : ℕ) := a ^ j / ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + α + 1))
  let F (j : ℕ) (u : ℝ) := c j * (u ^ ((j : ℝ) + α) * Real.exp (-(b * u)))
  let G (j : ℕ) := (1 / b) ^ (α + 1) * ((a / b) ^ j / (j.factorial : ℝ))
  have hCoeff (j : ℕ) : 0 < c j := by
    dsimp [c]
    exact div_pos (pow_pos ha _) (mul_pos (by exact_mod_cast Nat.factorial_pos j)
      (Real.Gamma_pos_of_pos (by positivity)))
  have hTerm (j : ℕ) : (∫ u, F j u ∂μ) = G j := by
    let v := (j : ℝ) + α + 1
    have hv : 0 < v := by dsimp [v]; positivity
    have hΓ : Real.Gamma v ≠ 0 := (Real.Gamma_pos_of_pos hv).ne'
    have hFact : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    change (∫ u in Ioi (0 : ℝ), c j * (u ^ ((j : ℝ) + α) * Real.exp (-(b * u)))) = G j
    rw [integral_const_mul, show (j : ℝ) + α = v - 1 by dsimp [v]; ring,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hv hb]
    have hSplit : (1 / b) ^ v = (1 / b) ^ (α + 1) * (1 / b) ^ j := by
      rw [show v = (α + 1) + (j : ℝ) by dsimp [v]; ring,
        Real.rpow_add (by positivity : 0 < 1 / b), Real.rpow_natCast]
    change (a ^ j / ((j.factorial : ℝ) * Real.Gamma v)) * ((1 / b) ^ v * Real.Gamma v) = G j
    rw [hSplit]
    unfold G
    rw [div_pow]
    field_simp [hΓ, hFact, pow_ne_zero j hb.ne'] <;> rw [one_pow, ← mul_pow]
    congr 1
    field_simp [hb.ne']
  have hInt (j : ℕ) : Integrable (F j) μ := by
    apply Integrable.of_integral_ne_zero
    rw [hTerm j]
    dsimp [G]
    positivity
  have hNonneg (j : ℕ) : ∀ᵐ u ∂μ, 0 ≤ F j u := by
    apply (ae_restrict_iff' measurableSet_Ioi).2
    exact ae_of_all _ (fun u hu =>
      mul_nonneg (hCoeff j).le (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le))
  have hNorm (j : ℕ) : (∫ u, ‖F j u‖ ∂μ) = G j := by
    refine (integral_congr_ae ?_).trans (hTerm j)
    filter_upwards [hNonneg j] with u hu
    exact Real.norm_of_nonneg hu
  have hSum : Summable G := (Real.summable_pow_div_factorial (a / b)).mul_left _
  have hAbs : Summable (fun j : ℕ => ∫ u, ‖F j u‖ ∂μ) := by
    simpa only [hNorm] using hSum
  change (∫ u, ∑' j : ℕ, F j u ∂μ) = _
  rw [← integral_tsum_of_summable_integral_norm hInt hAbs]
  simp only [hTerm, G, (Real.summable_pow_div_factorial (a / b)).tsum_mul_left,
    Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

end BrownianWinding

namespace BrownianWinding

/-- The normalizing prefactors in the positive-radius Laplace integral give
the coefficient of the backward test. -/
theorem besselLaplace_normalization {h r α q : ℝ} (hh : 0 < h) (hr : 0 < r) (hq : 0 < q) :
    let d := r / (2 * h)
    let b := q + 1 / (2 * h)
    let A := 1 + 2 * h * q
    d ^ α * Real.exp (-r ^ 2 / (2 * h)) / (2 * h) * ((1 / b) ^ (α + 1) * Real.exp (d ^ 2 / b)) =
      r ^ α * (1 / A) ^ (α + 1) * Real.exp (-q * r ^ 2 / A) := by
  let d := r / (2 * h)
  let b := q + 1 / (2 * h)
  let A := 1 + 2 * h * q
  have hd : 0 < d := by dsimp [d]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hDen : (2 * h) * b = A := by
    dsimp [b, A]
    field_simp [hh.ne'] <;> ring
  have hRatio : d * (1 / b) = r * (1 / A) := by rw [← hDen]; dsimp [d]; ring
  have hRatio' : (1 / b) / (2 * h) = 1 / A := by rw [← hDen]; ring
  have hRad : d ^ α / (2 * h) * (1 / b) ^ (α + 1) =
      r ^ α * (1 / A) ^ (α + 1) := by
    rw [Real.rpow_add (by positivity : (0 : ℝ) < 1 / b),
      Real.rpow_add (by positivity : (0 : ℝ) < 1 / A), Real.rpow_one, Real.rpow_one]
    calc
      _ = (d ^ α * (1 / b) ^ α) * ((1 / b) / (2 * h)) := by ring
      _ = _ := by rw [← Real.mul_rpow hd.le (by positivity), hRatio, hRatio',
        Real.mul_rpow hr.le (by positivity)]
        <;> ring
  have hExp : -r ^ 2 / (2 * h) + d ^ 2 / b = -q * r ^ 2 / A := by
    dsimp [d, b, A]
    field_simp
    ring
  change d ^ α * Real.exp (-r ^ 2 / (2 * h)) / (2 * h) *
    ((1 / b) ^ (α + 1) * Real.exp (d ^ 2 / b)) = _
  calc
    _ = (d ^ α / (2 * h) * (1 / b) ^ (α + 1)) *
        (Real.exp (-r ^ 2 / (2 * h)) * Real.exp (d ^ 2 / b)) := by ring
    _ = _ := by rw [hRad, ← Real.exp_add, hExp]

end BrownianWinding

namespace BrownianWinding

/-- Radial derivatives after factoring out the harmonic power r^α. -/
theorem harmonicRadial_derivatives {α r : ℝ} (hr : 0 < r)
    {G G₁ : ℝ → ℝ} {G₂ : ℝ}
    (hG : HasDerivAt G (G₁ (r ^ 2)) (r ^ 2))
    (hG₁ : HasDerivAt G₁ G₂ (r ^ 2)) :
    let f (x : ℝ) := x ^ α * G (x ^ 2)
    let f₁ (x : ℝ) := x ^ α * (α / x * G (x ^ 2) + 2 * x * G₁ (x ^ 2))
    let f₂ := r ^ α *
      (α / r * (α / r * G (r ^ 2) + 2 * r * G₁ (r ^ 2)) -
        α / r ^ 2 * G (r ^ 2) + (2 * α + 2) * G₁ (r ^ 2) + 4 * r ^ 2 * G₂)
    HasDerivAt f (f₁ r) r ∧ HasDerivAt f₁ f₂ r ∧
      (f₂ + f₁ r / r - α ^ 2 * f r / r ^ 2) / 2 =
        r ^ α * (2 * (α + 1) * G₁ (r ^ 2) + 2 * r ^ 2 * G₂) := by
  let B (x : ℝ) := α / x * G (x ^ 2) + 2 * x * G₁ (x ^ 2)
  have hp : HasDerivAt (fun x : ℝ => x ^ α) (α * r ^ α / r) r := by
    convert Real.hasDerivAt_rpow_const (x := r) (p := α) (Or.inl hr.ne') using 1
    rw [Real.rpow_sub_one hr.ne']
    ring
  have hs : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hF := HasDerivAt.comp r (h := fun x : ℝ => x ^ 2) hG hs
  have hF₁ := HasDerivAt.comp r (h := fun x : ℝ => x ^ 2) hG₁ hs
  have hInv := (hasDerivAt_id r).inv hr.ne'
  have hFrac : HasDerivAt (fun x : ℝ => α / x) (-(α / r ^ 2)) r := by
    convert hInv.const_mul α using 1 <;> simp [div_eq_mul_inv] <;> ring
  have hLin : HasDerivAt (fun x : ℝ => 2 * x) 2 r := by
    simpa using (hasDerivAt_id r).const_mul 2
  have hB : HasDerivAt B (-(α / r ^ 2) * G (r ^ 2) +
      (2 * α + 2) * G₁ (r ^ 2) + 4 * r ^ 2 * G₂) r := by
    have ht := (hFrac.mul hF).add (hLin.mul hF₁)
    convert ht using 1 <;>
      first | (funext x; simp only [B, Pi.add_apply, Pi.mul_apply, Function.comp_apply])
            | (simp only [Function.comp_apply]; field_simp [hr.ne']; ring)
  constructor
  · convert hp.mul hF using 1 <;>
      first | (funext x; simp only [Pi.mul_apply, Function.comp_apply])
            | (simp only [Function.comp_apply]; field_simp [hr.ne'] <;> ring)
  constructor
  · change HasDerivAt (fun x : ℝ => x ^ α * B x) _ r
    convert hp.mul hB using 1
    dsimp [B]
    field_simp [hr.ne']
    ring
  · dsimp
    field_simp [hr.ne']
    ring

end BrownianWinding

namespace BrownianWinding

open MeasureTheory Set
open scoped ENNReal

private def besselDomain : Set (ℝ × ℝ) := Ici 0 ×ˢ Ioi 0

private noncomputable def besselTerm (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  (p.2 / 2) ^ (2 * (j : ℝ) + p.1) /
    ((j.factorial : ℝ) * Real.Gamma ((j : ℝ) + p.1 + 1))

private theorem continuousOn_besselTerm (j : ℕ) : ContinuousOn (besselTerm j) besselDomain := by
  intro p hp
  have hν : 0 ≤ p.1 := hp.1
  have hu : 0 < p.2 := hp.2
  have hn : ContinuousAt (fun p : ℝ × ℝ => (p.2 / 2) ^ (2 * (j : ℝ) + p.1)) p := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => p.2 / 2) p := by fun_prop
    have h2 : ContinuousAt (fun p : ℝ × ℝ => 2 * (j : ℝ) + p.1) p := by fun_prop
    exact h1.rpow h2 (.inl (div_pos hu (by norm_num)).ne')
  have hGarg : 0 < (j : ℝ) + p.1 + 1 := by positivity
  have hΓ : ContinuousAt Real.Gamma ((j : ℝ) + p.1 + 1) := by
    apply (Real.differentiableAt_Gamma (s := (j : ℝ) + p.1 + 1) ?_).continuousAt
    intro m
    have hm : (0 : ℝ) ≤ m := by positivity
    linarith only [hGarg, hm]
  have hA : ContinuousAt (fun p : ℝ × ℝ => (j : ℝ) + p.1 + 1) p := by fun_prop
  have hConst : ContinuousAt (fun _ : ℝ × ℝ => (j.factorial : ℝ)) p := continuousAt_const
  have hD := hConst.mul (ContinuousAt.comp (f := fun p : ℝ × ℝ => (j : ℝ) + p.1 + 1)
    (g := Real.Gamma) hΓ hA)
  have hDne : (j.factorial : ℝ) * Real.Gamma ((j : ℝ) + p.1 + 1) ≠ 0 :=
    (mul_pos (by exact_mod_cast Nat.factorial_pos j) (Real.Gamma_pos_of_pos hGarg)).ne'
  exact (hn.div hD hDne).continuousWithinAt

/-- The exact Bessel series, restricted to the physical order/argument domain,
is jointly Borel measurable. This assertion needs no convergence estimate. -/
theorem measurable_besselIFirst_nonnegativeOrder_positiveArgument :
    Measurable (fun p : ℝ × ℝ => if 0 ≤ p.1 ∧ 0 < p.2 then besselIFirst p.1 p.2 else 0) := by
  classical
  have hm : MeasurableSet besselDomain := measurableSet_Ici.prod measurableSet_Ioi
  have hsplit : (fun p : ℝ × ℝ => if 0 ≤ p.1 ∧ 0 < p.2 then besselIFirst p.1 p.2 else 0) =
      fun p => ∑' j, besselDomain.piecewise (besselTerm j) (fun _ => 0) p := by
    funext p
    by_cases hp : p ∈ besselDomain
    · have hp' : 0 ≤ p.1 ∧ 0 < p.2 := hp
      simp [hp, hp', Set.piecewise, besselIFirst, besselTerm]
    · have hp' : ¬(0 ≤ p.1 ∧ 0 < p.2) := hp
      simp [hp, hp', Set.piecewise]
  rw [hsplit]
  exact Measurable.tsum fun j => (continuousOn_besselTerm j).measurable_piecewise continuousOn_const hm

/-- The positive-radius density in equation (2.3), including the factor `r'`,
is a measurable ENNReal-valued function on the full product plane. -/
theorem measurable_liftedEndpointDensity_weight {h r : ℝ} (hh : 0 < h) (hr : 0 < r) :
    Measurable (fun p : ℝ × ℝ =>
      if 0 < p.1 then ENNReal.ofReal (p.1 * liftedEndpointDensity h r p.1 p.2) else 0) := by
  classical
  let b (q : (ℝ × ℝ) × ℝ) : ℝ :=
    let u := r * q.1.1 / h
    if 0 ≤ q.2 ∧ 0 < u then besselIFirst q.2 u else 0
  let f (q : (ℝ × ℝ) × ℝ) := Real.cos (q.2 * q.1.2) * b q
  let F (p : ℝ × ℝ) := ∫ ν in Ioi (0 : ℝ), f (p, ν)
  let c (p : ℝ × ℝ) := Real.exp (-(r ^ 2 + p.1 ^ 2) / (2 * h)) / (Real.pi * h)
  have hmap : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.2, r * q.1.1 / h)) := by fun_prop
  have hb : Measurable b := measurable_besselIFirst_nonnegativeOrder_positiveArgument.comp hmap
  have hf : Measurable f := (by fun_prop : Measurable (fun q : (ℝ × ℝ) × ℝ => Real.cos (q.2 * q.1.2))).mul hb
  have hF : Measurable F :=
    (hf.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
  have hc : Measurable c := by dsimp [c]; fun_prop
  have hm : Measurable (fun p : ℝ × ℝ =>
      if 0 < p.1 then ENNReal.ofReal (p.1 * (c p * F p)) else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (measurable_fst.mul (hc.mul hF)).ennreal_ofReal measurable_const
  convert hm using 1
  funext p
  by_cases hp : 0 < p.1
  · have hu : 0 < r * p.1 / h := div_pos (mul_pos hr hp) hh
    have hEq : F p = ∫ ν in Ioi (0 : ℝ), Real.cos (ν * p.2) * besselIFirst ν (r * p.1 / h) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro ν hν
      simp [f, b, (mem_Ioi.mp hν).le, hu]
    simp [hp, liftedEndpointDensity, c, hEq]
  · simp [hp]

end BrownianWinding

namespace BrownianWinding

open MeasureTheory Set

/-- Summable unit-interval bounds imply integrability in frequency. -/
theorem integrableOn_nonnegative_frequency_of_unit_bounds {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} {M : ℕ → ℝ} (hM : Summable M)
    (hF : AEStronglyMeasurable F ((volume : Measure ℝ).restrict (Ici 0)))
    (h_bound : ∀ (j : ℕ) (ν : ℝ), (j : ℝ) ≤ ν → ν ≤ (j : ℝ) + 1 → ‖F ν‖ ≤ M j) :
    IntegrableOn F (Ici 0) := by
  let J (j : ℕ) : Set ℝ := Ico (j : ℝ) ((j : ℝ) + 1)
  have h_all : (⋃ j, J j) = Ici 0 := by
    ext ν
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact (Nat.cast_nonneg j).trans hj.1
    · intro h
      exact mem_iUnion.2 ⟨⌊ν⌋₊, Nat.floor_le h, Nat.lt_floor_add_one ν⟩
  have hJm (j : ℕ) : MeasurableSet (J j) := measurableSet_Ico
  have hJn (j : ℕ) : (volume : Measure ℝ) (J j) = 1 := by
    simp [J, Real.volume_Ico]
  have hb (j : ℕ) : ∀ᵐ ν ∂(volume : Measure ℝ).restrict (J j), ‖F ν‖ ≤ M j :=
    (ae_restrict_iff' (hJm j)).2 (ae_of_all _ fun ν hν => h_bound j ν hν.1 hν.2.le)
  have h_const (j : ℕ) : IntegrableOn (fun _ : ℝ => M j) (J j) :=
    integrableOn_const (by rw [hJn]; exact ENNReal.one_ne_top)
  have h_int (j : ℕ) : IntegrableOn F (J j) := by
    refine (h_const j).mono' (hF.mono_measure (Measure.restrict_mono ?_ le_rfl)) (hb j)
    intro ν hν
    exact (Nat.cast_nonneg j).trans hν.1
  rw [← h_all]
  apply integrableOn_iUnion_of_summable_integral_norm h_int
  refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) ?_ hM
  intro j
  calc
    _ ≤ ∫ ν in J j, M j := integral_mono_ae (h_int j).norm (h_const j) (hb j)
    _ = M j := by simp [integral_const, measureReal_def, hJn]

/-- The Bessel Fourier coefficient is integrable over the nonnegative orders. -/
theorem integrableOn_besselIFirst_order {u : ℝ} (hu : 0 < u) :
    IntegrableOn (fun ν : ℝ => besselIFirst ν u) (Ici 0) := by
  obtain ⟨C, hC, hmajorant⟩ := besselIFirst_unit_order_majorant hu
  let A := max 1 (u / 2)
  have hsum : Summable (fun j : ℕ => C * A ^ (j + 1) / (j.factorial : ℝ)) := by
    simpa only [pow_succ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (Real.summable_pow_div_factorial A).mul_left (C * A)
  have hm : Measurable (fun ν : ℝ => if 0 ≤ ν ∧ 0 < u then besselIFirst ν u else 0) :=
    measurable_besselIFirst_nonnegativeOrder_positiveArgument.comp
      (measurable_id.prodMk measurable_const)
  have heq : (fun ν : ℝ => if 0 ≤ ν ∧ 0 < u then besselIFirst ν u else 0) =ᵐ[
      (volume : Measure ℝ).restrict (Ici 0)] fun ν => besselIFirst ν u := by
    refine (ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun ν hν => ?_)
    simp [mem_Ici.mp hν, hu]
  apply integrableOn_nonnegative_frequency_of_unit_bounds hsum (hm.aestronglyMeasurable.congr heq)
  intro j ν hν hν'
  rw [Real.norm_eq_abs, abs_of_nonneg (besselIFirst_nonnegative ((Nat.cast_nonneg j).trans hν) hu.le)]
  exact hmajorant j ν u hν hν' hu le_rfl

end BrownianWinding

namespace BrownianWinding

open Set

/-- The defining Bessel series is continuous in order on every bounded
nonnegative interval at each fixed positive argument. -/
theorem continuousOn_besselIFirst_order_Icc {u M : ℝ} (hu : 0 < u) (hM : 0 ≤ M) :
    ContinuousOn (fun ν : ℝ => besselIFirst ν u) (Icc 0 M) := by
  let x := u / 2
  let A (ν : ℝ) := x ^ ν / Real.Gamma (ν + 1)
  let term (j : ℕ) (ν : ℝ) := besselTerm j (ν, u)
  have hx : 0 < x := by dsimp [x]; positivity
  have hContinuousA : ContinuousOn A (Icc 0 M) := by
    intro ν hν
    have h0 : 0 < ν + 1 := by linarith [hν.1]
    have hNumerator : ContinuousAt (fun t : ℝ => x ^ t) ν :=
      continuousAt_const.rpow continuousAt_id (.inl hx.ne')
    have hGamma : ContinuousAt Real.Gamma (ν + 1) := by
      apply (Real.differentiableAt_Gamma (s := ν + 1) ?_).continuousAt
      intro j
      have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hArg : ContinuousAt (fun t : ℝ => t + 1) ν := by fun_prop
    have hDenominator : ContinuousAt (fun t : ℝ => Real.Gamma (t + 1)) ν :=
      ContinuousAt.comp (f := fun t : ℝ => t + 1) (g := Real.Gamma) hGamma hArg
    exact (hNumerator.div hDenominator (Real.Gamma_pos_of_pos h0).ne').continuousWithinAt
  obtain ⟨ν₀, _, hν₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hM⟩ hContinuousA
  change ContinuousOn (fun ν => ∑' j, term j ν) (Icc 0 M)
  have hPair : ContinuousOn (fun ν : ℝ => (ν, u)) (Icc 0 M) :=
    (continuous_id.prodMk continuous_const).continuousOn
  refine continuousOn_tsum (u := fun j : ℕ => A ν₀ * ((x ^ 2) ^ j / (j.factorial : ℝ)))
    (fun j => (continuousOn_besselTerm j).comp hPair (fun ν hν => ⟨hν.1, hu⟩))
    ((Real.summable_pow_div_factorial (x ^ 2)).mul_left (A ν₀)) ?_
  intro j ν hν
  rw [Real.norm_of_nonneg (show 0 ≤ term j ν from besselTerm_nonneg hν.1 hu.le j)]
  have hBound : term j ν ≤ A ν * ((x ^ 2) ^ j / (j.factorial : ℝ)) :=
    besselTerm_le_expTerm hν.1 hu j
  exact hBound.trans
    (mul_le_mul_of_nonneg_right (hν₀ hν) (by positivity))

end BrownianWinding
