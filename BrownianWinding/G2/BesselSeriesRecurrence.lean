import BrownianWinding.G2.LiftedDensityAnalytic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace BrownianWinding

open Filter Set
open scoped Topology

noncomputable def besselPowerTerm (ν x : ℝ) (n : ℕ) : ℝ :=
  x ^ n / ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν + 1))

/-- The normalized power series in the squared, halved Bessel argument. -/
noncomputable def besselPowerSeries (ν x : ℝ) : ℝ := ∑' n : ℕ, besselPowerTerm ν x n

private theorem norm_besselPowerTerm_le {ν x M : ℝ} (hν : 0 ≤ ν) (hx : |x| ≤ M) (n : ℕ) :
    ‖besselPowerTerm ν x n‖ ≤ (1 / Real.Gamma (ν + 1)) * (M ^ n / (n.factorial : ℝ)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hx
  have hγ₀ : 0 < Real.Gamma (ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hγₙ : 0 < Real.Gamma ((n : ℝ) + ν + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hFact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hGamma : Real.Gamma (ν + 1) ≤ Real.Gamma ((n : ℝ) + ν + 1) := by
    refine (le_mul_of_one_le_left hγ₀.le ?_).trans (gamma_ge_factorial_mul hν n)
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  rw [besselPowerTerm, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (mul_pos hFact hγₙ)]
  calc
    _ ≤ M ^ n / ((n.factorial : ℝ) * Real.Gamma ((n : ℝ) + ν + 1)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hx n) (by positivity)
    _ ≤ M ^ n / ((n.factorial : ℝ) * Real.Gamma (ν + 1)) :=
      div_le_div_of_nonneg_left (pow_nonneg hM n) (mul_pos hFact hγ₀)
        (mul_le_mul_of_nonneg_left hGamma hFact.le)
    _ = _ := by ring

private theorem summable_besselPowerTerm {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) : Summable (besselPowerTerm ν x) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial |x|).mul_left (1 / Real.Gamma (ν + 1)))
    (norm_besselPowerTerm_le hν le_rfl)

private noncomputable def besselPowerTermDeriv (ν x : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => besselPowerTerm (ν + 1) x n

private theorem hasDerivAt_besselPowerTerm {ν : ℝ} (hν : 0 ≤ ν) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => besselPowerTerm ν y n) (besselPowerTermDeriv ν x n) x := by
  cases n with
  | zero =>
    simpa only [besselPowerTerm, besselPowerTermDeriv, pow_zero, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, zero_add, one_mul] using (hasDerivAt_const x (1 / Real.Gamma (ν + 1)))
  | succ n =>
    change HasDerivAt (fun y => besselPowerTerm ν y n.succ) (besselPowerTerm (ν + 1) x n) x
    have h := (hasDerivAt_pow n.succ x).div_const ((n.succ.factorial : ℝ) *
      Real.Gamma ((n.succ : ℝ) + ν + 1))
    have hγ : Real.Gamma ((n : ℝ) + (ν + 1) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    convert h using 1 <;> first | rfl | (
      simp only [besselPowerTerm, Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        show (n : ℝ) + 1 + ν + 1 = (n : ℝ) + (ν + 1) + 1 by ring]
      field_simp [hγ, hf, show (n : ℝ) + 1 ≠ 0 by positivity])

/-- Order raising differentiates the normalized Bessel series. -/
theorem hasDerivAt_besselPowerSeries {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    HasDerivAt (besselPowerSeries ν) (besselPowerSeries (ν + 1) x) x := by
  let M := |x| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hX : x ∈ Ioo (-M) M := by dsimp [M]; exact ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  let D : ℕ → ℝ := fun n => match n with
    | 0 => 0
    | j + 1 => (1 / Real.Gamma (ν + 2)) * (M ^ j / (j.factorial : ℝ))
  have hDomSum : Summable D := by
    apply (summable_nat_add_iff 1).1
    exact (Real.summable_pow_div_factorial M).mul_left (1 / Real.Gamma (ν + 2))
  have hBound (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-M) M) : ‖besselPowerTermDeriv ν y n‖ ≤ D n := by
    cases n with
    | zero => simp [besselPowerTermDeriv, D]
    | succ n =>
      have hAbs : |y| ≤ M := abs_le.mpr ⟨hy.1.le, hy.2.le⟩
      simpa only [D, besselPowerTermDeriv, show ν + 1 + 1 = ν + 2 by ring] using
        norm_besselPowerTerm_le (show 0 ≤ ν + 1 by positivity) hAbs n
  have h := hasDerivAt_tsum_of_isPreconnected hDomSum isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hasDerivAt_besselPowerTerm hν n y) hBound hX (summable_besselPowerTerm hν x) hX
  have hSumD : Summable (besselPowerTermDeriv ν x) := by
    apply (summable_nat_add_iff 1).1
    exact summable_besselPowerTerm (show 0 ≤ ν + 1 by positivity) x
  rw [hSumD.tsum_eq_zero_add] at h
  have hForm : (fun z : ℝ => ∑' n : ℕ, besselPowerTerm ν z n) = besselPowerSeries ν := by
    funext z
    simp only [besselPowerSeries]
  rw [← hForm]
  simpa only [besselPowerSeries, besselPowerTermDeriv, zero_add] using h

/-- The original positive-order series factors off its fractional power exactly. -/
theorem besselIFirst_eq_powerSeries {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    besselIFirst ν u = (u / 2) ^ ν * besselPowerSeries ν ((u / 2) ^ 2) := by
  have ha : 0 < u / 2 := by positivity
  rw [besselIFirst, besselPowerSeries, ← (summable_besselPowerTerm hν _).tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [besselPowerTerm, Real.rpow_add ha, show (2 : ℝ) * (n : ℝ) = ((2 * n : ℕ) : ℝ) by norm_cast,
    Real.rpow_natCast, pow_mul]
  ring

/-- The defining series satisfies the first-kind order-raising derivative identity. -/
theorem hasDerivAt_besselIFirst_raise {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    HasDerivAt (besselIFirst ν) (ν / u * besselIFirst ν u + besselIFirst (ν + 1) u) u := by
  let a := u / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : HasDerivAt (fun x : ℝ => x / 2) (1 / 2 : ℝ) u := by
    simpa only [id_eq] using (hasDerivAt_id u).div_const (2 : ℝ)
  have hPow : HasDerivAt (fun x : ℝ => (x / 2) ^ ν) (ν / u * a ^ ν) u := by
    convert (Real.hasDerivAt_rpow_const (p := ν) (Or.inl ha.ne')).comp u hA using 1 <;>
      first | rfl | (change ν / u * a ^ ν = ν * a ^ (ν - 1) * (1 / 2)
                     rw [Real.rpow_sub_one ha.ne']
                     dsimp [a]
                     field_simp [hu.ne'] <;> ring)
  have hSq : HasDerivAt (fun x : ℝ => (x / 2) ^ 2) a u := by
    convert hA.pow 2 using 1
    norm_num [a]
    <;> ring
  have hG := (hasDerivAt_besselPowerSeries hν (a ^ 2)).comp u hSq
  have hProduct := hPow.mul hG
  have hEq : (fun x : ℝ => (x / 2) ^ ν * besselPowerSeries ν ((x / 2) ^ 2)) =ᶠ[𝓝 u] besselIFirst ν := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    exact (besselIFirst_eq_powerSeries hν hx).symm
  apply (hProduct.congr_of_eventuallyEq hEq.symm).congr_deriv
  rw [besselIFirst_eq_powerSeries hν hu, besselIFirst_eq_powerSeries (show 0 ≤ ν + 1 by positivity) hu]
  change ν / u * a ^ ν * besselPowerSeries ν (a ^ 2) + a ^ ν * (besselPowerSeries (ν + 1) (a ^ 2) * a) = _
  rw [Real.rpow_add ha, Real.rpow_one]
  ring

private theorem besselPowerTerm_order_recurrence {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) (n : ℕ) :
    besselPowerTerm ν x n = (ν + 1) * besselPowerTerm (ν + 1) x n +
      x * besselPowerTermDeriv (ν + 1) x n := by
  have hΓ (m : ℕ) : Real.Gamma ((m : ℝ) + ν + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  cases n with
  | zero =>
    simp only [besselPowerTerm, besselPowerTermDeriv, Nat.cast_zero, Nat.factorial_zero,
      Nat.cast_one, pow_zero, zero_add, one_mul, mul_zero, add_zero]
    rw [Real.Gamma_add_one (show ν + 1 ≠ 0 by positivity)]
    field_simp [(Real.Gamma_pos_of_pos (show 0 < ν + 1 by positivity)).ne', show ν + 1 ≠ 0 by positivity]
  | succ n =>
    simp only [besselPowerTerm, besselPowerTermDeriv, Nat.cast_succ, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, show ν + 1 + 1 = ν + 2 by ring]
    have hEq₁ : (n : ℝ) + 1 + (ν + 1) + 1 = ((n : ℝ) + 1 + ν + 1) + 1 := by ring
    have hEq₂ : (n : ℝ) + (ν + 2) + 1 = ((n : ℝ) + 1 + ν + 1) + 1 := by ring
    rw [hEq₁, hEq₂, Real.Gamma_add_one (show (n : ℝ) + 1 + ν + 1 ≠ 0 by positivity)]
    have hGamma : Real.Gamma ((n : ℝ) + 1 + ν + 1) ≠ 0 := by
      simpa only [Nat.cast_succ] using hΓ n.succ
    have hFact : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp [hGamma, hFact, show (n : ℝ) + 1 ≠ 0 by positivity,
      show (n : ℝ) + 1 + ν + 1 ≠ 0 by positivity]
    ring

private theorem besselPowerSeries_order_recurrence {ν : ℝ} (hν : 0 ≤ ν) (x : ℝ) :
    besselPowerSeries ν x = (ν + 1) * besselPowerSeries (ν + 1) x + x * besselPowerSeries (ν + 2) x := by
  have hS₁ := summable_besselPowerTerm (show 0 ≤ ν + 1 by positivity) x
  have hSD : Summable (besselPowerTermDeriv (ν + 1) x) := by
    apply (summable_nat_add_iff 1).1
    simpa only [besselPowerTermDeriv, show ν + 1 + 1 = ν + 2 by ring] using
      summable_besselPowerTerm (show 0 ≤ ν + 2 by positivity) x
  have hD : (∑' n : ℕ, besselPowerTermDeriv (ν + 1) x n) = besselPowerSeries (ν + 2) x := by
    rw [hSD.tsum_eq_zero_add]
    simp only [besselPowerTermDeriv, zero_add, besselPowerSeries, show ν + 1 + 1 = ν + 2 by ring]
  unfold besselPowerSeries at ⊢
  change _ = (ν + 1) * (∑' n : ℕ, besselPowerTerm (ν + 1) x n) + x * besselPowerSeries (ν + 2) x
  rw [← hD, ← hS₁.tsum_mul_left, ← hSD.tsum_mul_left, ← Summable.tsum_add (hS₁.mul_left _) (hSD.mul_left _)]
  exact tsum_congr (besselPowerTerm_order_recurrence hν x)

/-- The usual three-order recurrence with positive argument, derived termwise. -/
theorem besselIFirst_order_recurrence {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    besselIFirst ν u = 2 * (ν + 1) / u * besselIFirst (ν + 1) u + besselIFirst (ν + 2) u := by
  let a := u / 2
  have ha : 0 < a := by dsimp [a]; positivity
  rw [besselIFirst_eq_powerSeries hν hu, besselIFirst_eq_powerSeries (show 0 ≤ ν + 1 by positivity) hu,
    besselIFirst_eq_powerSeries (show 0 ≤ ν + 2 by positivity) hu]
  change a ^ ν * besselPowerSeries ν (a ^ 2) =
    2 * (ν + 1) / u * (a ^ (ν + 1) * besselPowerSeries (ν + 1) (a ^ 2)) +
      a ^ (ν + 2) * besselPowerSeries (ν + 2) (a ^ 2)
  rw [besselPowerSeries_order_recurrence hν, Real.rpow_add ha, Real.rpow_one, Real.rpow_add ha, Real.rpow_two]
  have hFactor : 2 * (ν + 1) / u * a = ν + 1 := by
    dsimp [a]
    field_simp [hu.ne']
    <;> ring
  calc
    _ = (ν + 1) * (a ^ ν * besselPowerSeries (ν + 1) (a ^ 2)) +
        a ^ ν * a ^ 2 * besselPowerSeries (ν + 2) (a ^ 2) := by ring
    _ = (2 * (ν + 1) / u * a) * (a ^ ν * besselPowerSeries (ν + 1) (a ^ 2)) +
        a ^ ν * a ^ 2 * besselPowerSeries (ν + 2) (a ^ 2) := by rw [hFactor]
    _ = _ := by ring

/-- The first derivative of the defining Bessel series on the positive axis. -/
noncomputable def besselIFirstDeriv (ν u : ℝ) : ℝ :=
  ν / u * besselIFirst ν u + besselIFirst (ν + 1) u

/-- The second derivative of the defining Bessel series on the positive axis. -/
noncomputable def besselIFirstDeriv₂ (ν u : ℝ) : ℝ :=
  -ν / u ^ 2 * besselIFirst ν u + ν / u * besselIFirstDeriv ν u + besselIFirstDeriv (ν + 1) u

theorem hasDerivAt_besselIFirstDeriv {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    HasDerivAt (besselIFirstDeriv ν) (besselIFirstDeriv₂ ν u) u := by
  have hInv : HasDerivAt (fun x : ℝ => ν / x) (-ν / u ^ 2) u := by
    convert ((hasDerivAt_id u).inv hu.ne').const_mul ν using 1 <;> simp [div_eq_mul_inv] <;> ring
  have h := (hInv.mul (hasDerivAt_besselIFirst_raise hν hu)).add
    (hasDerivAt_besselIFirst_raise (show 0 ≤ ν + 1 by positivity) hu)
  have hForm : ((fun x => ν / x) * besselIFirst ν + besselIFirst (ν + 1)) = besselIFirstDeriv ν := by
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, besselIFirstDeriv]
  rw [← hForm]
  simpa only [besselIFirstDeriv, besselIFirstDeriv₂, Pi.add_apply, Pi.mul_apply] using h

/-- The defining Bessel series satisfies the modified Bessel equation on `(0, ∞)`. -/
theorem besselIFirst_differentialEquation {ν u : ℝ} (hν : 0 ≤ ν) (hu : 0 < u) :
    u ^ 2 * besselIFirstDeriv₂ ν u + u * besselIFirstDeriv ν u = (u ^ 2 + ν ^ 2) * besselIFirst ν u := by
  have hR : besselIFirst (ν + 2) u = besselIFirst ν u - 2 * (ν + 1) / u * besselIFirst (ν + 1) u := by
    linarith only [besselIFirst_order_recurrence hν hu]
  unfold besselIFirstDeriv₂ besselIFirstDeriv
  rw [show ν + 1 + 1 = ν + 2 by ring, hR]
  field_simp [hu.ne']
  <;> ring

#print axioms hasDerivAt_besselPowerSeries
#print axioms hasDerivAt_besselIFirst_raise
#print axioms besselIFirst_differentialEquation

end BrownianWinding
