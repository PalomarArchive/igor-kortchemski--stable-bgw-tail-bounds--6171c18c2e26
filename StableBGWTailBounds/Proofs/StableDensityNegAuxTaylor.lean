/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Taylor estimates for the stable Fourier exponent

The integral remainder and its real-part bound.
-/

public section

open Complex MeasureTheory Set

namespace StableBGWTailBounds
namespace StableDensityNeg

/-- The Fourier exponent after subtracting its constant and linear terms. -/
@[expose] noncomputable def phase (a v : ℝ) : ℂ :=
  (1 + (v : ℂ) * I) ^ (a : ℂ) - 1 - (a : ℂ) * v * I

private noncomputable def line (v s : ℝ) : ℂ := 1 + (s : ℂ) * v * I

@[local simp] private theorem line_re (v s : ℝ) : (line v s).re = 1 := by
  simp [line, Complex.add_re, Complex.mul_re, Complex.mul_im]

private theorem line_slit (v s : ℝ) : line v s ∈ slitPlane :=
  Or.inl (by simp)

private theorem deriv_line_pow (a : ℂ) (v s : ℝ) :
    HasDerivAt (fun s => line v s ^ a)
      (a * line v s ^ (a - 1) * ((v : ℂ) * I)) s := by
  have hd : HasDerivAt (fun z : ℂ => 1 + z * ((v : ℂ) * I)) ((v : ℂ) * I) (s : ℂ) := by
    simpa using (((hasDerivAt_id (s : ℂ)).mul_const ((v : ℂ) * I)).const_add 1)
  have hc : 1 + (s : ℂ) * ((v : ℂ) * I) ∈ slitPlane := by
    simpa [line, mul_assoc] using line_slit v s
  simpa only [line, mul_assoc] using (hd.cpow_const (c := a) hc).comp_ofReal

/-- The integrand in the second-order Taylor remainder. -/
noncomputable def remainder (a v s : ℝ) : ℂ :=
  (1 - (s : ℂ)) * line v s ^ ((a : ℂ) - 2)

private theorem continuous_remainder_pair (a : ℝ) :
    Continuous (fun p : ℝ × ℝ => remainder a p.1 p.2) := by
  have hline : Continuous (fun p : ℝ × ℝ => line p.1 p.2) := by
    unfold line
    fun_prop
  exact (continuous_const.sub (continuous_ofReal.comp continuous_snd)).mul <|
    continuous_iff_continuousAt.mpr fun p =>
      (continuousAt_cpow_const (line_slit p.1 p.2)).comp (f := fun p : ℝ × ℝ => line p.1 p.2) (hline.continuousAt (x := p))

private theorem continuous_remainder (a v : ℝ) : Continuous (remainder a v) :=
  (continuous_remainder_pair a).comp (continuous_const.prodMk continuous_id)

/-- Integral Taylor identity for the centered Fourier exponent. -/
theorem phase_eq (a v : ℝ) :
    phase a v = ((- (a * (a - 1) * v ^ 2) : ℝ) : ℂ) *
      (∫ s in (0 : ℝ)..1, remainder a v s) := by
  let G := fun s : ℝ => line v s ^ (a : ℂ)
  let D := fun s : ℝ => (a : ℂ) * line v s ^ ((a : ℂ) - 1) * ((v : ℂ) * I)
  let c : ℂ := ((- (a * (a - 1) * v ^ 2) : ℝ) : ℂ)
  have hD (s : ℝ) : HasDerivAt D ((a : ℂ) * (((a : ℂ) - 1) *
      line v s ^ ((a : ℂ) - 2) * ((v : ℂ) * I)) * ((v : ℂ) * I)) s := by
    have hexp : ((a : ℂ) - 1) - 1 = (a : ℂ) - 2 := by ring
    simpa only [D, hexp] using
      (((deriv_line_pow ((a : ℂ) - 1) v s).const_mul (a : ℂ)).mul_const ((v : ℂ) * I))
  have hF (s : ℝ) :
      HasDerivAt (fun s : ℝ => G s + (1 - (s : ℂ)) * D s) (c * remainder a v s) s := by
    have hlinear : HasDerivAt (fun s : ℝ => 1 - (s : ℂ)) (-1) s := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).const_sub 1)
    convert (deriv_line_pow (a : ℂ) v s).add (hlinear.mul (hD s)) using 1
    simp only [c, remainder, D, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_pow]
    linear_combination ((a : ℂ) * ((a : ℂ) - 1) * (v : ℂ)^2 *
      (1 - (s : ℂ)) * line v s ^ ((a : ℂ) - 2)) * (Complex.I_sq).symm
  have hi := ((continuous_remainder a v).const_mul c).intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s) hi
  rw [intervalIntegral.integral_const_mul] at h
  simpa [G, D, line, phase, c, mul_assoc, sub_add_eq_sub_sub] using h.symm

private theorem integral_weight : (∫ s in (0 : ℝ)..1, 1 - s) = 1 / 2 := by
  rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1 : ℝ)) (g := fun x : ℝ => x)
    (continuous_const.intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1),
    intervalIntegral.integral_const, integral_id]
  norm_num

/-- The integral remainder coefficient is continuous, including at the origin. -/
theorem continuous_remainder_integral (a : ℝ) :
    Continuous (fun v => ∫ s in (0 : ℝ)..1, remainder a v s) := by
  simp_rw [intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (continuous_remainder_pair a) isCompact_Icc

/-- At the origin the integral remainder coefficient equals one half. -/
theorem remainder_integral_zero (a : ℝ) :
    (∫ s in (0 : ℝ)..1, remainder a 0 s) = (1 : ℂ) / 2 := by
  simp only [remainder, line, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
    Complex.one_cpow, mul_one]
  rw [← Complex.ofReal_one]
  simp_rw [← Complex.ofReal_sub]
  rw [intervalIntegral.integral_ofReal, integral_weight]
  norm_num

private theorem cos_pos {a : ℝ} (ha : 1 < a) (ha2 : a < 2) :
    0 < Real.cos ((2 - a) * Real.pi / 2) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos, mul_pos (sub_pos.mpr ha) Real.pi_pos,
    mul_pos (sub_pos.mpr ha2) Real.pi_pos]

/-- The positive coefficient in the real-part estimate. -/
@[expose] noncomputable def kappa (a : ℝ) : ℝ :=
  a * (a - 1) / 2 * Real.cos ((2 - a) * Real.pi / 2)

/-- Positivity of the coefficient `kappa`. -/
theorem kappa_pos {a : ℝ} (ha : 1 < a) (ha2 : a < 2) : 0 < kappa a :=
  mul_pos (div_pos (mul_pos (by linarith) (sub_pos.mpr ha)) (by norm_num)) (cos_pos ha ha2)

private theorem line_pow_re_ge {a : ℝ} (ha : 1 < a) (ha2 : a < 2)
    (v : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 + |v|) ^ (a - 2) * Real.cos ((2 - a) * Real.pi / 2) ≤
      (line v s ^ ((a : ℂ) - 2)).re := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.cpow_ofReal_re]
  have hn : 1 ≤ ‖line v s‖ := by simpa using Complex.abs_re_le_norm (line v s)
  have hnorm : ‖line v s‖ ≤ 1 + |v| := calc
    ‖line v s‖ ≤ ‖(1 : ℂ)‖ + ‖(s : ℂ) * v * I‖ := norm_add_le _ _
    _ = 1 + s * |v| := by simp [abs_of_nonneg hs.1, Real.norm_eq_abs]
    _ ≤ 1 + |v| := add_le_add_right (mul_le_of_le_one_left (abs_nonneg v) hs.2) 1
  have harg : |arg (line v s)| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by simp)
  have hangle : |arg (line v s) * (a - 2)| ≤ (2 - a) * Real.pi / 2 := by
    rw [abs_mul, abs_of_neg (sub_neg.mpr ha2)]
    calc
      _ ≤ (Real.pi / 2) * (-(a - 2)) := mul_le_mul_of_nonneg_right harg (by linarith)
      _ = _ := by ring
  have hc : Real.cos ((2 - a) * Real.pi / 2) ≤ Real.cos (arg (line v s) * (a - 2)) := by
    rw [← Real.cos_abs (arg (line v s) * (a - 2))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by
      nlinarith [Real.pi_pos, mul_pos (sub_pos.mpr ha) Real.pi_pos]) hangle
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith) hnorm (by linarith))
    hc (cos_pos ha ha2).le (Real.rpow_nonneg (norm_nonneg _) _)

/-- Global real-part bound for the centered Fourier exponent. -/
theorem phase_re_le {a : ℝ} (ha : 1 < a) (ha2 : a < 2) (v : ℝ) :
    (phase a v).re ≤ -kappa a * v ^ 2 * (1 + |v|) ^ (a - 2) := by
  let b := (1 + |v|) ^ (a - 2) * Real.cos ((2 - a) * Real.pi / 2)
  have hInt := (continuous_remainder a v).intervalIntegrable (μ := volume) 0 1
  rw [phase_eq, Complex.re_ofReal_mul, intervalIntegral.integral_of_le zero_le_one,
    ← show (∫ s in Ioc (0 : ℝ) 1, (remainder a v s).re) =
      (∫ s in Ioc (0 : ℝ) 1, remainder a v s).re from integral_re hInt.1]
  have hLower : b / 2 ≤ ∫ s in Ioc (0 : ℝ) 1, (remainder a v s).re := by
    calc
      b / 2 = ∫ s in (0 : ℝ)..1, b * (1 - s) := by
        rw [intervalIntegral.integral_const_mul, integral_weight]
        ring
      _ ≤ ∫ s in (0 : ℝ)..1, (remainder a v s).re := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ ?_
        · exact (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _
        · exact (Complex.continuous_re.comp (continuous_remainder a v)).intervalIntegrable _ _
        · intro s hs
          have hr : (remainder a v s).re =
              (1 - s) * (line v s ^ ((a : ℂ) - 2)).re := by
            rw [remainder, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.re_ofReal_mul]
          rw [hr, mul_comm b]
          exact mul_le_mul_of_nonneg_left (line_pow_re_ge ha ha2 v hs) (sub_nonneg.mpr hs.2)
      _ = _ := intervalIntegral.integral_of_le zero_le_one
  calc
    _ ≤ -(a * (a - 1) * v ^ 2) * (b / 2) :=
      mul_le_mul_of_nonpos_left hLower (neg_nonpos.mpr (by positivity))
    _ = _ := by dsimp [b, kappa]; ring

end StableDensityNeg
end StableBGWTailBounds
