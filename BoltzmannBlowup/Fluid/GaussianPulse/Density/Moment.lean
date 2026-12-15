module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Smooth
public import BoltzmannBlowup.Fluid.Pulse.Observable

/-!
# Differentiation of single-shell Gaussian masses

For the support annuli of `eq:pulse`, velocities can be normalised by
the packet speed. This yields exact differentiation under the integral
and a bound on every spatial derivative on bounded sets.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {S : Packets} {n : ℕ} {T t d : ℝ}

/-- Packet density in physical position before summing over shells. -/
def term (S : Packets) (d T t : ℝ) (n : ℕ) (x : Vel) : ℝ :=
  massAt (profile S d n) (clock T t n) (sc n 1 • x)

/-- The velocity integrand after normalising the shell speed. -/
def sample (S : Packets) (d : ℝ) (n : ℕ) (s : ℝ) (y w : Vel) : ℝ :=
  profile S d n (y + s • (speed n • w),speed n • w)

/-- Normalised velocities range over the ball of radius four. -/
theorem sample_good (hn : (S.P n).K₀ ≤ speed n) (d s : ℝ) :
    Sample (sample S d n s) := by
  constructor
  · exact (profile_smooth hn d).comp
      (show ContDiff ℝ ∞ (fun p : Phase => (p.1 + s • (speed n • p.2),speed n • p.2))
        by fun_prop)
  · intro y w hw
    have h : ‖speed n • w‖ ≤ 4 * speed n := (profile_support hn hw).2
    rw [norm_smul_of_nonneg (speed_pos n).le,mul_comm 4] at h
    exact (mul_le_mul_iff_right₀ (speed_pos n)).mp h

/-- Exact scaling of the mass integral. -/
theorem mass_normalized (S : Packets) (d : ℝ) (n : ℕ) (s : ℝ) :
    massAt (profile S d n) s = (speed n ^ 3) • average (sample S d n s) := by
  funext y
  exact integral_scale_back (speed_pos n) (fun z => profile S d n (y + s • z,z))

/-- The mass integral of an admissible packet is smooth for every shift. -/
theorem mass_smooth (hn : (S.P n).K₀ ≤ speed n) (d s : ℝ) :
    ContDiff ℝ ∞ (massAt (profile S d n) s) := by
  rw [mass_normalized]
  exact (sample_good hn d s).average_smooth.const_smul (speed n ^ 3)

/-- Smoothness of a shell in the physical variables. -/
theorem term_smooth (hn : (S.P n).K₀ ≤ speed n) (d T t : ℝ) :
    ContDiff ℝ ∞ (term S d T t n) :=
  (mass_smooth hn d _).comp (contDiff_const_smul _)

/-- Higher derivatives commute with every smooth normalised velocity
average, including vector-valued current integrands. -/
theorem average_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {f : Vel → Vel → E} (hf : Sample f) (k : ℕ) (y : Vel) :
    iteratedFDeriv ℝ k (average f) y =
      ∫ w, iteratedFDeriv ℝ k (fun x => f x w) y := by
  induction k generalizing E with
  | zero =>
    exact ((continuousMultilinearCurryFin0 ℝ Vel E).symm.toLinearIsometry.integral_comp_comm
      (f y)).symm
  | succ k ih =>
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      show fderiv ℝ (average f) = average (dy f) from funext hf.average_derivative,
      ih hf.derivative]
    exact ((continuousMultilinearCurryRightEquiv' ℝ k Vel E).symm.toLinearIsometry.integral_comp_comm
      (fun w => iteratedFDeriv ℝ k (fun x => dy f x w) y)).symm

/-- Every spatial derivative of the mass is the velocity integral of
the translated derivative of the profile in packet variables. -/
theorem mass_jet (hn : (S.P n).K₀ ≤ speed n) (d s : ℝ) (k : ℕ) (y : Vel) :
    iteratedFDeriv ℝ k (massAt (profile S d n) s) y =
      ∫ z, iteratedFDeriv ℝ k (fun a => profile S d n (a,z)) (y + s • z) := by
  have hs := sample_good hn d s
  rw [mass_normalized,iteratedFDeriv_const_smul_apply
    (hs.average_smooth.of_le (by simp)).contDiffAt,average_jet hs,
    integral_scale_back (speed_pos n) (fun z => iteratedFDeriv ℝ k
      (fun a => profile S d n (a,z)) (y + s • z))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun w => iteratedFDeriv_comp_add_right
    (f := fun a => profile S d n (a,speed n • w)) k _ _

/-- Physical derivatives cost one inverse radius per order. -/
theorem term_jet (hn : (S.P n).K₀ ≤ speed n) (d T t : ℝ) (k : ℕ) (x : Vel) :
    ‖iteratedFDeriv ℝ k (term S d T t n) x‖ = sc n 1 ^ k *
      ‖iteratedFDeriv ℝ k (massAt (profile S d n) (clock T t n)) (sc n 1 • x)‖ := by
  have hm : ContDiff ℝ k (massAt (profile S d n) (clock T t n)) :=
    (mass_smooth hn d _).of_le (by simp)
  unfold term
  rw [iteratedFDeriv_comp_const_smul _ hm, norm_smul_of_nonneg
    (pow_nonneg (sc_nonneg _ _) k)]

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
