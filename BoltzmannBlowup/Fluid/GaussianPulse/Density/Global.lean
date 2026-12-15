module

public import BoltzmannBlowup.Fluid.GaussianPulse.Density.Lp

/-!
# The unscaled gradient in the global critical norm

The bound $C r^{d-1}\langle x/r\rangle^{-2}$ in `sec:conclude`
holds for the full spatial derivative of each actual shell. The unscaled
$L^3$ norm of the gradient of the sum is controlled by $C r_N^d$.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

namespace Density

variable {S : Packets} {d T t ε : ℝ} {N : ℕ} {H : Gas}

/-- Spatial derivative of the physical mass of one shell in the exact
velocity variables, uniformly in both time and the kinetic scale. -/
theorem SpatialBounds.shell_gradient (h : SpatialBounds S d) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ {ε : ℝ}, 0 < ε → ∀ T t x,
      ‖fderiv ℝ (rho (shell ε T S d n) t) x‖ ≤
        C * sc n (1-d) * bracket (sc n 1 • x) ^ (-2:ℝ) := by
  obtain ⟨C,hC,hu⟩ := h.term_rate 1
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with n hn ε hε T t x
  rw [show rho (shell ε T S d n) t = term S d T t n from funext (rho_shell hε T S d n t)]
  simpa only [norm_iteratedFDeriv_one,Nat.cast_one] using hn T t x

/-- The spatial $L^3$ norm of the full derivative of a shell is bounded
by its geometric amplitude independently of time. -/
theorem SpatialBounds.derivative_bound (h : SpatialBounds S d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ T t,
      MemLp (fderiv ℝ (term S d T t n)) 3 volume ∧
      (eLpNorm (fderiv ℝ (term S d T t n)) 3 volume).toReal ≤ C * sc n (-d) := by
  obtain ⟨C,hC,hu⟩ := h.term_rate 1
  refine ⟨C * (eLpNorm (fun y : Vel => bracket y ^ (-2:ℝ)) 3 volume).toReal,by positivity,?_⟩
  filter_upwards [admissible S,hu] with n hn hk T t
  have hc := (term_smooth hn d T t).continuous_fderiv (by simp)
  have hm := hc.aestronglyMeasurable (μ := volume)
  obtain ⟨ha,hb⟩ := critical_norm (mul_nonneg hC.le (sc_nonneg n (-d))) (sc_pos n 1)
    hc.norm (fun x => by
      have h₁ := hk T t x
      rw [norm_iteratedFDeriv_one,Nat.cast_one,sub_eq_add_neg,add_comm,← sc_mul,
        ← mul_assoc] at h₁
      simpa only [norm_norm] using h₁)
  rw [eLpNorm_norm _ hm] at hb
  exact ⟨(memLp_norm_iff hm).1 ha,hb.trans_eq (mul_right_comm _ _ _)⟩

/-- The unscaled gradient agrees with the termwise velocity moment
gradients before focusing. -/
theorem Represents.derivative_sum (h : Represents S d T N H) (ht : t < T) (x : Vel) :
    HasSum (fun j => fderiv ℝ (term S d T t (N+j)) x) (fderiv ℝ (rho H t) x) := by
  have hn := h.normal t ht
  have hf := hn.hasFDerivAt x
  rw [show (fun y => ∑' j, term S d T t (N+j) y) = rho H t from
    funext fun y => (h.sum t ht y).tsum_eq] at hf
  rw [hf.fderiv]
  exact (hn.derivative.summable x).hasSum

/-- The full gradient is uniformly bounded in $L^3$ by a geometric tail,
vanishing as the first retained index tends to infinity. -/
theorem SpatialBounds.global (h : SpatialBounds S d) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop, ∀ {T H}, Represents S d T N H → ∀ t < T,
      MemLp (fderiv ℝ (rho H t)) 3 volume ∧
      (eLpNorm (fderiv ℝ (rho H t)) 3 volume).toReal ≤ C * sc N (-d) := by
  obtain ⟨C,hC,hb⟩ := h.derivative_bound
  obtain ⟨M,hM⟩ := eventually_atTop.1 hb
  have hs := summable_sc (neg_lt_zero.mpr hd)
  have hp : 0 ≤ ∑' j, sc j (-d) := tsum_nonneg (fun j : ℕ => sc_nonneg j (-d))
  refine ⟨C * (∑' j, sc j (-d)),mul_nonneg hC hp,?_⟩
  filter_upwards [eventually_ge_atTop M] with N hN T H hρ t ht
  let f (j : ℕ) := fderiv ℝ (term S d T t (N+j))
  let a := fun j => (eLpNorm (f j) 3 volume).toReal
  have ha (j : ℕ) : a j ≤ C * sc N (-d) * sc j (-d) := by
    rw [mul_assoc,← sc_add]
    exact (hM (N+j) (hN.trans (Nat.le_add_right N j)) T t).2
  have hs' := hs.mul_left (C * sc N (-d))
  have hsm : Summable a := hs'.of_norm_bounded (fun j => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ a j from ENNReal.toReal_nonneg)]
    exact ha j)
  obtain ⟨hm,hu⟩ := series_bound (f := f)
    ((hρ.smooth ht).continuous_fderiv (by simp))
    (fun j => (hM _ (hN.trans (Nat.le_add_right N j)) T t).1)
    (hρ.derivative_sum ht) hsm
  refine ⟨hm, (hu.trans (hsm.tsum_le_tsum ha hs')).trans_eq ?_⟩
  rw [tsum_mul_left,mul_right_comm]

end Density

end BoltzmannBlowup.Fluid.GaussianPulse
