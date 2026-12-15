module

public import BoltzmannBlowup.Fluid.GaussianPulse.Paired.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Signed.Main
public import BoltzmannBlowup.Fluid.GaussianPulse.Transport
public import BoltzmannBlowup.Fluid.Pulse.ErrorCurrent

/-!
# Current error of one Gaussian shell

Section 3.3 (`eq:free`). The Fourier lift gives the required current
before multiplication by the Gaussian. Both the signed error and the
positive correction are small in the rescaled norm.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

variable {S : Packets} {n : ℕ} {T t ε : ℝ} {u : Field}

/-- The two errors relative to the lifted packet in (3.4). -/
theorem current_split (hε : 0 < ε) (hk : (S.P n).K₀ ≤ speed n) (T t d : ℝ) :
    let s := clock T t n
    current ε (shell ε T S d n) t =
      rescale (sc n 1) ((S.P n).U s + (flux (signedPart S n) s - (S.P n).U s) +
        flux (positivePart d n) s) := by
  intro s
  rw [← add_sub_assoc,add_sub_cancel_left]
  funext x
  rw [current_shell hε]
  simp only [rescale,Pi.add_apply,flux,profile,add_smul]
  rw [integral_add (signed_flux_integrable hk s _) (positive_flux_integrable d n s _)]

/-- Difference of the physical current and its portion of the time partition. -/
def error (ε T : ℝ) (S : Packets) (u : Field) (d t : ℝ) (n : ℕ) : Vel → Vel :=
  current ε (shell ε T S d n) t - χ (clock T t n) • u t

/-- Membership and a summable bound, using the same time majorants
as for the compactly supported construction. -/
theorem error_bound (hS : Slow S) (htrack : Tracks T u S) (hε : 0 < ε) (hT : 0 < T)
    (hu : Profile T u) {d : ℝ} (hd : -(1:ℝ)/256 ≤ d) :
    ∃ (e : ℕ → ℝ) (A B : ℝ), Tendsto e atTop (𝓝 0) ∧ 0 ≤ A ∧ 0 ≤ B ∧
      ∀ᶠ n in atTop, ∀ t < T, MemX (error ε T S u d t n) ∧
        Real.sqrt (ell T t) * xNorm (error ε T S u d t n) ≤ currentCost T e A B t n := by
  obtain ⟨e,he,h⟩ := htrack
  obtain ⟨A,hA,hc⟩ := signed_error hS (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨B,hB,hp⟩ := positive_flux_rate
  refine ⟨e,A,B,he,hA.le,hB.le,?_⟩
  filter_upwards [admissible S,eventually_scale hT,h,hc] with n hk hr ha hc' t ht
  obtain ⟨hm,hs⟩ := hc' (clock T t n)
  obtain ⟨hm',hs'⟩ := hp d hd n (clock T t n) (clock_pos ht n).le
  have hx := hm.sub ((S.P n).U_mem (clock T t n))
  obtain ⟨hm'',hv⟩ := shell_error ht hu hr ha (current_split hε hk T t d) hx hm'
  refine ⟨hm'',hv.trans (add_le_add (add_le_add_right ?_ _) hs')⟩
  rw [clock_root ht,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left hs (sc_nonneg _ _)).trans ?_
  rw [mul_left_comm,sc_mul]
  exact mul_le_mul_of_nonneg_left (sc_le _ (by norm_num [speedPower,γ])) hA.le

end BoltzmannBlowup.Fluid.GaussianPulse
