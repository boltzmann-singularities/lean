module

public import BoltzmannBlowup.Fluid.GaussianPulse.Error
public import BoltzmannBlowup.Fluid.Pulse.CurrentLimit

/-!
# The rescaled norm of the Gaussian current series

For (3.5) (`eq:free`), the current and its derivative are limits of
partial sums, whereas the time partition is locally finite.
Fatou's lemma transfers the estimates to the full current.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

/-- Control in the current space from convergence of the values and
Jacobians and weighted estimates on the individual error terms. -/
theorem error_limit {v : ℕ → Vel → Vel} {g u : Vel → Vel} {r f : ℕ → ℝ} {a w C : ℝ}
    (hw : 0 < w) (hc : ContDiff ℝ ∞ g)
    (hv : ∀ x, HasSum (fun k => v k x) (g x))
    (hd : ∀ x, HasSum (fun k => fderiv ℝ (v k) x) (fderiv ℝ g x))
    (hp : ∀ k, MemX (r k • u))
    (hf : ∀ k, MemX (v k - r k • u) ∧ w * xNorm (v k - r k • u) ≤ f k)
    (hb : ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, f k ≤ C)
    (ha : ∀ᶠ J in atTop, ∑ k ∈ Finset.range J, r k = a) :
    MemX g ∧ MemX (g - a • u) ∧ w * xNorm (g - a • u) ≤ 4*C := by
  have hu : MemX (a • u) := by
    obtain ⟨J,hJ⟩ := ha.exists
    rw [← hJ,Finset.sum_smul]
    exact (xNorm_partial (fun k => r k • u) hp J).1
  have hm (k : ℕ) : MemX (v k) := by
    simpa only [sub_add_cancel] using (hf k).1.add (hp k)
  let V (J : ℕ) := ∑ k ∈ Finset.range J, v k
  have hm' (J : ℕ) : MemX (V J) := (xNorm_partial v hm J).1
  have ht (x : Vel) : Tendsto (fun J => (V J - a • u) x) atTop (𝓝 ((g - a • u) x)) := by
    simpa only [V,Finset.sum_apply,Pi.sub_apply] using
      (hv x).tendsto_sum_nat.sub (tendsto_const_nhds (x := (a • u) x))
  have hd' (x : Vel) : Tendsto (fun J => fderiv ℝ (V J - a • u) x) atTop
      (𝓝 (fderiv ℝ (g - a • u) x)) := by
    have hdu := (hu.1.differentiable (by simp)) x
    rw [fderiv_sub ((hc.differentiable (by simp)) x) hdu]
    refine ((hd x).tendsto_sum_nat.sub tendsto_const_nhds).congr' ?_
    filter_upwards with J
    rw [fderiv_sub (((hm' J).1.differentiable (by simp)) x) hdu]
    unfold V
    rw [fderiv_sum (fun k _ => ((hm k).1.differentiable (by simp)) x)]
  have hs : ∀ᶠ J in atTop, xNorm (V J - a • u) ≤ C / w := by
    filter_upwards [hb,ha] with J hJ hJ'
    have h := (xNorm_partial (fun k => v k - r k • u) (fun k => (hf k).1) J).2
    rw [Finset.sum_sub_distrib,← Finset.sum_smul,hJ'] at h
    refine h.trans ?_
    rw [le_div_iff₀ hw,mul_comm,Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ => (hf k).2).trans hJ
  obtain ⟨hdiff,hlim⟩ := xNorm_closed (f := fun J => V J - a • u) (g := g - a • u)
    (fun J => (hm' J).sub hu) (hc.sub hu.1) ht hd' hs
  rw [← mul_div_assoc,le_div_iff₀ hw,mul_comm] at hlim
  exact ⟨by simpa only [sub_add_cancel] using hdiff.add hu,hdiff,hlim⟩

end BoltzmannBlowup.Fluid.GaussianPulse
