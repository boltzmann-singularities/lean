module

public import BoltzmannBlowup.Fluid.LerayFlight.Generator

/-!
# Observations against acoustic profiles

The spatial pairing is linear in the radial profile. The time
cancellation from Remark 4 (`sec:conclude`) becomes orthogonality of
the observations associated with a profile and its radial derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Energy

variable {e : ℕ → ℝ} {p : ℕ → Scalar} {u : ℕ → Field} {a b k U t : ℝ}
  {g f : ℝ → ℝ}

/-- Scalar observation against the radial wave pair. -/
def observe (k : ℝ) (y : Vel) (P : Scalar) (V : Field) (g : ℝ → ℝ) (t : ℝ) :=
  pairing P V t (scalarWave k y g) (vectorWave y g)

/-- Temporal square integral of the wave observation. -/
def observation (U k : ℝ) (y : Vel) (P : Scalar) (V : Field) (g : ℝ → ℝ) :=
  ∫ t in Icc 0 U, observe k y P V g t ^ 2

/-- Pull a common scalar out of both spatial tests. -/
theorem pairing_scale (P : Scalar) (V : Field) (t : ℝ) (φ : Potential) (W : Probe) (k : ℝ) :
    pairing P V t (k • φ) (k • W) = k * pairing P V t φ W := by
  simp only [pairing,Pi.smul_apply,smul_eq_mul,mul_left_comm _ k,integral_const_mul,
    mul_add,Finset.mul_sum]

private theorem scalar_add {φ ψ : Potential} {v : Potential} {C : ℝ} (hv : SquareBound volume v C)
    (hφ : Good φ) (hψ : Good ψ) (d : ℝ) :
    (∫ x, v x * (φ x + d * ψ x)) = (∫ x, v x * φ x) + d * ∫ x, v x * ψ x := by
  simp only [mul_add,mul_left_comm _ d,integral_add (hφ.mul_int hv) ((hψ.mul_int hv).const_mul d),
    integral_const_mul]

/-- Pull out a scalar multiple of a second profile added to the first. -/
theorem Acoustic.observe_add (h : Acoustic e p u) (hf : Annular a b f)
    (hg : Annular a b g) (k : ℝ) (y : Vel) (n : ℕ) (ht : 0 ≤ t) (d : ℝ) :
    observe k y (p n) (u n) (fun r => f r + d * g r) t =
      observe k y (p n) (u n) f t + d * observe k y (p n) (u n) g t := by
  have hd (r : ℝ) : deriv (fun s => f s + d * g s) r = deriv f r + d * deriv g r :=
    ((hf.smooth.differentiable (by simp) r).hasDerivAt.fun_add
      ((hg.smooth.differentiable (by simp) r).hasDerivAt.const_mul d)).deriv
  have hφ : scalarWave k y (fun s => f s + d * g s) =
      fun x => scalarWave k y f x + d * scalarWave k y g x := by
    ext x
    simp only [scalarWave,Pi.smul_apply,smul_eq_mul,hd]
    ring
  have hw : vectorWave y (fun s => f s + d * g s) =
      fun i x => vectorWave y f i x + d * vectorWave y g i x := by
    ext i x
    simp only [vectorWave,radialCoefficient,hd]
    ring
  obtain ⟨_,_,hc⟩ := h.energy
  obtain ⟨hp,hu⟩ := hc n t ht
  have h₁ := scalar_add hp (hf.scalar k y) (hg.scalar k y) d
  have h₂ (i : Fin 3) := scalar_add (hu i) (hf.vector y i) (hg.vector y i) d
  simp only [observe,pairing,hφ,hw,h₁,h₂,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

/-- Square integrability of each observed time trace. -/
theorem Acoustic.observe_sq (h : Acoustic e p u) (hU : 0 ≤ U) (hg : Annular a b g)
    (k : ℝ) (y : Vel) (n : ℕ) :
    IntegrableOn (fun t => observe k y (p n) (u n) g t ^ 2) (Icc 0 U) :=
  h.pairing_sq hU (hg.scalar k y) (hg.vector y) n

/-- Time integrability for products of two observed traces. -/
theorem Acoustic.observe_product (h : Acoustic e p u) (hU : 0 ≤ U)
    (hf : Annular a b f) (hg : Annular a b g) (k : ℝ) (y : Vel) (n : ℕ) :
    IntegrableOn (fun t => observe k y (p n) (u n) f t * observe k y (p n) (u n) g t)
      (Icc 0 U) :=
  h.pairing_product hU (hf.scalar k y) (hf.vector y) (hg.scalar k y) (hg.vector y) n

/-- Orthogonality in the limit of the time integral of the two
observations against a profile and its derivative. -/
theorem Acoustic.radial_cancellation (h : Acoustic e p u) (hU : 0 < U)
    (hg : Annular a b g) (hk : k^2 = 5/3) (y : Vel) :
    Tendsto (fun n => ∫ t in Icc 0 U,
      observe k y (p n) (u n) g t * observe k y (p n) (u n) (deriv g) t) atTop (𝓝 0) := by
  have hc := h.cancellation hU (hg.scalar k y) (hg.vector y)
  simp only [hg.divergence_eq hk,hg.drive_eq hk,pairing_scale,mul_left_comm _ k,
    integral_const_mul] at hc
  simpa only [mul_div_cancel_left₀ _ (sound_nonzero hk),zero_div,observe] using hc.div_const k


end BoltzmannBlowup.Fluid.LerayFlight
