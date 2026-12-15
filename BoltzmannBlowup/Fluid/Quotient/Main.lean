module

public import BoltzmannBlowup.Fluid.Quotient.Gradient

/-!
# Matching of the intrinsic velocity

This proves the quotient assertion in `th:main` (iv). In scaled
coordinates the difference from the prescribed profile is the
current error plus the current multiplied by the reciprocal density
correction. Both vanish in local H¹ by `eq:match` and `eq:rho`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Velocity

variable {ε T : ℝ} {u : Field} {H F : Gas}

private theorem scaled_bulk (ε T : ℝ) (F : Gas) (u : Field) (t : ℝ) :
    rescale (ell T t) (bulk ε F t - u t) =
      correction (density T F) t • rescale (ell T t) (current ε F t) +
        rescale (ell T t) (current ε F t - u t) := by
  funext x
  simp only [rescale, Pi.sub_apply, Pi.add_apply, Pi.smul_apply', correction, density, bulk]
  rw [smul_sub, smul_sub, sub_smul, one_smul, smul_comm (ell T t)]
  abel

/-- A reciprocal density correction vanishing in the two required
topologies preserves the current limit in local H¹. -/
theorem intrinsic_limit (hT : 0 < T) (hu : Profile T u) (hc : Current.Output ε T u H F)
    (hg : ScalarError T (correction (density T F))) :
    LocalH1 T (fun t => rescale (ell T t) (bulk ε F t - u t)) := by
  obtain ⟨D, hD, hd⟩ := hu.asymptotic_bound hT hc.mem hc.matching
  have hs (t : ℝ) (ht : t ∈ Ico 0 T) : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have h₁ := hg.multiply (u := fun t => rescale (ell T t) (current ε F t)) hT
    (fun t ht => (hc.mem t ht).rescale (hs t ht)) hD hd
  have h₂ := localH1_of_x (u := fun t => rescale (ell T t) (current ε F t - u t)) hT
    (fun t ht => ((hc.mem t ht).sub (hu.mem t ht)).rescale (hs t ht)) hc.matching
  simp_rw [scaled_bulk]
  exact localH1_add hT h₁ h₂

end BoltzmannBlowup.Fluid.Velocity

namespace BoltzmannBlowup.Fluid

open Velocity

/-- A smooth free density with locally vanishing rescaled gradient suffices
for the two local limits when the perturbed density is normalised. -/
theorem bulk_limit_of_free {ε T U B c δ : ℝ} {u : Field} {G H F : Gas}
    (hT : 0 < T) (hU : T ≤ U) (hu : Profile T u)
    (hs : ∀ t < T, ContDiff ℝ ∞ (rho H t))
    (hg : ∀ i : Fin 3, ∀ R : ℝ, Tendsto (fun t =>
      (eLpNorm (Pulse.rescaledDensityDerivative T H i t) 3
        (volume.restrict (Metric.ball 0 R))).toReal) (𝓝[<] T) (𝓝 0))
    (hf : Mild.Perturbation ε T U B c δ true G H F)
    (hr : Classical.Regularity ε T F) (hc : Current.Output ε T u H F)
    (hd : ContinuousOn (Function.uncurry (rho F)) (Icc 0 U ×ˢ univ))
    (h₀ : rho F T 0 = 1) :
    (∀ R > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x : Vel, ‖x‖ ≤ R →
      |rho F t (ell T t • x) - 1| ≤ η) ∧
    LocalH1 T (fun t => rescale (ell T t) (bulk ε F t - u t)) := by
  have hv := density_limit hT hU hd h₀
  refine ⟨fun R _ => hv R, intrinsic_limit hT hu hc ?_⟩
  refine reciprocal_error hT (fun t ht => density_smooth (hc.smooth t ht) T)
    ?_ (fun R _ => hv R) (fun R _ => density_gradient_of_free hT hs hg hc R)
  intro t ht x
  exact rho_pos (Current.classical_slice hr ht) (hf.positive t ⟨ht.1, ht.2.le.trans hU⟩)
    (ell T t • x)

/-- Both local limits for the bounded density alternative of Theorem 1.
The full velocity quotient is used at every pre-focusing time. -/
theorem bulk_limit {ε T U B c δ : ℝ} {u : Field} {G H F : Gas}
    (hT : 0 < T) (hU : T ≤ U) (hu : Profile T u) (hh : Pulse.Output ε T u true δ H)
    (hf : Mild.Perturbation ε T U B c δ true G H F)
    (hr : Classical.Regularity ε T F) (hc : Current.Output ε T u H F)
    (hd : ContinuousOn (Function.uncurry (rho F)) (Icc 0 U ×ˢ univ))
    (h₀ : rho F T 0 = 1) :
    (∀ R > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, ∀ x : Vel, ‖x‖ ≤ R →
      |rho F t (ell T t • x) - 1| ≤ η) ∧
    LocalH1 T (fun t => rescale (ell T t) (bulk ε F t - u t)) :=
  bulk_limit_of_free hT hU hu hh.rho_smooth (fun i R => (hh.density_gradient rfl i R).2)
    hf hr hc hd h₀

end BoltzmannBlowup.Fluid
