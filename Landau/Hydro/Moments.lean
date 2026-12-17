module

public import Landau.Hydro.Fields
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Ring

/-!
# Convergence of velocity moments

Section 4.2, equation (1.4) (`eq:hydro`). A single integrable majorant
for the density weighted by `1 + ‖v‖²` handles all three raw moments.
`FiniteVelocityMoments.centered` justifies centring at the bulk velocity.
`Hydro.tendsto_fields` then gives convergence of the three fields when
the limiting mass density is nonzero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace Landau

namespace Hydro

/-- The mass integrand costs at most the velocity weight. -/
theorem mass_le {z : Vel} {x G : ℝ} (h : (1 + ‖z‖ ^ 2) * |x| ≤ G) : ‖x‖ ≤ G := by
  rw [Real.norm_eq_abs]
  exact (le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans h

/-- The momentum integrand costs at most the velocity weight. -/
theorem momentum_le {z : Vel} {x G : ℝ} (h : (1 + ‖z‖ ^ 2) * |x| ≤ G) :
    ‖x • z‖ ≤ G := by
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖z‖ - 1)] :
    ‖z‖ ≤ 1 + ‖z‖ ^ 2) (abs_nonneg _)).trans h

/-- The energy integrand costs at most the velocity weight. -/
theorem energy_le {z : Vel} {x G : ℝ} (h : (1 + ‖z‖ ^ 2) * |x| ≤ G) :
    ‖‖z‖ ^ 2 * x‖ ≤ G := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (abs_nonneg _)).trans h

/-- Pointwise expansion of the kinetic energy centred at a prescribed velocity. -/
theorem centered_identity (g : Vel → ℝ) (u : Vel) :
    (fun v => ‖v - u‖ ^ 2 * g v) =
      (fun v => ‖v‖ ^ 2 * g v - 2 * ⟪u, g v • v⟫ + ‖u‖ ^ 2 * g v) := by
  funext v
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm v u]
  ring

end Hydro

namespace FiniteVelocityMoments

/-- An integrable majorant for the density weighted by one plus
squared velocity suffices for the three moments. -/
theorem of_majorant {g G : Vel → ℝ} (hg : Measurable g) (hG : Integrable G)
    (h : ∀ᵐ z, (1 + ‖z‖ ^ 2) * |g z| ≤ G z) : FiniteVelocityMoments g :=
  ⟨hG.mono' hg.aestronglyMeasurable (h.mono fun _ hx => Hydro.mass_le hx),
    hG.mono' (hg.smul measurable_id).aestronglyMeasurable (h.mono fun _ hx => Hydro.momentum_le hx),
    hG.mono' (((measurable_id.norm.pow_const 2).mul hg).aestronglyMeasurable)
      (h.mono fun _ hx => Hydro.energy_le hx)⟩

/-- Absolute convergence of the centred thermal energy at any velocity. -/
theorem centered {g : Vel → ℝ} (h : FiniteVelocityMoments g) (u : Vel) :
    Integrable (fun v => ‖v - u‖ ^ 2 * g v) := by
  rw [Hydro.centered_identity]
  exact (h.energy.sub ((h.momentum.const_inner (𝕜 := ℝ) u).const_mul 2)).add
    (h.mass.const_mul (‖u‖ ^ 2))

/-- Expansion of the temperature in terms of absolutely convergent raw moments. -/
theorem theta_eq {g : Vel → ℝ} (h : FiniteVelocityMoments g) :
    theta g = (3 * rho g)⁻¹ *
      (secondMoment g - 2 * ⟪bulk g, Landau.momentum g⟫ + ‖bulk g‖ ^ 2 * rho g) := by
  have hi := (h.momentum.const_inner (𝕜 := ℝ) (bulk g)).const_mul 2
  have hs : Integrable (fun v => ‖v‖ ^ 2 * g v - 2 * ⟪bulk g, g v • v⟫) := h.energy.sub hi
  rw [theta, Hydro.centered_identity, integral_add hs (h.mass.const_mul _),
    integral_sub h.energy hi, integral_const_mul, integral_inner h.momentum,
    integral_const_mul]
  rfl

end FiniteVelocityMoments

namespace Hydro

/-- Simultaneous convergence of density, bulk velocity and temperature
from a common majorant and almost everywhere convergence. -/
theorem tendsto_fields {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {g : ι → Vel → ℝ} {g₀ G : Vel → ℝ}
    (hg : ∀ᶠ i in l, Measurable (g i))
    (hG : Integrable G)
    (hbound : ∀ᶠ i in l, ∀ᵐ z, (1 + ‖z‖ ^ 2) * |g i z| ≤ G z)
    (hlim : ∀ᵐ z, Tendsto (fun i => g i z) l (𝓝 (g₀ z)))
    (h₀ : FiniteVelocityMoments g₀) (hρ : rho g₀ ≠ 0) :
    Tendsto (fun i => (rho (g i), bulk (g i), theta (g i))) l
      (𝓝 (rho g₀, bulk g₀, theta g₀)) := by
  have hmass : Tendsto (fun i => rho (g i)) l (𝓝 (rho g₀)) :=
    tendsto_integral_filter_of_dominated_convergence G
      (hg.mono fun _ hi => hi.aestronglyMeasurable)
      (hbound.mono fun _ hi => hi.mono fun _ hz => mass_le hz) hG hlim
  have hmom : Tendsto (fun i => momentum (g i)) l (𝓝 (momentum g₀)) :=
    tendsto_integral_filter_of_dominated_convergence (F := fun i z => g i z • z) G
      (hg.mono fun _ hi => (hi.smul measurable_id).aestronglyMeasurable)
      (hbound.mono fun _ hi => hi.mono fun _ hz => momentum_le hz) hG
      (hlim.mono fun _ hz => hz.smul tendsto_const_nhds)
  have henergy : Tendsto (fun i => secondMoment (g i)) l (𝓝 (secondMoment g₀)) :=
    tendsto_integral_filter_of_dominated_convergence (F := fun i z => ‖z‖ ^ 2 * g i z) G
      (hg.mono fun _ hi => ((measurable_id.norm.pow_const 2).mul hi).aestronglyMeasurable)
      (hbound.mono fun _ hi => hi.mono fun _ hz => energy_le hz) hG
      (hlim.mono fun _ hz => tendsto_const_nhds.mul hz)
  have hb : Tendsto (fun i => bulk (g i)) l (𝓝 (bulk g₀)) := (hmass.inv₀ hρ).smul hmom
  refine hmass.prodMk_nhds (hb.prodMk_nhds ?_)
  rw [h₀.theta_eq]
  refine (((hmass.const_mul 3).inv₀ (mul_ne_zero (by norm_num) hρ)).mul
    ((henergy.sub ((hb.inner (𝕜 := ℝ) hmom).const_mul 2)).add
      ((hb.norm.pow 2).mul hmass))).congr' ?_
  filter_upwards [hg, hbound] with i hi hbi
  exact (FiniteVelocityMoments.of_majorant hi hG hbi).theta_eq.symm

end Hydro
end Landau
