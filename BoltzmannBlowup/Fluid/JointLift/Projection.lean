module

public import BoltzmannBlowup.Fluid.JointLift.Line

/-!
# The shell projection of a joint frequency mode

The derivative of the radial primitive in §3, `sec:inverse`, replaces
the transverse bump of `eq:lift`. Its central plane integral is constant.
After the line restriction it removes the spatial multiplier exactly.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set SchwartzMap Metric
open scoped ContDiff Topology Real RealInnerProductSpace FourierTransform

namespace BoltzmannBlowup.Fluid.JointLift

open Lift

variable {K : ℝ} {u g : Mode}

/-- The joint spectrum on the central slab for a velocity shell of radius K. -/
def Central (K : ℝ) (u : Mode) : Prop :=
  ∀ (ξ : ℝ) (k : Vel), u (ξ,k) ≠ 0 → 0 < ‖k‖ ∧ |ξ| ≤ K * ‖k‖

/-- Spatial frequency integrand after the time integration along a free flight. -/
def restricted (g : Mode) (s : ℝ) (y z k : Vel) :=
  wave ⟪k,y⟫ * (wave (s * ⟪k,z⟫) * g (⟪k,z⟫,k))

private theorem plane_aux (hK : 0 < K) (hu : Central K u)
    (hg : ∀ ξ k, g (ξ,k) = ‖k‖ • u (ξ,k)) (s : ℝ) (k : Vel) :
    (∫ z : Vel, cutoff (K⁻¹ • z) • (wave (s * ⟪k,z⟫) * g (⟪k,z⟫,k))) =
      K^2 • mixed (inverse u) s k := by
  by_cases hk : k = 0
  · subst k
    have hz : ∀ ξ, u (ξ,0) = 0 := by
      intro ξ
      by_contra hn
      simpa using (hu ξ 0 hn).1
    simp [hg,mixed_zero hz]
  have hp : 0 < ‖k‖ := norm_pos_iff.mpr hk
  let G := fun ξ : ℝ => wave (s*ξ) * g (ξ,k)
  have hc : Continuous G := by unfold G; fun_prop
  have hs (ξ : ℝ) (hξ : G ξ ≠ 0) : |ξ| ≤ K * ‖k‖ :=
    (hu ξ k (fun h => hξ (by simp [G,hg,h]))).2
  have he : (∫ ξ : ℝ, G ξ) = ‖k‖ • mixed (inverse u) s k := by
    rw [mixed_inverse,← integral_smul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [G,hg,mul_smul_comm]
  change (∫ z : Vel, cutoff (K⁻¹ • z) • G ⟪k,z⟫) = _
  rw [shell_projection hK hp hc hs,he,smul_smul,div_mul_cancel₀ _ hp.ne']

/-- Integration of the restricted joint spectrum over the velocity shell. -/
theorem plane (hK : 0 < K) (hu : Central K u)
    (hg : ∀ ξ k, g (ξ,k) = ‖k‖ • u (ξ,k)) (s : ℝ) (y k : Vel) :
    (∫ z : Vel, cutoff (K⁻¹ • z) • restricted g s y z k) =
      K^2 • (wave ⟪k,y⟫ * mixed (inverse u) s k) := by
  rw [← mul_smul_comm,← plane_aux hK hu hg,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [restricted,mul_smul_comm]

private theorem integrable_restricted (hK : 0 < K) (hc : HasCompactSupport g)
    (s : ℝ) (y : Vel) :
    Integrable (fun p : Phase => cutoff (K⁻¹ • p.1) • restricted g s y p.1 p.2)
      (volume.prod volume) := by
  have hf : Continuous (fun p : Phase => cutoff (K⁻¹ • p.1) • restricted g s y p.1 p.2) := by
    have h := cutoff_smooth.continuous
    unfold restricted
    fun_prop
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    ((cutoff_compact_scaled hK).isCompact.prod (hc.isCompact.image continuous_snd))
  rintro ⟨z,k⟩ hp
  refine ⟨subset_closure (Function.mem_support.mpr ?_),
    ⟨(⟪k,z⟫,k),subset_closure (Function.mem_support.mpr ?_),rfl⟩⟩
  · intro h
    exact hp (by simp [h])
  · intro h
    exact hp (by simp [restricted,h])

/-- Recovery of a complex scalar component for a general joint spectrum. -/
theorem recover (hK : 0 < K) (hu : Central K u) (hc : HasCompactSupport g)
    (hg : ∀ ξ k, g (ξ,k) = ‖k‖ • u (ξ,k)) (s : ℝ) (y : Vel) :
    (∫ z : Vel, cutoff (K⁻¹ • z) • (∫ t : ℝ, inverse g (t,y + (s-t) • z))) =
      K^2 • inverse u (s,y) := by
  have h := integral_integral_swap
    (f := fun z k : Vel => cutoff (K⁻¹ • z) • restricted g s y z k)
    (integrable_restricted hK hc s y)
  simp_rw [plane hK hu hg,integral_smul,of_mixed] at h
  refine Eq.trans ?_ h
  simp_rw [ray_integral hc]
  rfl

/-- Joint rapid decay supplies an integrable time majorant uniform in the
second variable, also after multiplying by the cost of n shear derivatives. -/
theorem time_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(ℝ × E,F)) (n : ℕ) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ t x,
      (1+‖t‖)^n * ‖iteratedFDeriv ℝ n f (t,x)‖ ≤ b t := by
  have h := one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n+2,n))
    (k := n+2) (n := n) le_rfl le_rfl f
  let C := 2 ^ (n+2) * ((Finset.Iic (n+2,n)).sup fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2) f
  have hi : Integrable (fun t : ℝ => ((1 + ‖t‖)^2)⁻¹) := by
    have hn := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by norm_num)
    simpa only [Real.rpow_neg (add_nonneg zero_le_one (norm_nonneg _)), Real.rpow_two] using hn
  refine ⟨_,hi.const_mul C,fun t x => ?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = (1+‖t‖)^(n+2) * ‖iteratedFDeriv ℝ n f (t,x)‖ := by rw [pow_add]; ring
    _ ≤ (1+‖(t,x)‖)^(n+2) * ‖iteratedFDeriv ℝ n f (t,x)‖ := by
      gcongr
      exact norm_fst_le (t,x)
    _ ≤ C := h _

/-- The time majorant at derivative order zero. -/
theorem time_envelope {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : 𝓢(ℝ × E,F)) :
    ∃ b : ℝ → ℝ, Integrable b ∧ ∀ t x, ‖f (t,x)‖ ≤ b t := by
  simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using time_bound f 0

/-- Every time integral on a free line is absolutely convergent. -/
theorem ray_integrable (g : Mode) (s : ℝ) (y z : Vel) :
    Integrable (fun t : ℝ => inverse g (t,y + (s-t) • z)) := by
  obtain ⟨_,hi,hb⟩ := time_envelope (inverse g)
  exact hi.mono' (by fun_prop) (.of_forall fun t => hb t _)

/-- Real recovery formula, including the shell prefactor for the current. -/
theorem recover_real (hK : 0 < K) (hu : Central K u) (hc : HasCompactSupport g)
    (hg : ∀ ξ k, g (ξ,k) = ‖k‖ • u (ξ,k)) (s : ℝ) (y : Vel) :
    (K⁻¹)^2 * (∫ z : Vel, cutoff (K⁻¹ • z) *
        (∫ t : ℝ, realPart (inverse g) (t,y + (s-t) • z))) =
      realPart (inverse u) (s,y) := by
  have hi : Integrable (fun z : Vel => cutoff (K⁻¹ • z) •
      (∫ t : ℝ, inverse g (t,y + (s-t) • z))) := by
    simp_rw [ray_integral hc,← integral_smul]
    exact (integrable_restricted hK hc s y).integral_prod_left
  have h := congrArg Complex.reCLM (recover hK hu hc hg s y)
  rw [← Complex.reCLM.integral_comp_comm hi,map_smul,smul_eq_mul] at h
  simp_rw [map_smul,smul_eq_mul,← Complex.reCLM.integral_comp_comm
    (ray_integrable g s y _),Complex.reCLM_apply] at h
  simp only [realPart_apply]
  rw [h]
  field_simp

end BoltzmannBlowup.Fluid.JointLift
