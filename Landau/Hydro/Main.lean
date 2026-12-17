module

public import Landau.Hydro.Signs
public import Landau.Hydro.Slab

/-!
# Focusing of the hydrodynamic fields

Section 4.2, Theorem 1 (`theo:main`), equation (1.4) (`eq:hydro`).
`hydro_limit` derives this entire conclusion from the relative profile
estimate (1.3), positivity of ε and measurability in velocity. In
particular the argument also applies to the free profile itself. The
unnormalised density and temperature diverge along every scaled ray.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace

namespace Landau

/-- Equation (1.4), including existence of the velocity moments and the
strict signs of the limiting density, temperature and radial bulk velocity. -/
theorem hydro_limit {ε C : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    (hm : ∀ t ∈ Ico (0 : ℝ) 1, ∀ x, Measurable (f t x)) : HydroLimit ε f := by
  refine ⟨fun t ht x => Hydro.finite_moments hε hf ht (hm t ht x), fun b =>
    ⟨H_moments b, ?_, rho_H_pos b, theta_H_pos b, fun hb => inner_bulk_H_neg hb⟩⟩
  have hmeas : ∀ᶠ t in 𝓝[<] (1 : ℝ), Measurable (Hydro.rescaled ε f b t) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    exact ((hm t ht (ell (1 - t) • b)).comp
      (measurable_id.const_smul (M (1 - t)))).const_mul (Hydro.factor ε (M (1 - t)))
  have hbound : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ᵐ z,
      (1 + ‖z‖ ^ 2) * |Hydro.rescaled ε f b t z| ≤ (1 + |C| * ε) * Hydro.majorant b z := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    exact (Hydro.ae_ne 0).mono fun _ hz => Hydro.rescaled_bound hε hf ht b hz
  have hlim := Hydro.tendsto_fields hmeas ((Hydro.integrable_majorant b).const_mul _)
    hbound ((Hydro.ae_ne 0).mono fun _ hz => Hydro.tendsto_rescaled hε hf b hz)
    (H_moments b) (rho_H_pos b).ne'
  exact hlim.congr' (.of_forall fun t => Hydro.fields_rescaled hε f b t)

/-- The free transport itself is an instance of the full hydrodynamic limit. -/
theorem hydro_limit_free {ε : ℝ} (hε : 0 < ε) : HydroLimit ε (free ε) := by
  apply hydro_limit (C := 0) hε
  · intro t _ x v
    rw [div_self (free_pos hε t x v).ne', sub_self, abs_zero, zero_mul, zero_mul]
  intro t _ x
  have hc : Continuous (fun v : Vel => (x + (1 - t) • v, v)) := by fun_prop
  exact (continuous_P.comp hc).measurable.const_mul ε

/-- Even with the logarithmic correction the normalising density diverges. -/
theorem tendsto_density_scale {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ => ε * M (1 - t) * L (M (1 - t)) ^ (-(3 / 4 : ℝ)))
      (𝓝[<] 1) atTop := by
  have hL1 := L_pos zero_le_one
  have hL := tendsto_L.comp tendsto_M_one
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hL
  refine tendsto_atTop_mono' _ ?_ ((hpow.atTop_div_const hL1).const_mul_atTop hε)
  filter_upwards [tendsto_M_one.eventually_ge_atTop 1] with t ht
  let m := M (1 - t)
  have hm : 0 < m := M_pos _
  have hl : L m / L 1 ≤ m := by
    rw [div_le_iff₀ hL1]
    simpa only [mul_one] using L_mul_upper zero_le_one ht
  change ε * (L m ^ (1 / 4 : ℝ) / L 1) ≤ ε * m * L m ^ (-(3 / 4 : ℝ))
  rw [show (1 / 4 : ℝ) = 1 + -(3 / 4) by norm_num, Real.rpow_add (L_pos hm.le), Real.rpow_one,
    mul_div_right_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hε.le)
    (Real.rpow_nonneg (L_pos hm.le).le _)

/-- The physical density diverges along the shrinking ray indexed by b. -/
theorem HydroLimit.rho_atTop {ε : ℝ} {f : Gas} (hf : HydroLimit ε f) (hε : 0 < ε) (b : Vel) :
    Tendsto (fun t => rho (f t (ell (1 - t) • b))) (𝓝[<] (1 : ℝ)) atTop := by
  have h := (hf.2 b).2.1.fst_nhds.pos_mul_atTop (rho_H_pos b) (tendsto_density_scale hε)
  refine h.congr' (.of_forall fun t => ?_)
  have hm := M_pos (1 - t)
  have hL := L_pos hm.le
  exact div_mul_cancel₀ _ (by positivity)

/-- The physical temperature diverges along every such ray. -/
theorem HydroLimit.theta_atTop {ε : ℝ} {f : Gas} (hf : HydroLimit ε f) (b : Vel) :
    Tendsto (fun t => theta (f t (ell (1 - t) • b))) (𝓝[<] (1 : ℝ)) atTop := by
  have hM : Tendsto (fun t : ℝ => M (1 - t) ^ 2) (𝓝[<] 1) atTop := by
    simpa only [sq] using tendsto_M_one.atTop_mul_atTop₀ tendsto_M_one
  have h := (hf.2 b).2.1.snd_nhds.snd_nhds.pos_mul_atTop (theta_H_pos b) hM
  exact h.congr' (.of_forall fun t => div_mul_cancel₀ _ (pow_ne_zero 2 (M_pos (1 - t)).ne'))

/-- The inward velocity component diverges along a noncentral scaled ray. -/
theorem HydroLimit.inner_bulk_atBot {ε : ℝ} {f : Gas} (hf : HydroLimit ε f)
    {b : Vel} (hb : b ≠ 0) :
    Tendsto (fun t => ⟪b, bulk (f t (ell (1 - t) • b))⟫) (𝓝[<] (1 : ℝ)) atBot := by
  have h := ((tendsto_const_nhds (x := b)).inner (𝕜 := ℝ)
    (hf.2 b).2.1.snd_nhds.fst_nhds).neg_mul_atTop (inner_bulk_H_neg hb) tendsto_M_one
  refine h.congr' (.of_forall fun t => ?_)
  dsimp
  rw [real_inner_smul_right, mul_comm _ (M (1 - t)), mul_inv_cancel_left₀ (M_pos _).ne']

end Landau
