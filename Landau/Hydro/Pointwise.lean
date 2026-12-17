module

public import Landau.Hydro.Profile
public import Landau.Hydro.Ratios
public import Landau.Hydro.Scaling

/-!
# Pointwise rescaling at the focal length

Section 4.2, equation (1.4) (`eq:hydro`). The relative error in (1.3)
vanishes at every nonzero rescaled velocity. `Hydro.rescaled_eq`
separates this error from the three profile factors, and
`Hydro.tendsto_rescaled` proves their joint limit.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau

namespace ProfileBound

/-- At velocities going to infinity the comparison is asymptotically exact,
independently of how the spatial location varies. -/
theorem tendsto_ratio {ε C : ℝ} {f : Gas} (hf : ProfileBound ε C f)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ} (ht : ∀ᶠ i in l, t i ∈ Ico (0 : ℝ) 1)
    (x : ι → Vel) {v : ι → Vel} (hv : Tendsto (fun i => ‖v i‖) l atTop) :
    Tendsto (fun i => f (t i) (x i) (v i) / free ε (t i) (x i) (v i)) l (𝓝 1) := by
  have hb := tendsto_atTop_mono (fun i => norm_le_bracket (v i)) hv
  have he := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hb).const_mul (C * ε)
  rw [mul_zero] at he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [ht] with i hi
  rw [Real.norm_eq_abs]
  exact hf (t i) hi _ _

end ProfileBound

namespace Hydro

/-- Normalised radial weight after rescaling the velocity. -/
def radial (m : ℝ) (z : Vel) : ℝ :=
  (m / bracket (m • z)) ^ 2 * (L m / L (bracket (m • z))) ^ (3 / 4 : ℝ)

/-- The radial factor is a positive multiple of B. -/
theorem radial_eq {m : ℝ} (hm : 0 < m) (z : Vel) :
    radial m z = m ^ 2 * L m ^ (3 / 4 : ℝ) * B (bracket (m • z)) := by
  rw [radial, div_pow, Real.div_rpow (L_pos hm.le).le (L_pos (bracket_pos _).le).le,
    ← mul_div_mul_comm, B, ← div_eq_mul_one_div]

/-- The normalised radial factor is strictly positive at all velocities. -/
theorem radial_pos {m : ℝ} (hm : 0 < m) (z : Vel) : 0 < radial m z := by
  rw [radial_eq hm]
  have := L_pos hm.le
  have := B_pos (bracket_pos (m • z))
  positivity

/-- Exact decomposition of the rescaled solution by the relative error. -/
theorem rescaled_eq {ε : ℝ} (hε : 0 < ε) (f : Gas) (b z : Vel) {t : ℝ} (ht : t < 1) :
    rescaled ε f b t z =
      let s := 1 - t
      let m := M s
      f t (ell s • b) (m • z) / free ε t (ell s • b) (m • z) *
        radial m z * Phi ((D (bracket (m • z)) / D m) • (b + z)) *
        Real.exp (1 - bracket (ell s • (b + z))) := by
  let s := 1 - t
  let m := M s
  have hs : 0 < s := sub_pos.mpr ht
  have hm : 0 < m := M_pos _
  have he := free_pos hε t (ell s • b) (m • z)
  have hx : ell s • b + s • (m • z) = ell s • (b + z) := by
    rw [smul_add, smul_smul]
    rfl
  have hd : D (bracket (m • z)) • (ell s • (b + z)) =
      (D (bracket (m • z)) / D m) • (b + z) := by
    rw [ell_eq_inv_D hs, smul_smul, div_eq_mul_inv]
  calc
    _ = f t (ell s • b) (m • z) / free ε t (ell s • b) (m • z) *
          (factor ε m * free ε t (ell s • b) (m • z)) := by
      change factor ε m * f t (ell s • b) (m • z) = _
      field_simp
    _ = _ := by
      have hfree : factor ε m * free ε t (ell s • b) (m • z) =
          radial m z * Phi ((D (bracket (m • z)) / D m) • (b + z)) *
            Real.exp (1 - bracket (ell s • (b + z))) := by
        rw [factor, free, P, hx, hd, radial_eq hm]
        field_simp
      rw [hfree, ← mul_assoc, ← mul_assoc]

/-- Pointwise limit of the radial factor at nonzero rescaled velocity. -/
theorem tendsto_radial {z : Vel} (hz : z ≠ 0) :
    Tendsto (fun m => radial m z) atTop (𝓝 (1 / ‖z‖ ^ 2)) := by
  have hb := (tendsto_bracket_smul_div z).inv₀ (norm_ne_zero_iff.mpr hz)
  have hl := (tendsto_L_bracket_smul_div hz).inv₀ one_ne_zero
  simp only [inv_div, inv_one] at hb hl
  simpa only [radial, Real.one_rpow, mul_one, inv_pow, one_div] using
    (hb.pow 2).mul (hl.rpow_const (p := 3 / 4) (.inl one_ne_zero))

/-- The full rescaled distribution tends pointwise to H away from the origin. -/
theorem tendsto_rescaled {ε C : ℝ} {f : Gas} (hε : 0 < ε) (hf : ProfileBound ε C f)
    (b : Vel) {z : Vel} (hz : z ≠ 0) :
    Tendsto (fun t => rescaled ε f b t z) (𝓝[<] 1) (𝓝 (H b z)) := by
  have hv : Tendsto (fun t : ℝ => ‖M (1 - t) • z‖) (𝓝[<] 1) atTop := by
    simp only [norm_smul, Real.norm_of_nonneg (M_pos _).le]
    exact tendsto_M_one.atTop_mul_const (norm_pos_iff.mpr hz)
  have he := hf.tendsto_ratio (t := id) (Ico_mem_nhdsLT zero_lt_one)
    (fun t => ell (1 - t) • b) hv
  have hr := (tendsto_radial hz).comp tendsto_M_one
  have hPhi := (continuous_Phi.tendsto _).comp
    (((tendsto_D_bracket_smul_div hz).comp tendsto_M_one).smul
      (tendsto_const_nhds (x := b + z)))
  have hExp := (Real.continuous_exp.tendsto _).comp
    (((continuous_bracket.tendsto _).comp (tendsto_ell_one.smul
      (tendsto_const_nhds (x := b + z)))).const_sub 1)
  have h := ((he.mul hr).mul hPhi).mul hExp
  rw [zero_smul, bracket_zero, sub_self, Real.exp_zero, mul_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  exact (rescaled_eq hε f b z ht).symm

end Hydro
end Landau
