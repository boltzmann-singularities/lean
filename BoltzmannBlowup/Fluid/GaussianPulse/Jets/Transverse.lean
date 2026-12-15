module

public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Bound

/-!
# Derivatives of the transverse factor

For `eq:data` (3.6) it suffices to control derivatives after the
local increment. Divide the new algebraic denominator by its value
at the base point. In the resulting quadratic expansion the unbounded
initial position occurs only in the bounded parameters of `geometry`
and in $v/(1+|v|^2)$ for the transverse vector $v$.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse.Jets

open Pulse Lift

/-- Recover a negative power from the normalised denominator. -/
theorem factor_identity {a b c x : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : x = c * b / a) (hi : inverse12 x = (x^12)⁻¹) :
    (b^12)⁻¹ = (a^12)⁻¹ * (c^12 * inverse12 x) := by
  rw [hi,hx,div_pow,mul_pow]
  field_simp

/-- The transverse factor of the original algebraic weight. -/
def radialWeight (p : Phase) : ℝ := ((1 + ‖transverse p.2 p.1‖^2)^12)⁻¹

/-- Bounded coefficients of the normalised transverse denominator. -/
def radialData (v : Vel) : ℝ × Vel := ((1+‖v‖^2)⁻¹,(1+‖v‖^2)⁻¹ • v)

/-- The coefficients stay bounded even for large positions. -/
theorem radialData_le (v : Vel) : ‖radialData v‖ ≤ 4 := by
  rw [radialData,Prod.norm_def,Real.norm_of_nonneg (by positivity),
    norm_smul_of_nonneg (by positivity)]
  apply max_le
  · exact (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))).trans (by norm_num)
  · rw [inv_mul_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖v‖-1)]

/-- Normalised transverse denominator in compact coordinates. -/
def radialDen (g : Geometry) (a : ℝ × Vel) (q : Phase) : ℝ :=
  1 - a.1 + a.1 * ((‖direction g q‖^2)^2 + ‖across g q‖^2) +
    2 * ⟪a.2,across g q⟫

/-- Smooth local model of the ratio of transverse weights. -/
def radialModel (x : (Geometry × (ℝ × Vel)) × Phase) : ℝ :=
  ((‖direction x.1.1 x.2‖^2)^2)^12 * inverse12 (radialDen x.1.1 x.1.2 x.2)

/-- Joint smoothness of the varying direction. -/
theorem direction_smooth : ContDiff ℝ ∞ (Function.uncurry direction) := by
  unfold Function.uncurry direction
  fun_prop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_smul {a : E → ℝ} {u : E → Vel}
    (ha : ContDiff ℝ ∞ a) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (fun x => a x • u x) := ha.smul hu

private theorem first_smooth {u b v c : E → Vel}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v) (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun x => (⟪u x,b x⟫ + ⟪b x,v x⟫) • c x - ⟪c x,u x⟫ • b x) :=
  (smooth_smul ((hu.inner ℝ hb).add (hb.inner ℝ hv)) hc).sub (smooth_smul (hc.inner ℝ hu) hb)

private theorem second_smooth {u b v c a : E → Vel} {r : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v) (hc : ContDiff ℝ ∞ c)
    (ha : ContDiff ℝ ∞ a) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (fun x => (⟪u x,b x⟫ + ⟪b x,v x⟫) • c x - ⟪c x,u x⟫ • b x -
      ⟪c x,b x⟫ • v x + r x • wedge (v x) (a x)) := by
  have hw : ContDiff ℝ ∞ (fun x => wedge (v x) (a x)) := by
    unfold wedge
    exact (smooth_smul (hv.inner ℝ hv) ha).sub (smooth_smul (ha.inner ℝ hv) hv)
  exact ((first_smooth hu hb hv hc).sub (smooth_smul (hc.inner ℝ hb) hv)).add (smooth_smul hr hw)

/-- Joint smoothness of the polynomial transverse increment. -/
theorem across_smooth {g : E → Geometry} {q : E → Phase}
    (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun x => across (g x) (q x)) := by
  have hd : ContDiff ℝ ∞ (fun x => direction (g x) (q x)) := direction_smooth.comp (hg.prodMk hq)
  exact second_smooth hg.fst.fst hq.snd hd hg.fst.snd hq.fst hg.snd.snd

private theorem radial_smooth {g : E → Geometry} {a : E → ℝ × Vel} {q : E → Phase}
    (hg : ContDiff ℝ ∞ g) (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun x => radialModel ((g x,a x),q x)) := by
  have hd : ContDiff ℝ ∞ (fun x => ‖direction (g x) (q x)‖^2) :=
    (direction_smooth.comp (hg.prodMk hq)).norm_sq ℝ
  have ht := across_smooth hg hq
  have hc : ContDiff ℝ ∞ (fun x => radialDen (g x) (a x) (q x)) :=
    ((contDiff_const.sub ha.fst).add (ha.fst.mul ((hd.pow 2).add (ht.norm_sq ℝ)))).add
      (contDiff_const.mul (ha.snd.inner ℝ ht))
  exact ((hd.pow 2).pow 12).mul (inverse12_smooth.comp hc)

/-- Smoothness in all the transverse model parameters. -/
theorem radialModel_smooth : ContDiff ℝ ∞ radialModel :=
  radial_smooth contDiff_fst.fst contDiff_fst.snd contDiff_snd

private theorem radial_expansion (g : Geometry) (q : Phase) (v : Vel) :
    radialDen g (radialData v) q =
      ((‖direction g q‖^2)^2 + ‖v + across g q‖^2) / (1+‖v‖^2) := by
  rw [radialDen,radialData,norm_add_sq_real,real_inner_smul_left]
  field_simp
  ring

variable {n : ℕ} {p : Phase}

private theorem radial_eq (h : speed n/2 ≤ ‖p.2‖) (q : Phase) :
    radialDen (geometry n p) (radialData (transverse p.2 p.1)) q =
      (‖shifted n p q‖^2)^2 *
        (1+‖transverse (vary n p q).2 (vary n p q).1‖^2) / (1+‖transverse p.2 p.1‖^2) := by
  have hw : ‖wedge (shifted n p q) (vary n p q).1‖ =
      ‖shifted n p q‖^2 * ‖transverse (vary n p q).2 (vary n p q).1‖ := by
    rw [norm_wedge,shifted_eq,transverse_smul (inv_pos.mpr (velocity_ne h))]
  have he := across_eq n p q
  rw [wedge_unit h] at he
  rw [radial_expansion,← he,hw,mul_pow]
  change ((‖shifted n p q‖^2)^2 + _) / _ = _
  ring

/-- Uniform transverse derivative estimates with the entire original
weight left on the right of the inequality. -/
theorem radial_bound (m : ℕ) :
    ∃ C > (0:ℝ), ∀ n : ℕ, ∀ p : Phase, speed n / 2 ≤ ‖p.2‖ →
      Bound m (radialWeight ∘ vary n p) (C * radialWeight p) := by
  obtain ⟨C,hC,hc⟩ := Bound.model radialModel_smooth m
  refine ⟨C,hC,fun n p h => ?_⟩
  let g := geometry n p
  let u := radialData (transverse p.2 p.1)
  have hd : Continuous (radialDen g u) := by
    unfold radialDen across wedge direction
    fun_prop
  have h0 : radialDen g u 0 = 1 := by
    rw [radial_eq h]
    simp only [shifted,Prod.snd_zero,smul_zero,add_zero,unit_norm h,one_pow,one_mul,
      vary,map_zero]
    exact div_self (by positivity)
  refine hc (g,u) (by rw [Prod.norm_def]; exact max_le (geometry_le h) (radialData_le _))
    _ _ (by unfold radialWeight; positivity) ?_
  filter_upwards [inverse12_eventually hd h0,shifted_ne h] with q hi hq
  exact factor_identity (by positivity) (by positivity) (pow_pos (pow_pos hq 2) 2) (radial_eq h q) hi

end BoltzmannBlowup.Fluid.GaussianPulse.Jets
