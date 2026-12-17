module

public import BoltzmannSoft.Angular.Projection
public import BoltzmannSoft.Angular.Rotation
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Uniqueness of an axially symmetric scattering law

For the change of scattering direction in §1.3, `eq:be` (1.1),
`axial_law_unique` shows that an invariant finite law on the sphere
is determined by its cosine law. We average a Fourier character over
random transverse directions. This avoids choosing a rotation as a
measurable function of the outgoing velocity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

namespace BoltzmannSoft

/-- The scattering cosine has uniform probability law on the open
interval. In particular neither pole has positive scattering measure. -/
theorem scattering_cosine_law {e : Vel} (he : ‖e‖ = 1) :
    scattering.map (fun σ : Dir => ⟪e,σ.val⟫) =
      ENNReal.ofReal (1/2) • volume.restrict (Ioo (-1 : ℝ) 1) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_map hF (by fun_prop),lintegral_scattering_inner he hF,
    lintegral_smul_measure,smul_eq_mul]

/-- On the sphere the two poles can be discarded in angular integrals. -/
theorem ae_scattering_cosine {e : Vel} (he : ‖e‖ = 1) :
    ∀ᵐ σ ∂scattering, ⟪e,σ.val⟫ ∈ Ioo (-1 : ℝ) 1 := by
  have h : ∀ᵐ x ∂scattering.map (fun σ : Dir => ⟪e,σ.val⟫), x ∈ Ioo (-1 : ℝ) 1 := by
    rw [scattering_cosine_law he]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _
  exact ae_of_ae_map (by fun_prop) h

namespace Axial

/-- Component perpendicular to the unit vector e. -/
private def transverse (e x : Vel) : Vel := x - ⟪e,x⟫ • e

/-- A unit vector perpendicular to e obtained from an independent
scattering direction. At either pole its assigned value is zero. -/
private def lateral (e : Vel) (σ : Dir) : Vel :=
  ‖transverse e σ.val‖⁻¹ • transverse e σ.val

/-- A trial frequency with prescribed longitudinal component and norm. -/
private def trial (e t : Vel) (σ : Dir) : Vel :=
  ⟪e,t⟫ • e + ‖transverse e t‖ • lateral e σ

private theorem norm_transverse {e : Vel} (he : ‖e‖ = 1) (x : Vel) :
    ‖transverse e x‖ ^ 2 = ‖x‖ ^ 2 - ⟪e,x⟫ ^ 2 := by
  rw [transverse,norm_sub_sq_real,real_inner_smul_right,real_inner_comm x,
    norm_smul,he,mul_one,Real.norm_eq_abs,sq_abs]
  ring

private theorem lateral_perp {e : Vel} (he : ‖e‖ = 1) (σ : Dir) :
    ⟪e,lateral e σ⟫ = 0 := by
  simp only [lateral,transverse,real_inner_smul_right,inner_sub_right,
    real_inner_self_eq_norm_sq,he,one_pow,mul_one,sub_self,mul_zero]

private theorem lateral_unit {e : Vel} (he : ‖e‖ = 1) :
    ∀ᵐ σ ∂scattering, ‖lateral e σ‖ = 1 := by
  filter_upwards [ae_scattering_cosine he] with σ hσ
  have h : ‖σ.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using σ.property
  have hp : 0 < ‖transverse e σ.val‖ ^ 2 := by
    rw [norm_transverse he,h]
    nlinarith only [mul_pos (sub_pos.mpr hσ.2) (sub_pos.mpr hσ.1)]
  have hn : ‖transverse e σ.val‖ ≠ 0 := fun hz => hp.ne (by rw [hz,zero_pow (by decide)])
  rw [lateral,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn]

private theorem trial_props {e : Vel} (he : ‖e‖ = 1) (t : Vel) {σ : Dir}
    (hσ : ‖lateral e σ‖ = 1) :
    ‖trial e t σ‖ = ‖t‖ ∧ ⟪e,trial e t σ⟫ = ⟪e,t⟫ := by
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [trial,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,lateral_perp he,
      norm_smul,norm_smul,hσ,he,Real.norm_eq_abs,mul_one,sq_abs,Real.norm_of_nonneg (norm_nonneg _),
      mul_one,norm_transverse he]
    ring
  · simp only [trial,inner_add_right,real_inner_smul_right,lateral_perp he,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one,mul_zero,add_zero]

private theorem trial_rotate {e : Vel} (t : Vel) (R : Vel ≃ₗᵢ[ℝ] Vel)
    (hR : R e = e) (σ : Dir) :
    trial e t (rotateDir R σ) = R (trial e t σ) := by
  have hr : transverse e (R σ.val) = R (transverse e σ.val) := by
    have ha := R.inner_map_map e σ.val
    rw [hR] at ha
    rw [transverse,transverse,map_sub,map_smul,hR,ha]
  simp only [trial,lateral,show (rotateDir R σ).val = R σ.val from rfl,hr,R.norm_map,map_add,map_smul,hR]

private theorem same_orbit {e x y : Vel} (hn : ‖x‖ = ‖y‖) (hp : ⟪e,x⟫ = ⟪e,y⟫) :
    ∃ R : Vel ≃ₗᵢ[ℝ] Vel, R e = e ∧ R x = y := by
  refine ⟨_,?_,Submodule.reflection_sub hn⟩
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,hp,sub_self]

/-- Average of the Fourier character over rotations about a fixed axis. -/
private def average (e t x : Vel) : ℂ :=
  ∫ σ, Complex.exp (⟪x,trial e t σ⟫ * Complex.I) ∂scattering

private theorem average_measurable (e t : Vel) : Measurable (average e t) := by
  have hm : Measurable (fun z : Vel × Dir => Complex.exp (⟪z.1,trial e t z.2⟫ * Complex.I)) := by
    unfold trial lateral transverse
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := scattering)).measurable

private theorem average_congr (e t : Vel) {x y : Vel}
    (hn : ‖x‖ = ‖y‖) (hp : ⟪e,x⟫ = ⟪e,y⟫) : average e t x = average e t y := by
  obtain ⟨R,hR,hy⟩ := same_orbit hn hp
  unfold average
  rw [← (rotateDir_preserving R).integral_comp (rotateDirEquiv R).measurableEmbedding
    (fun σ => Complex.exp (⟪y,trial e t σ⟫ * Complex.I))]
  simp only [trial_rotate t R hR,← hy,R.inner_map_map]

private theorem char_eq_average {μ : Measure Vel} [IsFiniteMeasure μ]
    {e : Vel} (he : ‖e‖ = 1)
    (hμ : ∀ R : Vel ≃ₗᵢ[ℝ] Vel, R e = e → MeasurePreserving R μ μ) (t : Vel) :
    charFun μ t = ∫ x, average e t x ∂μ := by
  have hi : Integrable (Function.uncurry fun (x : Vel) (σ : Dir) =>
      Complex.exp (⟪x,trial e t σ⟫ * Complex.I)) (μ.prod scattering) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ =>
      (Complex.norm_exp_ofReal_mul_I _).le)
    unfold Function.uncurry trial lateral transverse
    fun_prop
  unfold average
  rw [integral_integral_swap hi]
  symm
  apply integral_eq_const
  filter_upwards [lateral_unit he] with σ hσ
  obtain ⟨hn,hp⟩ := trial_props he t hσ
  obtain ⟨R,hR,hr⟩ := same_orbit hn.symm hp.symm
  rw [charFun_apply,← (hμ R hR).integral_comp R.toMeasurableEquiv.measurableEmbedding
    (fun x => Complex.exp (⟪x,trial e t σ⟫ * Complex.I))]
  simp only [← hr,R.inner_map_map]

/-- One representative on each latitude of the unit sphere. -/
private def latitude (e w : Vel) (c : ℝ) : Vel :=
  c • e + Real.sqrt (1 - c^2) • w

private theorem average_latitude {e : Vel} (he : ‖e‖ = 1) (t : Vel) {w : Vel}
    (hw : ‖w‖ = 1) (ho : ⟪e,w⟫ = 0) {x : Vel} (hx : ‖x‖ = 1) :
    average e t x = average e t (latitude e w ⟪e,x⟫) := by
  have hc : 0 ≤ 1 - ⟪e,x⟫ ^ 2 := by
    simpa only [norm_transverse he,hx,one_pow] using sq_nonneg ‖transverse e x‖
  apply average_congr
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [latitude,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho,
      norm_smul,norm_smul,hx,hw,he,Real.norm_eq_abs,mul_one,sq_abs,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_one,Real.sq_sqrt hc]
    ring
  · simp only [latitude,inner_add_right,real_inner_smul_right,ho,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one,mul_zero,add_zero]

end Axial

open Axial in
/-- Two finite laws supported on the unit sphere and invariant under
all isometries fixing e agree if they have the same projection onto e. -/
theorem axial_law_unique {e : Vel} (he : ‖e‖ = 1) {μ ν : Measure Vel}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ R : Vel ≃ₗᵢ[ℝ] Vel, R e = e → MeasurePreserving R μ μ)
    (hν : ∀ R : Vel ≃ₗᵢ[ℝ] Vel, R e = e → MeasurePreserving R ν ν)
    (hu : ∀ᵐ x ∂μ, ‖x‖ = 1) (hv : ∀ᵐ x ∂ν, ‖x‖ = 1)
    (hp : μ.map (fun x => ⟪e,x⟫) = ν.map (fun x => ⟪e,x⟫)) : μ = ν := by
  obtain ⟨σ,hσ⟩ := (lateral_unit he).exists
  apply Measure.ext_of_charFun
  funext t
  let G := average e t ∘ latitude e (lateral e σ)
  have hm : Measurable G := (average_measurable e t).comp (by unfold latitude; fun_prop)
  have h (ρ : Measure Vel) [IsFiniteMeasure ρ]
      (hi : ∀ R : Vel ≃ₗᵢ[ℝ] Vel, R e = e → MeasurePreserving R ρ ρ)
      (hs : ∀ᵐ x ∂ρ, ‖x‖ = 1) :
      charFun ρ t = ∫ c, G c ∂ρ.map (fun x => ⟪e,x⟫) := by
    rw [char_eq_average he hi,integral_map (by fun_prop) hm.aestronglyMeasurable]
    exact integral_congr_ae (hs.mono fun _ hx => average_latitude he t hσ (lateral_perp he σ) hx)
  rw [h μ hμ hu,h ν hν hv,hp]

end BoltzmannSoft
