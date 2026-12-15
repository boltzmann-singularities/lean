module

public import BoltzmannBlowup.Fluid.Lift.Geometry
public import BoltzmannBlowup.Fluid.Pulse.Jet

/-!
# Simultaneous linear perturbations and translations of a packet

For (3.2), `eq:liftdecay`, use a single parameter consisting of a
linear map acting on both variables and arbitrary phase translations.
The bound `variation_shear` permits all the corresponding derivatives
in the free-line integral. In `pull_generator` the coefficients after
a generator acts no longer depend on the phase point.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PacketJets

open Lift

/-- Infinitesimal linear changes in three dimensions. -/
abbrev LinearPart := Vel →L[ℝ] Vel

/-- A linear change common to both variables, and a phase translation. -/
abbrev Param := LinearPart × Phase

/-- The diagonal action of a linear map on the phase variables. -/
def diagonal (M : LinearPart) (p : Phase) : Phase := (M p.1, M p.2)

/-- Size of a joint linear change. -/
theorem diagonal_le (M : LinearPart) (p : Phase) :
    ‖diagonal M p‖ ≤ ‖M‖ * ‖p‖ := by
  rw [diagonal,Prod.norm_def]
  exact max_le ((M.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _)))
    ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg _)))

/-- The affine vector fields include the joint rotation and dilation
generators as well as all constant directional derivatives. -/
def variation (p : Phase) : Param →L[ℝ] Phase where
  toFun q := diagonal q.1 p + q.2
  map_add' a b := by
    simp only [diagonal,Prod.fst_add,Prod.snd_add,add_apply,← Prod.mk_add_mk]
    abel
  map_smul' a b := by simp [diagonal,smul_add]
  cont := by unfold diagonal; fun_prop

/-- Evaluation of the perturbation at a parameter. -/
theorem variation_apply (p : Phase) (q : Param) :
    variation p q = diagonal q.1 p + q.2 := rfl

/-- The diagonal part commutes with the shear. The translation costs
at most one power of the time weight. -/
theorem variation_shear {K : ℝ} (hK : 1 ≤ K) (p : Phase) (t : ℝ) :
    ‖(shear K t).comp (variation p)‖ ≤ (1 + ‖shear K t p‖) * (1 + ‖t‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  have he : shear K t (diagonal q.1 p) = diagonal q.1 (shear K t p) := by
    simp only [diagonal,shear_apply,map_sub,map_smul]
  rw [ContinuousLinearMap.comp_apply,variation_apply,map_add,he]
  refine (norm_add_le _ _).trans ?_
  have hl := (diagonal_le q.1 (shear K t p)).trans
    (mul_le_mul_of_nonneg_right (norm_fst_le q) (norm_nonneg _))
  have hr := ((shear K t).le_opNorm q.2).trans
    (mul_le_mul (norm_shear hK t) (norm_snd_le q) (norm_nonneg _) (by positivity))
  refine (add_le_add hl hr).trans ?_
  nlinarith only [mul_nonneg (mul_nonneg (norm_nonneg (shear K t p))
    (norm_nonneg t)) (norm_nonneg q)]

/-- The function of all perturbation parameters at the phase point p. -/
def pull (f : Phase → ℝ) (p : Phase) (q : Param) : ℝ := f (p + variation p q)

/-- Smoothness of the affine pullback. -/
theorem pull_smooth {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (p : Phase) :
    ContDiff ℝ ∞ (pull f p) :=
  hf.comp (contDiff_const.add (variation p).contDiff)

/-- Infinitesimal action of a simultaneous linear change and translation. -/
def generator (X : Param) (f : Phase → ℝ) (p : Phase) : ℝ :=
  fderiv ℝ f p (variation p X)

/-- Ordered mixed generators. The first field in the list acts last. -/
def word : List Param → (Phase → ℝ) → Phase → ℝ
  | [], f => f
  | X :: Xs, f => generator X (word Xs f)

/-- The affine differential operators preserve smoothness. -/
theorem generator_smooth {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (X : Param) :
    ContDiff ℝ ∞ (generator X f) := by
  refine (hf.fderiv_right (m := ∞) (by simp)).clm_apply ?_
  simp only [variation_apply,diagonal]
  fun_prop

/-- Every ordered product of the generators preserves smoothness. -/
theorem word_smooth {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (Xs : List Param) :
    ContDiff ℝ ∞ (word Xs f) := by
  induction Xs with
  | nil => exact hf
  | cons X _ ih => exact generator_smooth ih X

/-- Coefficients of the infinitesimal action in perturbation parameters. -/
def coefficient (X q : Param) : Param :=
  (X.1 + X.1.comp q.1, diagonal X.1 q.2 + X.2)

/-- The pulled-back coefficients are smooth and independent of the base point. -/
theorem coefficient_smooth (X : Param) : ContDiff ℝ ∞ (coefficient X) := by
  unfold coefficient diagonal
  exact (contDiff_const.add (contDiff_const.clm_comp contDiff_fst)).prodMk (by fun_prop)

/-- Evaluation of the pulled-back vector field. -/
theorem variation_coefficient (p : Phase) (X q : Param) :
    variation p (coefficient X q) = variation (p + variation p q) X := by
  simp only [variation_apply,coefficient,diagonal,Prod.fst_add,Prod.snd_add,add_apply,
    ContinuousLinearMap.comp_apply,map_add]
  ext <;> simp <;> abel

/-- Chain rule identifying generators on phase space with the affine
vector fields on parameter space. -/
theorem pull_generator {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (p : Phase) (X : Param) :
    pull (generator X f) p = fun q => fderiv ℝ (pull f p) q (coefficient X q) := by
  let g := fun q => p + variation p q
  have hg : Differentiable ℝ g := by unfold g; fun_prop
  funext q
  change fderiv ℝ f (g q) (variation (g q) X) =
    fderiv ℝ (f ∘ g) q (coefficient X q)
  rw [fderiv_comp q (hf.differentiable (by simp) _) (hg q)]
  have he : fderiv ℝ g q = variation p := by
    rw [show g = fun q => p + variation p q from rfl,fderiv_const_add]
    exact (variation p).fderiv
  rw [ContinuousLinearMap.comp_apply,he,variation_coefficient]

/-- Restricting to translations recovers the ordinary derivative tensor. -/
theorem ordinary_le {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (p : Phase) (j : ℕ) :
    ‖iteratedFDeriv ℝ j f p‖ ≤ ‖iteratedFDeriv ℝ j (pull f p) 0‖ := by
  let L := ContinuousLinearMap.inr ℝ LinearPart Phase
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => ?_
    change ‖((0:LinearPart),a)‖ ≤ _
    rw [Prod.norm_def,norm_zero,one_mul]
    exact max_le (norm_nonneg _) le_rfl
  have he : (fun a => pull f p (L a)) = fun a => f (p+a) := by
    funext a
    simp [pull,variation_apply,diagonal,L]
    rw [show ((0:Vel),(0:Vel)) = (0:Phase) from rfl,zero_add]
  have h := Pulse.jet_restrict (pull_smooth hf p) L hL j
  rwa [he,iteratedFDeriv_comp_add_left,add_zero] at h

end BoltzmannBlowup.Fluid.PacketJets
