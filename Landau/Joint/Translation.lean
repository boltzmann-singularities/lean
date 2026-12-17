module

public import Landau.Joint.Decay

/-!
# The time-dependent translation in the diffusion

In (2.1) (`eq:g`), the translated argument at relative velocity u
is an affine function of time and phase space. Its differential
includes the time increment times u. Composing each new derivative
with this linear map adds only a polynomial factor to the kernel.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory ContinuousLinearMap

namespace Landau.Joint

/-- The time and translated phase point in (2.1). -/
def translate (u : Vel) (z : Space) : Space := (z.1, shift (1 - z.1) z.2 u)

/-- Translation leaves the time unchanged. -/
theorem mapsTo_translate (u : Vel) : MapsTo (translate u) domain domain :=
  fun _ hz => ⟨hz.1, mem_univ _⟩

/-- Differential of the affine translation, with the time term explicit. -/
def transport (u : Vel) : Space →L[ℝ] Space :=
  ContinuousLinearMap.id ℝ Space +
    (ContinuousLinearMap.fst ℝ ℝ Phase).smulRight (0, u, 0)

/-- Dependence of the differential on the integration variable. -/
@[fun_prop] theorem continuous_transport : Continuous transport :=
  continuous_const.add ((smulRightL ℝ Space Space (ContinuousLinearMap.fst ℝ ℝ Phase)).continuous.comp
    (show Continuous (fun u : Vel => ((0, u, 0) : Space)) by fun_prop))

/-- The time dependence costs one power of relative speed per derivative. -/
theorem norm_transport_le (u : Vel) : ‖transport u‖ ≤ 1 + ‖u‖ := by
  apply opNorm_le_bound _ (by positivity)
  intro z
  change ‖z + z.1 • ((0, u, 0) : Space)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have h : ‖((0, u, 0) : Space)‖ = ‖u‖ := by simp [Prod.norm_def]
  rw [norm_smul, h, add_mul, one_mul, mul_comm ‖u‖]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_fst_le z) (norm_nonneg _))

/-- Joint derivative of the translated point. -/
theorem hasDeriv_translate (u : Vel) (z : Space) :
    HasFDerivAt (translate u) (transport u) z := by
  have he : translate u = fun p => transport u p + (0, -u, -u) := by
    funext p
    change (p.1, p.2.1 - (1 - p.1) • u, p.2.2 - u) =
      p + p.1 • ((0, u, 0) : Space) + (0, -u, -u)
    rw [sub_smul, one_smul]
    apply Prod.ext
    · simp
    apply Prod.ext
    · simp
      abel
    · simp [sub_eq_add_neg]
  rw [he]
  exact (transport u).hasFDerivAt.add_const _

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An operator-valued kernel with at most the Coulomb singularity at
zero and polynomial growth at infinity. -/
structure Kernel (L : Vel → E →L[ℝ] F) : Prop where
  /-- Measurability in the integration variable. -/
  meas : AEStronglyMeasurable L volume
  /-- A global bound with polynomial loss. -/
  bound : ∃ l : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ u, ‖L u‖ ≤ B * (1 + ‖u‖) ^ l * ‖u‖⁻¹

/-- The scalar operator of the original diffusion matrix. -/
def entry (i j : Fin 3) (u : Vel) : ℝ →L[ℝ] ℝ :=
  K u i j • ContinuousLinearMap.id ℝ ℝ

/-- Every component of K belongs to the kernel class. -/
theorem kernel_entry (i j : Fin 3) : Kernel (entry i j) := by
  refine ⟨(measurable_K i j).aestronglyMeasurable.smul aestronglyMeasurable_const,
    0, 2, by norm_num, fun u => ?_⟩
  simpa [entry, norm_smul, norm_id, Real.norm_eq_abs] using abs_K_le u i j

/-- The kernel on derivative fields, composing the incoming derivative
with the full time-dependent displacement. -/
def liftKernel (L : Vel → E →L[ℝ] F) (u : Vel) :
    (Space →L[ℝ] E) →L[ℝ] Space →L[ℝ] F :=
  (compL ℝ Space E F (L u)).comp ((compL ℝ Space Space E).flip (transport u))

/-- The kernel estimate persists after differentiating once. -/
theorem Kernel.lift {L : Vel → E →L[ℝ] F} (hL : Kernel L) : Kernel (liftKernel L) := by
  constructor
  · have hc : Continuous (fun p : (E →L[ℝ] F) × (Space →L[ℝ] Space) =>
        (compL ℝ Space E F p.1).comp ((compL ℝ Space Space E).flip p.2)) := by fun_prop
    exact hc.comp_aestronglyMeasurable (hL.meas.prodMk continuous_transport.aestronglyMeasurable)
  · obtain ⟨l, B, hB, hb⟩ := hL.bound
    refine ⟨l + 1, B, hB, fun u => ?_⟩
    apply opNorm_le_bound _ (by positivity)
    intro D
    change ‖(L u).comp (D.comp (transport u))‖ ≤ _
    refine ((L u).opNorm_comp_le _).trans ?_
    have h₁ := (D.opNorm_comp_le (transport u)).trans
      (mul_le_mul_of_nonneg_left (norm_transport_le u) (norm_nonneg _))
    refine (mul_le_mul (hb u) h₁ (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring

/-- The integrand at a prescribed translated point. -/
def integrand (L : Vel → E →L[ℝ] F) (f : Space → E) (z : Space) (u : Vel) : F :=
  L u (f (translate u z))

/-- Measurability for each point of the slab. -/
theorem Kernel.meas_integrand {L : Vel → E →L[ℝ] F} (hL : Kernel L)
    {f : Space → E} (hf : ContinuousOn f domain) {z : Space} (hz : z ∈ domain) :
    AEStronglyMeasurable (integrand L f z) volume := by
  have hm : Continuous (fun u => f (translate u z)) :=
    hf.comp_continuous (f := fun u => translate u z)
      (by unfold translate shift; fun_prop) (fun u => mapsTo_translate u hz)
  exact (show Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) by fun_prop)
    |>.comp_aestronglyMeasurable (hL.meas.prodMk hm.aestronglyMeasurable)

/-- Continuity of the integrand at every velocity for fixed u. -/
theorem continuousOn_integrand (L : Vel → E →L[ℝ] F)
    {f : Space → E} (hf : ContinuousOn f domain) (u : Vel) :
    ContinuousOn (fun z => integrand L f z u) domain :=
  (L u).continuous.comp_continuousOn (hf.comp
    (fun z _ => (hasDeriv_translate u z).continuousAt.continuousWithinAt) (mapsTo_translate u))

/-- Differentiation of the integrand is equivalent to lifting the kernel. -/
theorem hasDeriv_integrand (L : Vel → E →L[ℝ] F) {f : Space → E} {D : Space → Space →L[ℝ] E}
    (hd : ∀ z ∈ domain, HasFDerivWithinAt f (D z) domain z) (u : Vel)
    {z : Space} (hz : z ∈ domain) :
    HasFDerivWithinAt (fun y => integrand L f y u)
      (integrand (liftKernel L) D z u) domain z :=
  (L u).hasFDerivAt.comp_hasFDerivWithinAt z ((hd _ (mapsTo_translate u hz)).comp z
    (hasDeriv_translate u z).hasFDerivWithinAt (mapsTo_translate u))

end Landau.Joint
