module

public import BoltzmannBlowup.Fluid.GapEnergy.ProjectionMap

/-!
# Orthogonal projection, collision invariants and the gap in H²

The operator on the space X from `sec:regular` has kernel equal to
the range of Π. We prove the gap on the entire Hilbert space, and
identify both E and Z for every smooth representative. The cancellation
ΠΓ = 0 also holds in X with no smoothness assumption.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

private theorem zero {f : Phase → ℝ} {u : H2.X} (hf : H2.Represents f u.val)
    (h : ∀ᵐ x, ∀ᵐ v, f (x,v) = 0) : u = 0 := by
  have ha : f =ᵐ[phaseVolume] 0 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf.measurable measurable_const)).mpr h
  exact H2.X.ext (hf.base_eq.trans (ha.trans (Lp.coeFn_zero ℝ 2 phaseVolume).symm))

/-- Every velocity collision has vanishing macroscopic projection in X. -/
theorem projector_gamma (u v : H2.X) : projector (H2.X.gamma u v) = 0 := by
  have hu := H2.X.rep u
  have hv := H2.X.rep v
  refine zero (projector_rep (H2.X.gamma_rep hu hv)) ?_
  filter_upwards [hu.square.atX_ae,hv.square.atX_ae] with x hx hy
  have hb := Thermal.Profile.gamma_basis hx hy
  refine ae_of_all _ fun w => ?_
  change Spectral.P (Regular.Γ (atX u.eval x) (atX v.eval x)) w = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  simp_rw [mul_comm (Spectral.basis j _) (Regular.Γ _ _ _),(hb j).integral,zero_mul]

private theorem kill_mode (f : Vel → ℝ) : ∀ᵐ v, Regular.Γ sqrtM (Spectral.P f) v = 0 := by
  have hf := SquareBound.of_int (Spectral.P_continuous f).measurable
    (Spectral.P_memLp f).integrable_sq
  have hh := L_square hf
  have h : (∫ v, L (Spectral.P f) v ^ 2) = 0 := by
    simp only [sq,velocity_pair hf hh.memLp,Spectral.jump_P,mul_zero,integral_zero,zero_div]
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hh.int).mp h
  filter_upwards [ha] with v hv
  simpa [L] using hv

/-- The linearised collision kills the projected subspace of X. -/
theorem background_projector (u : H2.X) : H2.X.background (projector u) = 0 :=
  zero (H2.X.background_rep (projector_rep (H2.X.rep u)))
    (ae_of_all _ fun x => kill_mode (atX u.eval x))

/-- The spatial spectral gap on *all* H² equivalence classes. The
normalization of the linear term is 𝓛 = −2Γ(√M,·). -/
theorem Gap.hilbert {c : ℝ} (hc : Gap c) (u : H2.X) :
    c * ‖u - projector u‖ ^ 2 ≤ -2 * ⟪u,H2.X.background u⟫ := by
  change c * ‖u.val - (projector u).val‖ ^ 2 ≤ -2 * ⟪u.val,(H2.X.background u).val⟫
  rw [PiLp.norm_sq_eq_of_L2,PiLp.inner_apply,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let f := u.val i
  let g := (projector u).val i
  have hm := H2.phase_bound f
  have he : (f - g : Lp ℝ 2 phaseVolume) =ᵐ[phaseVolume] micro f :=
    (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub (projector_slot u i))
  have hn : ‖f-g‖ ^ 2 = ∫ z, micro f z ^ 2 ∂phaseVolume := by
    have hr := (micro_square hm).memLp
    have hfg : hr.toLp _ = f - g := Lp.ext (hr.coeFn_toLp.trans he.symm)
    rw [← hfg,LerayEntropy.norm_square]
  have hh : ⟪f,(H2.X.background u).val i⟫ = ∫ z, f z * linear f z ∂phaseVolume := by
    rw [L2.inner_def]
    exact integral_congr_ae ((H2.X.background_slot u i).mono fun z hz => by
      simp only [Real.inner_apply,hz,f])
  change c * ‖f-g‖ ^ 2 ≤ -2 * ⟪f,(H2.X.background u).val i⟫
  rw [hn,hh]
  exact hc.phase hm

/-- The macroscopic subspace of the spatial Hilbert space is the kernel
of the linearised collision. -/
def macroSpace : Submodule ℝ H2.X := H2.X.background.ker

/-- Closedness of the kernel supplies the orthogonal projection. -/
instance macroSpace_complete : CompleteSpace macroSpace :=
  H2.X.background.isClosed_ker.completeSpace_coe

/-- Vanishing of the microscopic component characterizes this kernel. -/
theorem projector_eq_self_iff (u : H2.X) : projector u = u ↔ u ∈ macroSpace := by
  constructor
  · intro he
    change H2.X.background u = 0
    exact he ▸ background_projector u
  · intro h
    change H2.X.background u = 0 at h
    obtain ⟨c,hc,hgap⟩ := velocity_gap
    have hz := hgap.hilbert u
    rw [h,inner_zero_right,mul_zero] at hz
    have hn : ‖u - projector u‖ = 0 := by
      by_contra hne
      exact hz.not_gt (mul_pos hc (sq_pos_of_ne_zero hne))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm

/-- The projection on the thirteen velocity slots is the orthogonal
projection in the full spatial Hilbert space. -/
theorem projector_eq (u : H2.X) : projector u = macroSpace.starProjection u := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (background_projector u)
    (fun v hv => ?_)
  rw [inner_sub_left,projector_symm,(projector_eq_self_iff v).mpr hv,sub_self]

/-- The complement of the orthogonal projection acts on any phase
representative by pointwise velocity projection. -/
theorem complement_rep {f : Phase → ℝ} {u : H2.X} (hf : H2.Represents f u.val) :
    H2.Represents (micro f) (u - projector u).val := by
  have he := (H2.X.rep (u - projector u))
  refine he.congr (hf.measurable.sub (project_measurable hf.measurable)) ?_
  exact (Lp.coeFn_sub _ _).trans (hf.base_eq.sub (projector_rep hf).base_eq)

/-- The E and Z used in `Differential` are the Hilbert norms in the exact
order, with Z taking the orthogonal complement of the macroscopic kernel. -/
theorem error_norms {e : Gas} {S t B : ℝ} (he : Controlled S e B) (ht : t ∈ Icc 0 S)
    {u : H2.X} (hu : H2.Represents (jet [] e t) u.val) :
    ‖u‖ = E e t ∧ ‖u - macroSpace.starProjection u‖ = Z e t := by
  obtain ⟨x,y,hx,hy,h₁,h₂⟩ := hilbert_norms he ht
  have heq : u = x := Subtype.ext (hu.unique hx EventuallyEq.rfl)
  have heq' : u - projector u = y :=
    Subtype.ext ((complement_rep hu).unique hy EventuallyEq.rfl)
  rw [← projector_eq,heq',heq]
  exact ⟨h₁,h₂⟩

end BoltzmannBlowup.Fluid.GapEnergy
