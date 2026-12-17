module

public import Boltzmann.Construction.Continuity
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Phase gradients at fixed regularisation

In the fixed-n argument for Proposition 3 (`prop:uniform`) the Cartesian
gradients of both inputs admit the same velocity tail as the inputs. Translating
the partner removes the relative-speed singularity from the phase
differentiation.

Main declarations
* `Fixed.gradientTerm_le`
* `Fixed.differentiable`
-/

@[expose] public section
noncomputable section
namespace Boltzmann
namespace Fixed

open MeasureTheory Set Filter
open scoped ContDiff Topology

variable {p t C D : ℝ} {f g : Gas}

/-- The phase gradient, written as a linear functional. -/
def gradient (f : Gas) (t : ℝ) (x v : Vel) : (Vel × Vel) →L[ℝ] ℝ :=
  fderiv ℝ (fun z : Vel × Vel => f t z.1 z.2) (x, v)

/-- Coordinate projections are bounded by the product norm. -/
theorem component_le (z : Vel × Vel) (i : PhaseIndex) : ‖phaseComponent z i‖ ≤ ‖z‖ := by
  rw [Prod.norm_def]
  cases i with
  | inl i => exact (PiLp.norm_apply_le z.1 i).trans (le_max_left _ _)
  | inr i => exact (PiLp.norm_apply_le z.2 i).trans (le_max_right _ _)

/-- First-order transport words recover the full gradient on a single slice. -/
theorem gradient_bound (hf : KernelSmooth p t f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v, ‖gradient f t x v‖ ≤ C * W p t x v := by
  have h (i : PhaseIndex) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x v,
      ‖gradient f t x v (phaseAxis i)‖ ≤ C * W p t x v := by
    cases i with
    | inl i =>
      obtain ⟨C,hC,hb⟩ := hf.bound [.space i]
      exact ⟨C,hC,fun x v => hb x v⟩
    | inr i =>
      obtain ⟨C,hC,hb⟩ := hf.bound [.space i]
      obtain ⟨D,hD,hd⟩ := hf.bound [.boost i]
      refine ⟨D + |t| * C, by positivity, fun x v => ?_⟩
      have he : phaseAxis (.inr i) = (TransportField.boost i).dir t (x,v) -
          t • (TransportField.space i).dir t (x,v) := by simp [phaseAxis, TransportField.dir]
      rw [he, map_sub, map_smul, add_mul, mul_assoc]
      apply (norm_sub_le _ _).trans
      rw [norm_smul]
      exact add_le_add (hd x v) (mul_le_mul_of_nonneg_left (hb x v) (abs_nonneg t))
  choose B hB hb using h
  have hsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB i
  refine ⟨∑ i, B i, hsum, fun x v => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hsum (W_pos _ _ _ _).le)
  intro z
  conv_lhs => rw [← sum_phaseAxis z]
  rw [map_sum, Finset.sum_mul, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul, norm_smul, mul_comm _ ‖z‖]
  exact mul_le_mul (component_le z i) (hb i x v) (norm_nonneg _) (norm_nonneg _)

/-- A bound for the value and gradient with the same tail coefficient. -/
structure Jet (p t C : ℝ) (f : Gas) : Prop where
  /-- Values at all positions have the same tail. -/
  tail : ∀ x, Tail p C (f t x)
  /-- Norm of the derivative. -/
  grad : ∀ x v, ‖gradient f t x v‖ ≤ C * bracket v ^ (-p)

/-- Every smooth weighted slice has a bounded first jet. -/
theorem jet_of_kernelSmooth (hp : 0 ≤ p) (hf : KernelSmooth p t f) :
    ∃ C, Jet p t C f := by
  obtain ⟨C,hC,hb⟩ := hf.slice.bound
  obtain ⟨D,hD,hd⟩ := gradient_bound hf
  have hle (x v : Vel) : W p t x v ≤ bracket v ^ (-p) := W_le_tail hp t x v
  refine ⟨C+D, fun x => ⟨by positivity, fun v => ?_⟩, fun x v => ?_⟩
  · exact (hb x v).trans (mul_le_mul (le_add_of_nonneg_right hD) (hle x v)
      (W_pos _ _ _ _).le (by positivity))
  · exact (hd x v).trans (mul_le_mul (le_add_of_nonneg_left hC) (hle x v)
      (W_pos _ _ _ _).le (by positivity))

/-- The phase derivative translates through a phase-independent jump. -/
theorem hasFDerivAt_shift (hf : KernelSmooth p t f) (z : Vel × Vel) (w : Vel) :
    HasFDerivAt (fun y : Vel × Vel => f t y.1 (y.2 + w)) (gradient f t z.1 (z.2+w)) z := by
  have hd := ((hf.smooth.differentiable (by simp)) (z + (0, w))).hasFDerivAt
  have H := hd.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (0, w))
  rw [show z + (0, w) = (z.1, z.2+w) by ext <;> simp] at H
  simpa only [Function.comp_def, id_eq, Prod.fst_add, Prod.snd_add, add_zero,
    ContinuousLinearMap.comp_id, gradient] using H

/-- Product rule for the complete fixed-n integrand. -/
def gradientTerm (a : ℝ → ℝ) (f g : Gas) (t : ℝ) (z : Vel × Vel) (u : Sample) :
    (Vel × Vel) →L[ℝ] ℝ :=
  f t z.1 (z.2 + u.1) •
    (gainFactor a ‖u.1‖ u.2.1 • gradient g t z.1 (z.2 + offset u) -
      a ‖u.1‖ • gradient g t z.1 z.2) +
  (gainFactor a ‖u.1‖ u.2.1 * g t z.1 (z.2 + offset u) -
    a ‖u.1‖ * g t z.1 z.2) • gradient f t z.1 (z.2 + u.1)

/-- For each sample, differentiation involves only the input gradients. -/
theorem hasFDerivAt_term (hf : KernelSmooth p t f) (hg : KernelSmooth p t g)
    (a : ℝ → ℝ) (z : Vel × Vel) (u : Sample) :
    HasFDerivAt (fun y : Vel × Vel => profile a f g (t,y) u) (gradientTerm a f g t z u) z :=
  (hasFDerivAt_shift hf z u.1).mul
    (((hasFDerivAt_shift hg z (offset u)).const_mul _).sub
      (((hg.smooth.differentiable (by simp)) z).hasFDerivAt.const_mul _))

/-- Measurability of the gradient in the sampled variables. -/
theorem measurable_gradientTerm (hf : KernelSmooth p t f) (hg : KernelSmooth p t g)
    {a : ℝ → ℝ} (ha : Measurable a) (z : Vel × Vel) :
    StronglyMeasurable (gradientTerm a f g t z) := by
  have hF : Continuous (gradient f t z.1) :=
    (hf.smooth.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  have hG : Continuous (gradient g t z.1) :=
    (hg.smooth.continuous_fderiv (by simp)).comp (continuous_const.prodMk continuous_id)
  have hw : Measurable (fun u : Sample => z.2 + u.1) := by fun_prop
  have hq : Measurable (fun u : Sample => z.2 + offset u) := measurable_const.add measurable_offset
  have hr : Measurable (fun u : Sample => a ‖u.1‖) := by fun_prop
  have hA : Measurable (fun u : Sample => gainFactor a ‖u.1‖ u.2.1) := by
    unfold gainFactor
    fun_prop
  have hf' := (hf.slice.velocity z.1).measurable.comp hw
  have hg' := (hg.slice.velocity z.1).measurable.comp hq
  exact (hf'.stronglyMeasurable.smul
    ((hA.stronglyMeasurable.smul (hG.stronglyMeasurable.comp_measurable hq)).sub
      (hr.stronglyMeasurable.smul (stronglyMeasurable_const (b := gradient g t z.1 z.2))))).add
      (((hA.mul hg').sub (hr.mul measurable_const)).stronglyMeasurable.smul
        (hF.stronglyMeasurable.comp_measurable hw))

/-- A first jet uniformly bounds gradients after dropping the tail. -/
theorem Jet.le (hg : Jet p t D g) (hp : 0 ≤ p) (x v : Vel) : ‖gradient g t x v‖ ≤ D :=
  (hg.grad x v).trans (mul_le_of_le_one_right (hg.tail x).nonneg
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket _) (neg_nonpos.mpr hp)))

/-- Differentiation doubles the product estimate, preserving the same
integrable relative-speed kernel. -/
theorem gradientTerm_le {a : ℝ → ℝ} {γ K R : ℝ} (hp : 0 ≤ p)
    (ha : RadialControl a γ K) (hf : Jet p t C f) (hg : Jet p t D g)
    {z : Vel × Vel} (hv : ‖z.2‖ ≤ R) {u : Sample} (hu : u.2.1 ∈ Ioc (0 : ℝ) 1) :
    ‖gradientTerm a f g t z u‖ ≤ 6 * K * C * D * (1+R) ^ p * majorant p γ u := by
  let M := C * ((1+R)^p * bracket u.1 ^ (-p))
  let N := 3 * K * ‖u.1‖ ^ γ * D
  have hC := (hf.tail z.1).nonneg
  have hD := (hg.tail z.1).nonneg
  have hK := ha.nonneg
  have hU := bracket_pos u.1
  have hR := (norm_nonneg _).trans hv
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 ≤ N := by unfold N; positivity
  have hfv : ‖f t z.1 (z.2 + u.1)‖ ≤ M :=
    ((hf.tail z.1).bound _).trans (mul_le_mul_of_nonneg_left (shift_tail hp hv _) hC)
  have hfg : ‖gradient f t z.1 (z.2 + u.1)‖ ≤ M :=
    (hf.grad _ _).trans (mul_le_mul_of_nonneg_left (shift_tail hp hv _) hC)
  have hdiff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {a' b' : X} (ha' : ‖a'‖ ≤ D) (hb' : ‖b'‖ ≤ D) :
      ‖gainFactor a ‖u.1‖ u.2.1 • a' - a ‖u.1‖ • b'‖ ≤ N := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul (ha.gain (norm_nonneg u.1) hu) ha' (norm_nonneg _)
      (by positivity)) (mul_le_mul (ha.loss (norm_nonneg u.1)) hb' (norm_nonneg _)
      (by positivity))).trans_eq (by unfold N; ring)
  have hg' := hdiff (hg.le hp z.1 (z.2+offset u)) (hg.le hp z.1 z.2)
  have hv' := hdiff (show ‖g t z.1 (z.2 + offset u)‖ ≤ D from (hg.tail z.1).le hp _)
    (show ‖g t z.1 z.2‖ ≤ D from (hg.tail z.1).le hp _)
  unfold gradientTerm
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  refine (add_le_add (mul_le_mul hfv hg' (norm_nonneg _) hM)
    (mul_le_mul hv' hfg (norm_nonneg _) hN)).trans_eq ?_
  unfold M N majorant
  ring

/-- Fréchet differentiability of the full cutoff operator in phase, obtained
by differentiation on the fixed product space. -/
theorem differentiable {a : ℝ → ℝ} {γ K : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 0)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (ha : RadialControl a γ K)
    (hf : KernelSmooth p t f) (hg : KernelSmooth p t g) :
    Differentiable ℝ (fun z : Vel × Vel => carleman a μ (f t z.1) (g t z.1) z.2) := by
  let F := fun z : Vel × Vel => profile a f g (t,z)
  have hi (z) : Integrable (F z) (sampleLaw μ) :=
    integrable_slice hp hl hu hμ ha hf.slice hg.slice z.1 z.2
  have he : (fun z : Vel × Vel => carleman a μ (f t z.1) (g t z.1) z.2) =
      fun z => ∫ u, F z u ∂sampleLaw μ :=
    funext fun z => (integral_term (hg.slice.velocity z.1) (hi z)).symm
  rw [he]
  have hp₀ : 0 ≤ p := by linarith
  obtain ⟨C, hf'⟩ := jet_of_kernelSmooth hp₀ hf
  obtain ⟨D, hg'⟩ := jet_of_kernelSmooth hp₀ hg
  intro z
  let R := ‖z.2‖ + 1
  have hs : {y : Vel × Vel | ‖y.2‖ ≤ R} ∈ 𝓝 z :=
    (continuous_snd.norm.continuousAt.eventually
      (gt_mem_nhds (show ‖z.2‖ < R by unfold R; linarith))).mono fun _ h => le_of_lt h
  have hb := (integrable_majorant hp hl hu μ).const_mul (6*K*C*D*(1+R)^p)
  apply HasFDerivAt.differentiableAt
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F)
    (F' := gradientTerm a f g t) hs (Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
    (hi z) (measurable_gradientTerm hf hg ha.measurable z).aestronglyMeasurable ?_ hb ?_
  · filter_upwards [ae_angle hμ] with u hρ
    exact fun y hy => gradientTerm_le hp₀ ha hf' hg' hy hρ
  · exact Eventually.of_forall fun u y _ => hasFDerivAt_term hf hg a y u

end Fixed
end Boltzmann
