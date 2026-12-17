module

public import Landau.Data.EntropyIdentity
public import Landau.Kernel.Transport
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Estimating entropy production by the velocity gradient

Section 4.1 of Theorem 1 (`theo:main`). We bound the symmetrised
production directly using the velocity gradient of log f. Exchanging
the velocities leaves just the integral of P λ² ℐ, controlled by the
quarter-power Coulomb estimate (`eq:kernel`). The full chain of the
manuscript is `Controlled.entropy_production_estimate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Landau

/-- The coordinate score in the pair formula is the gradient of the logarithm. -/
theorem logVelocity_eq_gradient {h : Vel → ℝ} {v : Vel} (hd : DifferentiableAt ℝ h v)
    (hp : 0 < h v) : logVelocity h v = gradient (fun w => Real.log (h w)) v := by
  ext i
  have he : ⟪gradient (fun w => Real.log (h w)) v, basisVec i⟫ =
      logVelocity h v i := by
    rw [inner_gradient_left, fderiv.log hd hp.ne', smul_apply,
      smul_eq_mul, logVelocity_apply, Conservation.first, div_eq_mul_inv, mul_comm]
  rw [inner_eq_sum] at he
  simpa [mul_ite] using he.symm

/-- The phase-space integrand P λ² ℐ of the entropy estimate. -/
def entropyPotential (s : ℝ) (q : Phase) : ℝ :=
  P q.1 q.2 * lam s q.1 q.2 ^ 2 * potential s q.1 q.2

/-- One side of the symmetric majorant, with the derivative cost on v. -/
def entropyPartner (s : ℝ) (x : Vel) (z : Vel × Vel) : ℝ :=
  P (x + s • z.1) z.1 * lam s (x + s • z.1) z.1 ^ 2 *
    (‖z.1 - z.2‖⁻¹ * P (x + s • z.2) z.2)

private theorem measurable_entropyPotential (s : ℝ) : Measurable (entropyPotential s) := by
  have hm : Measurable (fun z : Phase × Vel => coulomb s z.1.1 z.1.2 z.2) := by
    unfold coulomb P B Phi D L bracket
    fun_prop
  have hi : Measurable (fun q : Phase => potential s q.1 q.2) :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact (continuous_P.mul ((continuous_lam s).pow 2)).measurable.mul hi

private theorem entropyPotential_le {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (q : Phase) :
    ‖entropyPotential s q‖ ≤ P q.1 q.2 * (kernelConstant * Lambda s ^ (1 / 4 : ℝ)) := by
  have hp := P_pos q.1 q.2
  have hi := potential_nonneg s q.1 q.2
  rw [entropyPotential, Real.norm_of_nonneg (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right ?_)
    (kernel_quarter_le hs _ _)) hp.le
  exact integral_nonneg fun u => mul_nonneg (coulomb_nonneg _ _ _ u) (sq_nonneg _)

private theorem integrable_profile : Integrable (fun q : Phase => P q.1 q.2)
    (volume.prod volume) := by
  refine Conservation.integrable_energyWeight.mono' continuous_P.aestronglyMeasurable
    (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (P_pos _ _).le]
  exact le_mul_of_one_le_left (P_pos _ _).le (one_le_pow₀ (one_le_bracket _))

/-- Absolute convergence of the integral of P λ² ℐ. -/
theorem integrable_entropyPotential {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    Integrable (entropyPotential s) (volume.prod volume) :=
  (integrable_profile.mul_const _).mono' (measurable_entropyPotential s).aestronglyMeasurable
    (.of_forall (entropyPotential_le hs))

/-- The kernel estimate removes both derivative costs with a quarter-power loss. -/
theorem integral_entropyPotential_le {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    (∫ q, entropyPotential s q ∂volume.prod volume) ≤
      (∫ q : Phase, P q.1 q.2 ∂volume.prod volume) *
        (kernelConstant * Lambda s ^ (1 / 4 : ℝ)) := by
  rw [← integral_mul_const]
  exact integral_mono (integrable_entropyPotential hs) (integrable_profile.mul_const _)
    (fun q => (le_abs_self _).trans (entropyPotential_le hs q))

/-- Integration in w gives the potential at the sheared point. -/
theorem integral_entropyPartner_right (s : ℝ) (x v : Vel) :
    (∫ w, entropyPartner s x (v,w)) = entropyPotential s (x + s • v,v) := by
  simp only [entropyPartner, entropyPotential, integral_const_mul, potential_eq_partner]

/-- At every x the majorant is integrable on the two velocity variables. -/
theorem integrable_entropyPartner {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (x : Vel) :
    Integrable (entropyPartner s x) (volume.prod volume) := by
  have hc : Continuous (fun v : Vel => (x + s • v,v)) := by fun_prop
  have hc' := continuous_P.comp hc
  simp only [Function.comp_def] at hc'
  have hp : Conservation.WeightedDecay (fun v => P (x + s • v) v) := by
    refine Conservation.WeightedDecay.of_weight (x := x) hs (Nat.zero_le 2) zero_le_one
      hc' (fun v => ?_)
    simp only [weight, pow_zero, mul_one, one_mul, abs_of_pos (P_pos _ _), le_refl]
  have hm : Measurable (entropyPartner s x) := by
    unfold entropyPartner P lam zeta B D L Phi bracket
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨.of_forall fun v => (coulomb_partner_integrable hs.1 x v).const_mul
      (P (x + s • v) v * lam s (x + s • v) v ^ 2), ?_⟩
  have hn (v w : Vel) : 0 ≤ entropyPartner s x (v,w) :=
    mul_nonneg (mul_nonneg (P_pos _ _).le (sq_nonneg _))
      (mul_nonneg (by positivity) (P_pos _ _).le)
  simp_rw [Real.norm_of_nonneg (hn _ _), integral_entropyPartner_right]
  have hi := (measurable_entropyPotential s).comp hc.measurable
  simp only [Function.comp_def] at hi
  exact (hp.decays.integrable.mul_const _).mono' hi.aestronglyMeasurable
    (.of_forall fun v => entropyPotential_le hs (x + s • v,v))

namespace Controlled

variable {ε t : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- The squared Euclidean norm of the score costs two powers of λ. -/
theorem norm_logVelocity_sq_le (ht : t ∈ Ico (0:ℝ) 1) (x v : Vel) :
    ‖logVelocity (physical ε g t x) v‖ ^ 2 ≤
      48 * C 1 ^ 2 * lam (1-t) (x + (1-t) • v) v ^ 2 := by
  let a := 4 * C 1 * lam (1-t) (x + (1-t) • v) v
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  refine le_trans (b := ∑ _ : Fin 3, a ^ 2) (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg.logVelocity_le ht x v i) 2
  · rw [Fin.sum_univ_three]
    unfold a
    exact le_of_eq (by ring)

/-- The physical velocity gradient of log f is bounded uniformly by a multiple of λ. -/
theorem norm_gradient_log_le (ht : t ∈ Ico (0:ℝ) 1) (x v : Vel) :
    ‖gradient (fun w => Real.log (physical ε g t x w)) v‖ ≤
      Real.sqrt 48 * C 1 * lam (1-t) (x + (1-t) • v) v := by
  have hc := hg.const_pos 1
  have hl := zero_le_one.trans (one_le_lam (sub_pos.mpr ht.2).le (x + (1-t) • v) v)
  rw [← logVelocity_eq_gradient ((hg.slice ht x).smooth.differentiable (by simp) v)
    (hg.positive ht x v)]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  exact hg.norm_logVelocity_sq_le ht x v

/-- A symmetric pointwise bound by the two choices of the weighted velocity. -/
theorem entropyPair_le_partner (ht : t ∈ Ico (0:ℝ) 1) (x : Vel) (z : Vel × Vel) :
    entropyPair (physical ε g t x) z ≤
      96 * (C 0 * C 1) ^ 2 * ε ^ 2 *
        (entropyPartner (1-t) x z + entropyPartner (1-t) x z.swap) := by
  obtain ⟨v,w⟩ := z
  let p := logVelocity (physical ε g t x)
  have hd : ‖p v - p w‖ ^ 2 ≤ 96 * C 1 ^ 2 *
      (lam (1-t) (x + (1-t) • v) v ^ 2 + lam (1-t) (x + (1-t) • w) w ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (p v) (p w)) 2).trans ?_
    unfold p
    linarith only [hg.norm_logVelocity_sq_le ht x v, hg.norm_logVelocity_sq_le ht x w,
      sq_nonneg (‖logVelocity (physical ε g t x) v‖ - ‖logVelocity (physical ε g t x) w‖)]
  have hb (u : Vel) := (le_abs_self _).trans (hg.physical_bound ht (x,u))
  have hf := mul_le_mul (hb v) (hb w) (hg.positive ht x w).le
    ((hg.positive ht x v).le.trans (hb v))
  have hk := (form_K_le (v-w) (p v - p w)).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  refine (mul_le_mul hf hk (form_K_nonneg _ _) ((mul_nonneg (hg.positive ht x v).le
    (hg.positive ht x w).le).trans hf)).trans_eq ?_
  simp only [entropyPartner, Prod.fst_swap, Prod.snd_swap, norm_sub_rev w v]
  ring

/-- At fixed x, exchanging v and w cancels the symmetry factor 1/2. -/
theorem localDissipation_le_potential (ht : t ∈ Ico (0:ℝ) 1) (x : Vel) :
    localDissipation (physical ε g t x) ≤ 96 * (C 0 * C 1) ^ 2 * ε ^ 2 *
      ∫ v, entropyPotential (1-t) (x + (1-t) • v,v) := by
  have hs : 1-t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hi := integrable_entropyPartner hs x
  have hj : Integrable (fun z : Vel × Vel => entropyPartner (1-t) x z.swap)
      (volume.prod volume) := hi.swap
  rw [localDissipation, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (integral_mono (hg.entropySlice ht x).integrable_pair
    ((hi.add hj).const_mul _) (hg.entropyPair_le_partner ht x)).trans_eq ?_
  rw [integral_const_mul, integral_add' hi hj, integral_prod_swap, integral_prod _ hi]
  simp_rw [integral_entropyPartner_right]
  ring

/-- The entropy production is bounded by the integral of P λ² ℐ in moving coordinates. -/
theorem dissipation_le_potential (ht : t ∈ Ico (0:ℝ) 1) :
    dissipationAt (physical ε g) t ≤ 96 * (C 0 * C 1) ^ 2 * ε ^ 2 *
      ∫ q, entropyPotential (1-t) q ∂volume.prod volume := by
  have hs : 1-t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  have hi := (measurePreserving_flight_shear (1-t)).integrable_comp_of_integrable
    (integrable_entropyPotential hs)
  simp only [Function.comp_def] at hi
  rw [← integral_flight_shear (1-t) (entropyPotential (1-t)), integral_prod _ hi,
    ← integral_const_mul]
  exact integral_mono (hg.integrable_localDissipation ht) (hi.integral_prod_left.const_mul _)
    (hg.localDissipation_le_potential ht)

/-- The direct velocity-gradient proof of the quarter-power entropy production rate. -/
theorem dissipation_gradient_bound (ht : t ∈ Ico (0:ℝ) 1) :
    0 ≤ dissipationAt (physical ε g) t ∧
    dissipationAt (physical ε g) t ≤
      (96 * (C 0 * C 1) ^ 2 * (∫ q : Phase, P q.1 q.2 ∂volume.prod volume) *
        kernelConstant) * ε ^ 2 * Lambda (1-t) ^ (1 / 4 : ℝ) := by
  have hs : 1-t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  refine ⟨dissipation_nonneg (F := fun q : Phase => physical ε g t q.1 q.2)
    (fun q => (hg.positive ht q.1 q.2).le), (hg.dissipation_le_potential ht).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (integral_entropyPotential_le hs)
    (by positivity)).trans_eq (by ring)

/-- Section 4.1. The negative entropy derivative equals the nonnegative triple
integral, bounded successively by the weighted potential and the quarter-power rate. -/
theorem entropy_production_estimate (ht : t ∈ Ico (0:ℝ) 1) :
    let R := (∫ z : Vel × Vel × Vel, entropyPair (physical ε g t z.1) z.2
      ∂volume.prod (volume.prod volume)) / 2
    let A := 96 * (C 0 * C 1) ^ 2
    HasDerivWithinAt (entropyAt (physical ε g)) (-R) (Ico 0 1) t ∧
    0 ≤ R ∧ R ≤ A * ε ^ 2 * (∫ q, entropyPotential (1-t) q ∂volume.prod volume) ∧
    A * ε ^ 2 * (∫ q, entropyPotential (1-t) q ∂volume.prod volume) ≤
      (A * (∫ q : Phase, P q.1 q.2 ∂volume.prod volume) * kernelConstant) *
        ε ^ 2 * Lambda (1-t) ^ (1 / 4 : ℝ) := by
  intro R A
  have he : R = dissipationAt (physical ε g) t := by
    unfold R
    rw [integral_prod _ (hg.integrable_entropyPair ht), ← integral_div]
    rfl
  rw [he]
  refine ⟨hg.entropy_derivative ht, (hg.dissipation_gradient_bound ht).1,
    hg.dissipation_le_potential ht, ?_⟩
  have hs : 1-t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_le_self _ ht.1⟩
  exact (mul_le_mul_of_nonneg_left (integral_entropyPotential_le hs)
    (show 0 ≤ A * ε ^ 2 by unfold A; positivity)).trans_eq (by ring)

end Controlled
end Landau
