module

public import BoltzmannBlowup.Fluid.Conclusion.Rate

/-!
# The free pulse density gap persists under collisions

The derivative error in `eq:rho` costs at most a constant times
h τ^(-1/16) on a window of length τ/2. The free discrepancy in
`eq:diff` dominates this loss. Its sign is preserved by the
homogeneous attenuation factor.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {ε T δ : ℝ} {u : Field} {H F : Gas}

private theorem axis_bound {f : Vel → ℝ} {C : ℝ} (hf : Differentiable ℝ f)
    (hc : ∀ x, |fderiv ℝ f x (axis 0)| ≤ C) (r : ℝ) :
    |f (r • axis 0) - f 0| ≤ C * |r| := by
  have hd (s : ℝ) : HasDerivAt (fun y : ℝ => f (y • axis 0))
      (fderiv ℝ f (s • axis 0) (axis 0)) s := by
    exact (hf _).hasFDerivAt.comp_hasDerivAt s
      (by simpa using ((hasDerivAt_id' s).smul_const (axis 0)))
  have he := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hd x).differentiableAt)
    (C := C) (fun x _ => by rw [(hd x).deriv,Real.norm_eq_abs]; exact hc _)
    (mem_univ 0) (mem_univ r)
  simpa only [zero_smul,sub_zero,Real.norm_eq_abs] using he

/-- A bound on the first derivative of the remainder transfers a centred density gap. -/
theorem diff_lower {f g : Vel → ℝ} {C a h : ℝ} (hh : 0 ≤ h)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hc : ∀ x, |fderiv ℝ (f - a • g) x (axis 0)| ≤ C) :
    a * Pulse.diff h g - 2 * C * h ≤ Pulse.diff h f := by
  have hd : Differentiable ℝ (f - a • g) :=
    (hf.differentiable (by simp)).sub ((hg.differentiable (by simp)).const_smul a)
  have h₁ := (abs_le.mp (axis_bound hd hc h)).2
  have h₂ := (abs_le.mp (axis_bound hd hc (-h))).2
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_smul,abs_neg,abs_of_nonneg hh] at h₁ h₂
  unfold Pulse.diff
  linarith only [h₁,h₂]

/-- Uniform bound on the cost of the remainder on the whole time window. -/
theorem scale_bound {t τ : ℝ} (hp : 0 < τ) (hτ : τ ≤ 1)
    (ht : T-t ∈ Icc (τ/2) τ) :
    timeScale T t ^ (-(1:ℝ)/16) ≤ ((1:ℝ)/2) ^ (-(1:ℝ)/16) * τ ^ (-(1:ℝ)/16) := by
  rw [← Real.mul_rpow (by norm_num) hp.le]
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  unfold timeScale
  rw [one_div,inv_mul_eq_div]
  exact le_min (by linarith) (ht.1.trans (le_abs_self _))

/-- Preservation of the second-difference windows of the density. -/
theorem Current.Output.gap (h : Current.Output ε T u H F) (hT : 0 < T)
    (hh : Pulse.Output ε T u true δ H) : Pulse.DensityGap T F := by
  obtain ⟨C,hC,hd⟩ := h.density
  let K := ((1:ℝ)/2) ^ (-(1:ℝ)/16)
  obtain ⟨r,τ,D,hpos,hr,hτ,h₂,h₁,hscale,hmargin,he⟩ := hh.gap rfl
  refine ⟨r,τ,fun n => D n/2,fun n => ⟨(hpos n).1,(hpos n).2.1,half_pos (hpos n).2.2⟩,
    hr,hτ,?_,?_,hscale,?_,?_⟩
  · have hp := h₂.const_mul 2
    rw [mul_zero] at hp
    exact hp.congr' (.of_forall fun n => by dsimp; rw [← mul_div_assoc (τ n)]; ring)
  · have hp := h₁.const_mul 2
    rw [mul_zero] at hp
    exact hp.congr' (.of_forall fun n => by dsimp; ring)
  · have hp := hmargin.const_mul 2
    rw [mul_zero] at hp
    exact hp.congr' (.of_forall fun n => by dsimp; ring)
  have hw := h₁.const_mul (2*C*K)
  rw [mul_zero] at hw
  filter_upwards [he,hτ.eventually_lt_const hT,hτ.eventually_lt_const zero_lt_one,
    hw.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with n hn ht₁ ht₂ hw'
  intro t ht
  obtain ⟨hp,hp',hp''⟩ := hpos n
  have htt : t ∈ Ico 0 T := ⟨by linarith only [ht.2,ht₁],by linarith only [ht.1,hp']⟩
  have hl : 1 ≤ Perturb.leading ε T t :=
    Real.one_le_exp (div_nonneg (sub_nonneg.mpr htt.2.le) (sq_nonneg _))
  have ha := (hn t ht).trans (le_mul_of_one_le_left (hp''.le.trans (hn t ht)) hl)
  have hb := diff_lower hp.le (h.smooth _ htt) (hh.rho_smooth _ htt.2) (fun x => hd t htt x 0)
  have hc := mul_le_mul_of_nonneg_left (scale_bound hp' ht₂.le ht)
    (show 0 ≤ 2*C*r n by positivity)
  change 2*C*K * (r n * τ n ^ (-(1:ℝ)/16) / D n) < 1/2 at hw'
  rw [← mul_div_assoc,div_lt_iff₀ hp''] at hw'
  unfold K at hw'
  linarith only [ha,hb,hc,hw']

end BoltzmannBlowup.Fluid
