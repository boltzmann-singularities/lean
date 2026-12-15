module

public import BoltzmannBlowup.Fluid.FocusTrace.Endpoint
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Time regularity at the central trace

In the concentrating branch of `th:main` (iv), bounded gain at zero
velocity makes the density asymptotically proportional to the negative
time derivative. The two-sided derivative estimate determines the exact
order of the increment between the solution and its value at the trace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace BoltzmannBlowup.Fluid.FocusTrace

variable {ε T U B p : ℝ} {F : Gas} {f : ℝ → ℝ}

/-- Two-sided bounds for the left increment at a terminal time, of
positive order strictly below one. -/
def Cusp (T q : ℝ) (f : ℝ → ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
    c * (T-t)^q ≤ f t - f T ∧ f t - f T ≤ C * (T-t)^q

/-- Larger Hölder exponents fail, with the associated quotient tending
to positive infinity through all sufficiently late times. -/
theorem Cusp.sharp (h : Cusp T p f) {q : ℝ} (hq : p < q) :
    Tendsto (fun t => (f t - f T) / (T-t)^q) (𝓝[<] T) atTop := by
  obtain ⟨_,_,c,hc,C,hC,hh⟩ := h
  refine Law.tendsto (p := q-p) ⟨sub_pos.mpr hq,c,hc,C,hC,?_⟩
  filter_upwards [self_mem_nhdsWithin,hh] with t ht hb
  have hs : 0 < T-t := sub_pos.mpr ht
  rw [neg_sub,Real.rpow_sub hs,← mul_div_assoc,← mul_div_assoc]
  have h₀ := (Real.rpow_pos_of_pos hs q).le
  exact ⟨div_le_div_of_nonneg_right hb.1 h₀,div_le_div_of_nonneg_right hb.2 h₀⟩

/-- Cauchy's mean value theorem against the exact power (T−t)^(1−p)
turns a derivative rate into a two-sided increment estimate. -/
theorem Law.increment (h : Law T p (fun t => -deriv f t)) (hp : p < 1)
    (hc : ContinuousOn f (Icc 0 T)) (hd : DifferentiableOn ℝ f (Ioo 0 T))
    (hT : 0 < T) : Cusp T (1-p) f := by
  obtain ⟨hp',c,hc',C,hC,hh⟩ := h
  have hq := sub_pos.mpr hp
  refine ⟨hq,by linarith only [hp'],c/(1-p),div_pos hc' hq,C/(1-p),div_pos hC hq,?_⟩
  obtain ⟨a,ha,hb⟩ := (nhdsLT_basis T).eventually_iff.mp hh
  filter_upwards [eventually_before hT,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
    with t ht hat
  let g (s : ℝ) := (T-s)^(1-p)
  have hg : Continuous g := (continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hq.le)
  have hg' (x : ℝ) (hx : x ∈ Ioo t T) :
      HasDerivAt g (-(1-p) * (T-x)^(-p)) x := by
    have he := (((hasDerivAt_id' x).const_sub T).rpow_const
      (Or.inl (sub_pos.mpr hx.2).ne' : T-x ≠ 0 ∨ 1 ≤ 1-p))
    simpa only [g,neg_mul,one_mul,show 1-p-1 = -p by ring] using he
  have hdf (x : ℝ) (hx : x ∈ Ioo t T) : HasDerivAt f (deriv f x) x :=
    (hd.differentiableAt (Ioo_mem_nhds (ht.1.trans_lt hx.1) hx.2)).hasDerivAt
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) ht.2
    (hc.mono (Icc_subset_Icc_left ht.1)) hdf g (fun x => -(1-p) * (T-x)^(-p))
    hg.continuousOn hg'
  have hz : g T = 0 := by simp only [g,sub_self,Real.zero_rpow hq.ne']
  rw [hz,zero_sub] at he
  have hu := hb (show x ∈ Ioo a T from ⟨lt_trans hat hx.1,hx.2⟩)
  have hy : 0 < g t := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
  have hx' := Real.rpow_pos_of_pos (sub_pos.mpr hx.2) (-p)
  change c/(1-p) * g t ≤ _ ∧ _ ≤ C/(1-p) * g t
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hq,le_div_iff₀ hq]
  constructor
  · apply le_of_mul_le_mul_right _ hx'
    linarith only [he,mul_le_mul_of_nonneg_left hu.1 hy.le]
  · apply le_of_mul_le_mul_right _ hx'
    linarith only [he,mul_le_mul_of_nonneg_left hu.2 hy.le]

private theorem centre_continuous (hf : Mild.Solution ε T U B F) (hU : T ≤ U) :
    ContinuousOn (fun s => F s 0 0) (Icc 0 T) :=
  hf.continuous.comp (f := fun s : ℝ => (s,0,0)) (by fun_prop)
    (fun s hs => ⟨⟨hs.1,hs.2.trans hU⟩,trivial⟩)

/-- The increment at zero velocity has the precise exponent complementary
to the density growth rate. -/
theorem Result.cusp (h : Result T false F) (hT : 0 < T) (hU : T ≤ U)
    (hf : Mild.Solution ε T U B F) :
    Cusp T (1-1/(256*Pulse.α)) (fun t => F t 0 0) := by
  have hp : 1/(256*Pulse.α) < 1 := by norm_num [Pulse.α,Pulse.κ,Pulse.β]
  exact h.concentration_rates.2.increment hp (centre_continuous hf hU)
    (fun t ht => (zero_velocity_equation hf hU ht 0).differentiableAt.differentiableWithinAt) hT

/-- The leading coefficient relating the negative time derivative to the
density is the trace value divided by ε². -/
theorem Result.loss_ratio (h : Result T false F) (hT : 0 < T) (hU : T ≤ U) (hB : 0 ≤ B)
    (hf : Mild.Solution ε T U B F) :
    Tendsto (fun t => -deriv (fun s => F s 0 0) t / rho F t 0)
      (𝓝[<] T) (𝓝 (F T 0 0 / ε^2)) := by
  have hr := h.density.tendsto
  have hv : Tendsto (fun t => F t 0 0) (𝓝[<] T) (𝓝 (F T 0 0)) := by
    refine ((centre_continuous hf hU) T ⟨hT.le,le_rfl⟩).mono_left ?_
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      ((eventually_before hT).mono fun _ ht => ⟨ht.1,ht.2.le⟩))
  obtain ⟨C,_,hC⟩ := gainZero_uniform hf hB
  have hg : Tendsto (fun t => gainZero F t 0 / rho F t 0) (𝓝[<] T) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => C * (rho F t 0)⁻¹) ?_ ?_
    · filter_upwards [eventually_before hT,hr.eventually (eventually_gt_atTop 0)] with t ht hp
      rw [Real.norm_eq_abs,div_eq_mul_inv,abs_mul,abs_of_pos (inv_pos.mpr hp)]
      exact mul_le_mul_of_nonneg_right (hC _ ⟨ht.1,ht.2.le.trans hU⟩ 0) (inv_pos.mpr hp).le
    simpa only [Pi.inv_apply,mul_zero] using hr.inv_tendsto_atTop.const_mul C
  have hu := (hv.sub hg).div_const (ε^2)
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT),
    hr.eventually (eventually_gt_atTop 0)] with t ht ht' hp
  rw [(zero_velocity_equation hf hU ⟨ht',ht⟩ 0).deriv]
  have hρ : rho F t 0 ≠ 0 := hp.ne'
  simp only [div_eq_mul_inv]
  field_simp
  ring

end BoltzmannBlowup.Fluid.FocusTrace
