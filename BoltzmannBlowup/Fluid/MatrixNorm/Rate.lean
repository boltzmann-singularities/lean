module

public import BoltzmannBlowup.Fluid.MatrixNorm.Basic
public import BoltzmannBlowup.Fluid.CompactProfile.Liminf
public import BoltzmannBlowup.Fluid.External.Rate

/-!
# Growth and divergence of the gradient at the focus

For Theorem 1 (iii), `eq:match`, `QuarterRate.matrix` transfers the
two-sided power law to the Euclidean gradient norm. Theorem
`tendsto_of_scaled_lower` gives divergence directly from the lower
bound in (H), `eq:profile`. The upper estimate needed for the full
two-sided law of the target follows from compactness.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.MatrixNorm

open Rough CompactProfile

variable {T : ℝ} {f : ℝ → ℝ} {a : ℝ → Data}

/-- Two-sided growth at the rate (T−t) to the power −1/4. -/
def QuarterRate (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
    c * (T-t) ^ (-(1:ℝ)/4) ≤ f t ∧ f t ≤ C * (T-t) ^ (-(1:ℝ)/4)

/-- Divergence of the comparison scale as time increases to the focus. -/
theorem quarter_tendsto_atTop (T : ℝ) :
    Tendsto (fun t => (T-t) ^ (-(1:ℝ)/4)) (𝓝[<] T) atTop := by
  have ht : Tendsto (fun t => T-t) (𝓝[<] T) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa only [sub_self, id_eq] using
        (tendsto_const_nhds (x := T)).sub
          (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio T) (a := T)))
    · filter_upwards [self_mem_nhdsWithin] with t h using sub_pos.mpr h
  exact (tendsto_rpow_neg_nhdsGT_zero (show -(1:ℝ)/4 < 0 by norm_num)).comp ht

/-- The lower inequality in the two-sided law forces divergence. -/
theorem QuarterRate.tendsto_atTop (h : QuarterRate T f) :
    Tendsto f (𝓝[<] T) atTop := by
  obtain ⟨c,hc,_,_,hb⟩ := h
  exact tendsto_atTop_mono' _ (hb.mono fun _ hx => hx.1)
    ((quarter_tendsto_atTop T).const_mul_atTop hc)

/-- A positive rescaled lower bound alone gives divergence. No upper
bound or compactness is used. -/
theorem tendsto_of_scaled_lower
    (hl : ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (ell T t) * f t) :
    Tendsto f (𝓝[<] T) atTop := by
  obtain ⟨c,hc,h⟩ := hl
  refine tendsto_atTop_mono' _ ?_ ((quarter_tendsto_atTop T).const_mul_atTop hc)
  filter_upwards [h,self_mem_nhdsWithin] with t he ht
  change t < T at ht
  have hp : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  rw [neg_div,Real.rpow_neg (sub_nonneg.mpr ht.le),← sqrt_ell_eq ht.le,
    ← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos.mpr hp),mul_comm (f t)]
  exact he

/-- Boundedness and nonvanishing at the focusing scale give the
two-sided power law in the original variables. -/
theorem rate_of_scaled_bounds
    (hl : ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (ell T t) * f t)
    (hu : ∃ C, ∀ᶠ t in 𝓝[<] T, Real.sqrt (ell T t) * f t ≤ C) :
    QuarterRate T f := by
  obtain ⟨c,hc,h⟩ := hl
  obtain ⟨C,hC⟩ := hu
  refine ⟨c,hc,max C 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  filter_upwards [h,hC,self_mem_nhdsWithin] with t he hb ht
  change t < T at ht
  have hp : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  rw [neg_div,Real.rpow_neg (sub_nonneg.mpr ht.le),← sqrt_ell_eq ht.le,
    ← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos.mpr hp),
    le_div_iff₀ (Real.sqrt_pos.mpr hp),mul_comm (f t)]
  exact ⟨he,hb.trans (le_max_left _ _)⟩

/-- Changing from the sum to the Euclidean matrix norm keeps the
upper constant and divides the lower constant by √3. -/
theorem QuarterRate.matrix (h : QuarterRate T (fun t => grad (a t)))
    (hm : ∀ᶠ t in 𝓝[<] T, FiniteX (a t)) :
    QuarterRate T (fun t => homogeneous (a t).2) := by
  obtain ⟨c,hc,C,hC,he⟩ := h
  refine ⟨c / Real.sqrt 3,by positivity,C,hC,?_⟩
  filter_upwards [he,hm] with t hr ht
  refine ⟨?_,(homogeneous_le_grad ht).trans hr.2⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm (homogeneous _)]
  exact hr.1.trans (grad_le_homogeneous ht)

/-- Divergence of the sum of column norms entails divergence of the
Euclidean matrix norm whenever the columns are eventually in L². -/
theorem homogeneous_tendsto_atTop (h : Tendsto (fun t => grad (a t)) (𝓝[<] T) atTop)
    (hm : ∀ᶠ t in 𝓝[<] T, FiniteX (a t)) :
    Tendsto (fun t => homogeneous (a t).2) (𝓝[<] T) atTop := by
  refine tendsto_atTop_mono' _ ?_ (h.atTop_mul_const (show 0 < (Real.sqrt 3)⁻¹ by positivity))
  filter_upwards [hm] with t ht
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (homogeneous _)]
  exact grad_le_homogeneous ht

end BoltzmannBlowup.Fluid.MatrixNorm
