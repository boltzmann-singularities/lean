module

public import BoltzmannBlowup.Fluid.Statement
public import BoltzmannBlowup.Fluid.External.Rate
public import BoltzmannBlowup.Fluid.Current.Output

/-!
# The two-sided growth rate of the unprojected current

The upper bound comes from a finite net of profiles and the lower bound
from the positive lower limit in `eq:profile`. The error in X tends to
zero at fixed Knudsen number. Undoing the dilation gives `eq:match`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {ε T : ℝ} {u J : Field} {H F : Gas}

/-- Times sufficiently close to T from below lie in the physical interval. -/
theorem eventually_before (hT : 0 < T) : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hT)]
    with t ht ht' using ⟨le_of_lt ht',ht⟩

/-- Uniform X bound on the profiles with r equal to the focusing scale. -/
theorem Profile.centered_bound (h : Profile T u) (hT : 0 < T) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T, xNorm (rescale (ell T t) (u t)) ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.norm_bound
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ell_mem hT, eventually_before hT] with t hr ht
  rw [← profilePath_one u ht.2.le]
  exact hb _ hr _ (by norm_num [profileWindow])

/-- Transfer an upper bound to a field asymptotic to the prescribed velocity. -/
theorem Profile.asymptotic_bound (h : Profile T u) (hT : 0 < T)
    (hm : ∀ t ∈ Ico 0 T, MemX (J t))
    (he : Tendsto (fun t => xNorm (rescale (ell T t) (J t-u t))) (𝓝[<] T) (𝓝 0)) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T, xNorm (rescale (ell T t) (J t)) ≤ C := by
  obtain ⟨C,hC,hb⟩ := h.centered_bound hT
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [eventually_before hT,hb,he.eventually_lt_const zero_lt_one] with t ht hb' h'
  have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  rw [rescale_sub] at h'
  have hg := (le_abs_self _).trans (xNorm_sub_bound ((hm _ ht).rescale hr)
    ((h.mem _ ht).rescale hr))
  linarith only [hg,hb',h']

/-- Every asymptotically matching field has the required gradient growth. -/
theorem Profile.rate (h : Profile T u) (hT : 0 < T)
    (hm : ∀ t ∈ Ico 0 T, MemX (J t))
    (he : Tendsto (fun t => xNorm (rescale (ell T t) (J t-u t))) (𝓝[<] T) (𝓝 0)) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[<] T,
      c * (T-t) ^ (-(1:ℝ)/4) ≤ gradNorm (J t) ∧
        gradNorm (J t) ≤ C * (T-t) ^ (-(1:ℝ)/4) := by
  obtain ⟨C,hC,hb⟩ := h.asymptotic_bound hT hm he
  obtain ⟨c,hc,hl⟩ := h.lower
  refine ⟨c/2,half_pos hc,C,hC,?_⟩
  filter_upwards [eventually_before hT,hb,hl,he.eventually_lt_const (half_pos hc)]
    with t ht hu h₀ h₁
  have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hd := gradNorm_sub_bound ((hm _ ht).rescale hr) ((h.mem _ ht).rescale hr)
  rw [gradNorm_rescale (hm _ ht) hr, gradNorm_rescale (h.mem _ ht) hr] at hd
  rw [rescale_sub] at h₁
  have h₂ := (gradNorm_le_xNorm _).trans hu
  rw [gradNorm_rescale (hm _ ht) hr] at h₂
  rw [neg_div,Real.rpow_neg (sub_nonneg.mpr ht.2.le),← sqrt_ell_eq ht.2.le,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hr),
    le_div_iff₀ (Real.sqrt_pos.mpr hr)]
  constructor
  · linarith only [h₀,h₁,(abs_le.mp hd).1]
  · rwa [mul_comm] at h₂

/-- The first moment comparison implies part (iii) of Theorem 1. -/
theorem Current.Output.matches (h : Current.Output ε T u H F)
    (hT : 0 < T) (hu : Profile T u) : Matches ε T u F :=
  ⟨h.mem,h.matching,hu.rate hT h.mem h.matching⟩

end BoltzmannBlowup.Fluid
