module

public import BoltzmannBlowup.Fluid.Space.Paths
public import BoltzmannBlowup.Fluid.Space.Rescale

/-!
# Self-similar examples for the profile hypothesis

For Remark 2 and `eq:profile`, the prescribed profile need not solve
the fluid equation. A nonzero smooth compactly supported solenoidal
field gives an example at every focusing time. Its rescaled paths
are all identical, so a singleton is a finite net at every accuracy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Example

variable {T t r : ℝ} {Φ : Vel → Vel}

/-- The velocity profile obtained from a fixed spatial field. -/
def selfSimilar (T : ℝ) (Φ : Vel → Vel) : Field :=
  fun t => rescale (ell T t)⁻¹ Φ

/-- The gradient seminorm of a nonzero smooth field in X is strictly positive. -/
theorem gradient_pos (hm : MemX Φ) (h₀ : Φ ≠ 0) : 0 < gradNorm Φ := by
  obtain ⟨C,hC,h⟩ := sobolev_X
  have h₁ : eLpNorm Φ 6 volume ≠ 0 := by
    intro he
    exact h₀ ((Continuous.ae_eq_iff_eq volume hm.1.continuous continuous_zero).mp
      ((eLpNorm_eq_zero_iff (by norm_num)).mp he))
  have h₂ := ENNReal.toReal_pos h₁ hm.2.1.eLpNorm_ne_top
  have h₃ : xNorm Φ ≤ C * gradNorm Φ := h Φ hm
  exact pos_of_mul_pos_right
    ((add_pos_of_pos_of_nonneg h₂ (gradNorm_nonneg Φ)).trans_le h₃) hC.le

/-- The spatial dilation and temporal substitution cancel the choice of input scale. -/
theorem selfSimilar_path (T : ℝ) (Φ : Vel → Vel) (hr : 0 < r) (s : ℝ) :
    profilePath T (selfSimilar T Φ) r s = rescale (Real.sqrt s)⁻¹ Φ := by
  rw [profilePath,selfSimilar,rescale_rescale,ell,sub_sub_cancel,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,mul_inv,mul_inv_cancel_left₀ hr.ne']

/-- Continuity of the common rescaled path in the profile norm. -/
theorem path_continuous (T : ℝ) (hm : MemX Φ) (hr : 0 < r)
    {s : ℝ} (hs : s ∈ profileWindow) :
    Tendsto (fun t => xNorm (profilePath T (selfSimilar T Φ) r t -
      profilePath T (selfSimilar T Φ) r s)) (𝓝[profileWindow] s) (𝓝 0) := by
  have h : 0 < Real.sqrt s := Real.sqrt_pos.mpr (lt_of_lt_of_le (by norm_num) hs.1)
  have ht : Tendsto (fun t => (Real.sqrt t)⁻¹) (𝓝[profileWindow] s) (𝓝 (Real.sqrt s)⁻¹) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).sqrt.inv₀ h.ne'
  simp only [selfSimilar_path T Φ hr]
  exact (hm.rescale_limit ht (inv_pos.mpr h)).tendsto

/-- Equality in the lower rate condition before the focusing time. -/
theorem selfSimilar_rate (hm : MemX Φ) (ht : t < T) :
    Real.sqrt (ell T t) * gradNorm (selfSimilar T Φ t) = gradNorm Φ := by
  have he : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht)
  rw [selfSimilar,gradNorm_rescale hm (inv_pos.mpr he),Real.sqrt_inv,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr he).ne']

/-- Every nonzero solenoidal X profile gives an example for Remark 2. -/
theorem profile_of_memX (hT : 0 < T) (hm : MemX Φ) (hd : solenoidal Φ) (h₀ : Φ ≠ 0) :
    Profile T (selfSimilar T Φ) := by
  refine ⟨?_,?_,fun _ hr _ hs => path_continuous T hm hr.1 hs,?_,?_⟩
  · intro t ht
    exact hm.rescale (inv_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr ht.2)))
  · exact fun _ _ => solenoidal_rescale hm hd _
  · intro δ hδ
    let r := Real.sqrt T / 4
    have hr : r ∈ scaleRange T := by
      have h := Real.sqrt_pos.mpr hT
      exact ⟨by unfold r; positivity,by unfold r; linarith⟩
    refine ⟨{r},fun s hs => (Finset.mem_singleton.mp hs).symm ▸ hr,fun a ha => ?_⟩
    refine ⟨r,Finset.mem_singleton_self r,fun s _ => ?_⟩
    rw [selfSimilar_path _ _ ha.1,selfSimilar_path _ _ hr.1,sub_self,xNorm_zero]
    exact hδ.le
  · refine ⟨gradNorm Φ,gradient_pos hm h₀,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (selfSimilar_rate hm ht).ge

/-- In particular the compact smooth fields of Remark 2 satisfy (H). -/
theorem selfSimilar_profile (hT : 0 < T) (hs : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hd : solenoidal Φ) (h₀ : Φ ≠ 0) : Profile T (selfSimilar T Φ) :=
  profile_of_memX hT (memX_of_compact hs hc) hd h₀

end BoltzmannBlowup.Fluid.Example
