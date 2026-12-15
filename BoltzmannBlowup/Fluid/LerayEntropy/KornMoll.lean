module

public import BoltzmannBlowup.Fluid.LerayEntropy.KornConvolution
public import BoltzmannBlowup.Fluid.LerayEntropy.WeakContraction

/-!
# Mollification in space alone

The square integrability of a field on each time slab in Remark 4
of `sec:conclude` suffices for a measurable approximation by spatially
smooth fields. The norm does not increase on any slab, and the
approximations converge weakly there.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.LerayEntropy.Korn

open Pressure (D D_comm smooth_D)

open Averaging
open ContinuousLinearMap (lsmul)

/-- A spatial smoothing with time as a parameter. -/
def spatial (k : Vel → ℝ) (f : ST → ℝ) (z : ST) :=
  blend k (fun y => f (z.1,y)) z.2

/-- A fixed approximate identity. -/
def bump (n : ℕ) : ContDiffBump (0 : Vel) :=
  let r := 1 / ((n:ℝ) + 1)
  have hr : 0 < r := by unfold r; positivity
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

/-- The normalized compactly supported kernels. -/
def kernel (n : ℕ) : Vel → ℝ := (bump n).normed volume

/-- The mollifiers are smooth with compact support. -/
theorem kernel_test (n : ℕ) : Kernel (kernel n) :=
  ⟨(bump n).contDiff_normed,(bump n).hasCompactSupport_normed⟩

/-- Each mollifier integrates to one in absolute value. -/
theorem kernel_mass (n : ℕ) : (∫ y, |kernel n y|) = 1 := by
  have hn (y : Vel) : 0 ≤ kernel n y := (bump n).nonneg_normed y
  simp_rw [abs_of_nonneg (hn _)]
  exact (bump n).integral_normed

variable {k f : Vel → ℝ} {g : ST → ℝ} {μ : Measure ℝ} [SFinite μ]

/-- Almost everywhere pointwise convergence of the spatial convolutions. -/
theorem blend_tendsto (hf : MemLp f 2 volume) :
    ∀ᵐ x, Tendsto (fun n => blend (kernel n) f x) atTop (𝓝 (f x)) := by
  have ht : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : ∀ᶠ n in atTop, (bump n).rOut ≤ 2 * (bump n).rIn :=
    .of_forall fun n => by simp [bump]; linarith
  have he (n) : blend (kernel n) f =
      convolution ((bump n).normed volume) f (lsmul ℝ ℝ) volume := by
    rw [← convolution_flip]
    funext x
    refine integral_congr_ae <| ae_of_all _ fun y => ?_
    exact mul_comm _ _
  simp_rw [he]
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht hs
    (hf.locallyIntegrable (by norm_num))

/-- Measurability of a spatial convolution on space-time. -/
theorem Kernel.meas (hk : Kernel k) (hg : Measurable g) : Measurable (spatial k g) := by
  have hm : Measurable (fun p : ST × Vel => g (p.1.1,p.2) * k (p.1.2-p.2)) :=
    (hg.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hk.smooth.continuous.measurable.comp (measurable_fst.snd.sub measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Square-integrable slices outside a null set of times. -/
theorem slice_mem (hg : Measurable g) (hi : MemLp g 2 (μ.prod volume)) :
    ∀ᵐ t ∂μ, MemLp (fun y => g (t,y)) 2 volume := by
  filter_upwards [hi.integrable_sq.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq (hg.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ht

/-- The L² bound on a spatial smoothing persists for the full product measure. -/
theorem Kernel.slab_bound (hk : Kernel k) (hg : Measurable g)
    (hi : MemLp g 2 (μ.prod volume)) {K : ℝ} (hK : 0 < K) (hb : (∫ y, |k y|) ≤ K) :
    MemLp (spatial k g) 2 (μ.prod volume) ∧
      (∫ z, spatial k g z ^ 2 ∂μ.prod volume) ≤ K^2 * ∫ z, g z ^ 2 ∂μ.prod volume := by
  have hm := hk.meas hg
  have ha := Moments.integrate_bounds (u := fun z => spatial k g z ^ 2)
    (hm.pow_const _).aestronglyMeasurable (fun _ => sq_nonneg _)
    (hi.integrable_sq.integral_prod_left.const_mul (K^2)) (by
      filter_upwards [slice_mem hg hi] with t ht
      obtain ⟨hj,hj'⟩ := hk.bound ht hK hb
      exact ⟨hj.integrable_sq,hj'⟩)
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ha.1,ha.2.trans_eq ?_⟩
  rw [integral_const_mul,integral_prod _ hi.integrable_sq]

/-- A spatial smoothing is square integrable on each slab. -/
theorem Kernel.slab_mem (hk : Kernel k) (hg : Measurable g)
    (hi : MemLp g 2 (μ.prod volume)) : MemLp (spatial k g) 2 (μ.prod volume) :=
  (hk.slab_bound hg hi (lt_max_of_lt_left (show (0:ℝ) < 1 by norm_num))
    (le_max_right _ _)).1

/-- Normalized spatial convolution is an L² contraction. -/
theorem contraction (hg : Measurable g) (hi : MemLp g 2 (μ.prod volume)) (n : ℕ) :
    MemLp (spatial (kernel n) g) 2 (μ.prod volume) ∧
      (∫ z, spatial (kernel n) g z ^ 2 ∂μ.prod volume) ≤ ∫ z, g z ^ 2 ∂μ.prod volume := by
  simpa only [one_pow,one_mul] using
    (kernel_test n).slab_bound hg hi zero_lt_one (kernel_mass n).le

/-- The spatial smoothings converge weakly on each time slab. -/
theorem spatial_weak (hg : Measurable g) (hi : MemLp g 2 (μ.prod volume)) :
    Weak (μ.prod volume) (fun n => spatial (kernel n) g) g := by
  refine weak_of_contraction hi (fun n => (contraction hg hi n).1)
    (fun n => (contraction hg hi n).2) ?_
  have hm : MeasurableSet {z | Tendsto (fun n => spatial (kernel n) g z - g z)
      atTop (𝓝 0)} :=
    measurableSet_tendsto _ (fun n => ((kernel_test n).meas hg).sub hg)
  have ht : ∀ᵐ z ∂μ.prod volume, Tendsto (fun n => spatial (kernel n) g z - g z)
      atTop (𝓝 0) := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [slice_mem hg hi] with t ht
    filter_upwards [blend_tendsto ht] with y hy
    simpa only [sub_self,spatial] using hy.sub_const (g (t,y))
  filter_upwards [ht] with z hz
  simpa only [sub_add_cancel,zero_add] using hz.add_const (g z)

end BoltzmannBlowup.Fluid.LerayEntropy.Korn
