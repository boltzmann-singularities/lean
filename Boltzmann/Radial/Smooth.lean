module

public import Boltzmann.Estimates
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Joint regularity for integration against phase tests

For the last paragraph of §2, Theorem 1 (`theo:main`) (i) provides joint smoothness
before time one. `SmoothOffFocus.contDiffOn_slabD` proves this also for
the time derivatives, retaining the right derivatives at time zero.
`PhaseRegular.continuousOn_slabD` supplies the continuity at time one
needed to integrate `eq:blow`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter
open scoped Topology ContDiff

variable {f : Gas} {k i : ℕ}

/-- Joint continuity of the time derivatives through order `k` on the closed slab. -/
theorem PhaseRegular.continuousOn_slabD (hf : PhaseRegular k f) (hi : i ≤ k) :
    ContinuousOn (fun z : ℝ × Vel × Vel => slabD i f z.1 z.2.1 z.2.2)
      (Icc 0 2 ×ˢ univ) := by
  have h := (continuousMultilinearCurryFin0 ℝ (Vel × Vel) ℝ).continuous.comp_continuousOn
    (hf.joint i hi 0)
  refine h.congr fun z _ => ?_
  simp only [Function.comp_apply, continuousMultilinearCurryFin0_apply,
    phaseD, iteratedFDeriv_zero_apply]

/-- Time differentiation across the focus up to the order guaranteed by `eq:approx`. -/
theorem PhaseRegular.hasDerivAt_slabD (hf : PhaseRegular k f) (hi : i < k)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) (x v : Vel) :
    HasDerivAt (fun s => slabD i f s x v) (slabD (i + 1) f t x v) t := by
  have h := (hf.time x v).differentiableOn_iteratedDerivWithin
    (m := i) (by exact_mod_cast hi) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2))
  rw [slabD, iteratedDerivWithin_succ]
  exact (h t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private theorem before_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Ico (0 : ℝ) 1 ∈ 𝓝[Icc 0 2] t := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with x hx hx'
  exact ⟨hx.1, hx'⟩

private theorem before_subset : Ico (0 : ℝ) 1 ⊆ (Icc 0 2 \ {1}) := by
  intro t ht
  exact ⟨⟨ht.1, ht.2.le.trans (by norm_num)⟩, ht.2.ne⟩

private theorem before_deriv {g : Gas}
    (hg : ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2)
      (Ico 0 1 ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (x v : Vel) :
    HasDerivWithinAt (fun y => g y x v)
      (fderivWithin ℝ (fun z : ℝ × Vel × Vel => g z.1 z.2.1 z.2.2)
        (Ico 0 1 ×ˢ univ) (t, x, v) (1, 0)) (Icc 0 2) t := by
  have hd := (hg.differentiableOn (by simp) (t, x, v) ⟨ht, mem_univ _⟩).hasFDerivWithinAt
  have hpair := ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (x, v))).hasDerivWithinAt
    (s := Ico (0 : ℝ) 1)
  have hmap : MapsTo (fun s : ℝ => (s, x, v)) (Ico 0 1) (Ico 0 1 ×ˢ univ) :=
    fun _ h => ⟨h, mem_univ _⟩
  exact (hd.comp_hasDerivWithinAt t hpair hmap).mono_of_mem_nhdsWithin
    (before_mem ht)

/-- The joint smoothness of all one-sided time derivatives before the focus, including
the initial time. The derivative within the slab is computed by differentiating in
the direction `(1,0,0)` of the product space. -/
theorem SmoothOffFocus.contDiffOn_slabD (hf : SmoothOffFocus f) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Vel × Vel => slabD i f z.1 z.2.1 z.2.2)
      (Ico 0 1 ×ˢ univ) := by
  induction i with
  | zero =>
    rw [slabD_zero]
    exact ContDiffOn.mono hf (prod_mono_left before_subset)
  | succ i ih =>
    have h := ((contDiffOn_infty_iff_fderivWithin
      ((uniqueDiffOn_Ico 0 1).prod uniqueDiffOn_univ)).mp ih).2
    refine (h.clm_apply (contDiffOn_const (c := (1, 0)))).congr fun z hz => ?_
    simp only [slabD, iteratedDerivWithin_succ]
    exact (before_deriv ih hz.1 z.2.1 z.2.2).derivWithin
      (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) z.1 (before_subset hz.1).1)

/-- Classical differentiation of all orders at interior times before the focus. -/
theorem SmoothOffFocus.hasDerivAt_slabD (hf : SmoothOffFocus f) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x v : Vel) :
    HasDerivAt (fun s => slabD i f s x v) (slabD (i + 1) f t x v) t := by
  have ht' := Ioo_subset_Ico_self ht
  have hd := before_deriv (hf.contDiffOn_slabD i) ht' x v
  have he := hd.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) t
    (before_subset ht').1)
  have hmem : Icc (0 : ℝ) 2 ∈ 𝓝 t := Icc_mem_nhds ht.1 (ht.2.trans (by norm_num))
  simpa only [slabD, iteratedDerivWithin_succ] using (hd.hasDerivAt hmem).congr_deriv he.symm

/-- Interior time derivatives agree with the one-sided slab convention at every order
strictly before time one. -/
theorem SmoothOffFocus.slabD_eq (hf : SmoothOffFocus f) (i : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x v : Vel) :
    slabD i f t x v = timeD i f t x v := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have he : (fun s => timeD i f s x v) =ᶠ[𝓝 t] (fun s => slabD i f s x v) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (ih hs).symm
    have hd := ((hf.hasDerivAt_slabD i ht x v).congr_of_eventuallyEq he).deriv
    simpa only [timeD, iteratedDeriv_succ] using hd.symm

end Boltzmann
