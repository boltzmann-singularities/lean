module

public import Landau.Joint.Domination
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# All joint derivatives under the integral

At positive time the differentiated kernel integral is obtained by
dominated differentiation. The same formula holds at time zero by
continuity of the two integrals up to that face. We then iterate the
argument for (2.1) (`eq:g`) in §3.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology

namespace Landau.Joint

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : Vel → E →L[ℝ] F} {f : Space → E} {D : Space → Space →L[ℝ] E}

/-- Continuously extending derivatives to the initial face. The terminal
face at t = 1 is avoided by first restricting to a smaller slab. -/
theorem extend_initial (hf : ContinuousOn f domain) (hD : ContinuousOn D domain)
    (hd : ∀ z ∈ domain, 0 < z.1 → HasFDerivAt f (D z) z)
    (z : Space) (hz : z ∈ domain) : HasFDerivWithinAt f (D z) domain z := by
  obtain ⟨T, hzT, hT⟩ := exists_between hz.1.2
  have hT₀ := hz.1.1.trans_lt hzT
  let U : Set Space := Ioo 0 T ×ˢ univ
  have hc : closure U = Icc 0 T ×ˢ univ := by
    rw [show U = Ioo 0 T ×ˢ univ from rfl, closure_prod_eq, closure_Ioo hT₀.ne, closure_univ]
  have hs : closure U ⊆ domain := by
    rw [hc]
    exact prod_mono (Icc_subset_Ico_right hT) Subset.rfl
  have hu : U ⊆ domain := subset_closure.trans hs
  have ht : Tendsto (fun y => fderiv ℝ f y) (𝓝[U] z) (𝓝 (D z)) := by
    refine ((hD z hz).mono hu).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hd y (hu hy) hy.1.1).fderiv.symm
  have h : HasFDerivWithinAt f (D z) (closure U) z :=
    hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (hd y (hu hy) hy.1.1).differentiableAt.differentiableWithinAt)
      ((convex_Ioo _ _).prod convex_univ) (isOpen_Ioo.prod isOpen_univ)
      (fun y hy => (hf y (hs hy)).mono hu) ht
  apply h.mono_of_mem_nhdsWithin
  rw [hc]
  filter_upwards [self_mem_nhdsWithin,
    (continuous_fst.continuousWithinAt (x := z) (s := domain)).eventually (gt_mem_nhds hzT)]
    with y hy hyt using ⟨⟨hy.1.1, le_of_lt hyt⟩, mem_univ _⟩

/-- At positive times there is an open neighbourhood in the domain. -/
theorem domain_mem_nhds {z : Space} (hz : z ∈ domain) (h₀ : 0 < z.1) : domain ∈ 𝓝 z := by
  have ho : Ioo (0 : ℝ) 1 ×ˢ (univ : Set Phase) ∈ 𝓝 z :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨h₀, hz.1.2⟩, mem_univ _⟩
  exact mem_of_superset ho (prod_mono Ioo_subset_Ico_self Subset.rfl)

namespace Kernel

/-- The lifted kernel implements differentiation under the integral
in the open time interval. -/
theorem hasDerivAt (hL : Kernel L)
    (hc : ContinuousOn f domain) (hf : Growth initial f)
    (hD : ContinuousOn D domain) (hg : Growth initial D)
    (hd : ∀ z ∈ domain, HasFDerivWithinAt f (D z) domain z)
    {z : Space} (hz : z ∈ domain) (h₀ : 0 < z.1) :
    HasFDerivAt (average L f) (average (liftKernel L) D z) z := by
  obtain ⟨M, hM, hm⟩ := hL.lift.local_majorant hg hz
  have hu : domain ∈ 𝓝 z := domain_mem_nhds hz h₀
  rw [nhdsWithin_eq_nhds.mpr hu] at hm
  let U := {y : Space | y ∈ domain ∧ 0 < y.1 ∧ ∀ u, ‖integrand (liftKernel L) D y u‖ ≤ M u}
  have hU : U ∈ 𝓝 z :=
    inter_mem hu (inter_mem (continuous_fst.continuousAt (lt_mem_nhds h₀)) hm)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := integrand L f) (F' := integrand (liftKernel L) D) hU
    (by filter_upwards [hu] with _ hy using hL.meas_integrand hc hy)
    (hL.integrable hc hf hz) (hL.lift.meas_integrand hD hz)
    (.of_forall fun u _ hy => hy.2.2 u) hM (.of_forall fun u y hy => ?_)
  exact (hasDeriv_integrand L hd u hy.1).hasFDerivAt (domain_mem_nhds hy.1 hy.2.1)

/-- Integration converts the weighted regularity into polynomial
growth, without losing any joint derivatives. -/
theorem regular {m : ℕ} (hL : Kernel L) (hf : Regular m initial f) :
    Regular m 1 (average L f) := by
  induction m generalizing E F with
  | zero =>
    exact .base (hL.continuousOn hf.cont.continuousOn hf.growth) (hL.growth hf.growth)
  | succ m ih =>
    have hD := ih hL.lift hf.deriv
    exact .step (hL.growth hf.growth) (extend_initial
      (hL.continuousOn hf.cont.continuousOn hf.growth) hD.cont.continuousOn
      (fun _ hz => hL.hasDerivAt hf.cont.continuousOn hf.growth hf.deriv.cont.continuousOn
        hf.deriv.growth hf.hasDeriv hz)) hD

end Kernel

/-- Joint derivatives of each component of the translated Coulomb integral. -/
theorem Regular.diffusion {m : ℕ} {h : ℝ → Phase → ℝ}
    (hh : Regular m initial (fun z => h z.1 z.2)) (i j : Fin 3) :
    Regular m 1 (fun z => diffusion (1 - z.1) (h z.1) z.2 i j) :=
  (kernel_entry i j).regular hh

end Landau.Joint
