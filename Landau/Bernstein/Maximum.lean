module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-!
# First contact and the parabolic maximum principle

The comparison in §3.2, following `eq:comm`, only needs the equation at
a first contact with a positive time-dependent barrier. The bound on
the whole preceding slab at that point allows delayed inputs. We use
the same argument at every order in §3.3 instead of differentiating
a running supremum.

* `exists_first_contact` locates a first contact on a possibly unbounded space.
* `derivative_nonneg_at_contact` tests the time derivative from the left.
* `hessian_nonpos_of_max` tests the spatial Hessian in any direction.
* `compare_strict` combines the time and spatial tests.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
namespace Landau.Bernstein

section Contact

variable {E : Type*} [TopologicalSpace E] [T2Space E]

/-- At a first contact the barrier holds up to the contact time everywhere in space.
This version only asks for strict separation off a single compact set. -/
theorem exists_first_contact {a b : ℝ} {u : ℝ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hc : ContinuousOn (fun p : ℝ × E => u p.1 p.2) (Icc a b ×ˢ univ))
    (hi : ∀ x, u a x < 0)
    (ho : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x < 0)
    (hf : ∃ t ∈ Icc a b, ∃ x, 0 ≤ u t x) :
    ∃ t ∈ Ioc a b, ∃ x, u t x = 0 ∧ ∀ r ∈ Icc a t, ∀ y, u r y ≤ 0 := by
  let S := Icc a b ×ˢ K
  let C := {p ∈ S | 0 ≤ u p.1 p.2}
  have hs : IsCompact S := isCompact_Icc.prod hK
  have hcs : ContinuousOn (fun p : ℝ × E => u p.1 p.2) S :=
    hc.mono (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hcomp : IsCompact C := hs.of_isClosed_subset
    (hs.isClosed.isClosed_le continuousOn_const hcs) (fun _ hp => hp.1)
  have hmem (t : ℝ) (ht : t ∈ Icc a b) (x : E) (hx : 0 ≤ u t x) : (t, x) ∈ C :=
    ⟨⟨ht, by_contra fun h => (ho t ht x h).not_ge hx⟩, hx⟩
  have hn : C.Nonempty := by
    obtain ⟨t, ht, x, hx⟩ := hf
    exact ⟨_, hmem t ht x hx⟩
  obtain ⟨⟨t, x⟩, htx, hmin⟩ := hcomp.exists_isMinOn hn continuous_fst.continuousOn
  have ht : t ∈ Icc a b := htx.1.1
  have hx : 0 ≤ u t x := htx.2
  have hta : a < t := lt_of_le_of_ne ht.1 (by
    intro heq
    rw [← heq] at hx
    exact (hi x).not_ge hx)
  have hpre (r : ℝ) (hr : r ∈ Icc a t) (y : E) : u r y ≤ 0 := by
    by_contra! hpos
    have hcont : ContinuousOn (fun s => u s y) (Icc a r) :=
      hc.comp (continuousOn_id.prodMk continuousOn_const)
        (fun _ hs => ⟨⟨hs.1, hs.2.trans (hr.2.trans ht.2)⟩, mem_univ _⟩)
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc hr.1 hcont
      (show (0 : ℝ) ∈ Icc (u a y) (u r y) from ⟨(hi y).le, hpos.le⟩)
    have hts : t ≤ s := isMinOn_iff.mp hmin (s, y)
      (hmem s ⟨hs.1, hs.2.trans (hr.2.trans ht.2)⟩ y (le_of_eq hzero.symm))
    have hsr : s = r := hs.2.antisymm (hr.2.trans hts)
    exact hpos.ne' (hsr ▸ hzero)
  exact ⟨t, ⟨hta, ht.2⟩, x, (hpre t ⟨ht.1, le_rfl⟩ x).antisymm hx, hpre⟩

end Contact

/-- The time derivative of a function at an upper contact is nonnegative,
including at the final time. -/
theorem derivative_nonneg_at_contact {u : ℝ → ℝ} {d a t b : ℝ} (ht : t ∈ Ioc a b)
    (hmax : ∀ r ∈ Icc a t, u r ≤ u t) (hd : HasDerivWithinAt u d (Icc a b) t) :
    0 ≤ d := by
  have hleft : Icc a b ∈ 𝓝[<] t :=
    mem_of_superset (Ioo_mem_nhdsLT ht.1) (fun _ hr => ⟨hr.1.le, hr.2.le.trans ht.2⟩)
  have hlim : Tendsto (slope u t) (𝓝[<] t) (𝓝 d) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp (hd.mono_of_mem_nhdsWithin hleft)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hmax r ⟨hr.1.le, hr.2.le⟩)) (sub_nonpos.mpr hr.2.le)

/-- At a maximum at zero a differentiable first derivative has nonpositive derivative.
This uses the one-variable mean value theorem on shrinking positive intervals. -/
theorem second_derivative_nonpos_of_max {f f' : ℝ → ℝ} {d : ℝ}
    (hmax : ∀ r, f r ≤ f 0) (hd : ∀ r, HasDerivAt f (f' r) r)
    (hd' : HasDerivAt f' d 0) : d ≤ 0 := by
  have hx : IsLocalMax f 0 := Eventually.of_forall hmax
  have hzero := hx.hasDerivAt_eq_zero (hd 0)
  by_contra! hp
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r⁻¹ • (f' (0 + r) - f' 0) :=
    hd'.tendsto_slope_zero_right.eventually_const_lt hp
  obtain ⟨b, hb, hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f f' hb hcont.continuousOn (fun r _ => hd r)
  have hle : f' c ≤ 0 := by
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax b)) (sub_nonneg.mpr hb.le)
  have hpos : 0 < c⁻¹ • (f' (0 + c) - f' 0) := hgood hc
  rw [zero_add, hzero, sub_zero, smul_eq_mul] at hpos
  exact hpos.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hc.1.le) hle)

section Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic form of the spatial Hessian is nonpositive in every direction at
a global maximum. No nondegeneracy of the diffusion is needed. -/
theorem hessian_nonpos_of_max {f : E → ℝ} {x : E}
    (hf : ContDiff ℝ 2 f) (hmax : ∀ y, f y ≤ f x) (v : E) :
    fderiv ℝ (fderiv ℝ f) x v v ≤ 0 := by
  let line (r : ℝ) := x + r • v
  have hline (r : ℝ) : HasDerivAt line v r := by
    simpa only [line, one_smul] using ((hasDerivAt_id' r).smul_const v).const_add x
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd' : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  refine second_derivative_nonpos_of_max (f := f ∘ line)
    (f' := fun r => fderiv ℝ f (line r) v) ?_ ?_ ?_
  · intro r
    simpa only [Function.comp_apply, line, zero_smul, add_zero] using hmax (line r)
  · intro r
    exact (hd (line r)).hasFDerivAt.comp_hasDerivAt r (hline r)
  · have h := ((hd' (line 0)).hasFDerivAt.comp_hasDerivAt 0 (hline 0)).clm_apply
      (hasDerivAt_const (0 : ℝ) v)
    simpa [Function.comp_def, line] using h

/-- Comparison on a slab. At a first contact we may use every estimate on the past
slab, the contact value, and the sign of the spatial Hessian. The hypothesis gives
a strict upper bound for the time derivative there. -/
theorem compare_strict {a b : ℝ} {u : ℝ → E → ℝ} {K : Set E} (hK : IsCompact K)
    (hc : ContinuousOn (fun p : ℝ × E => u p.1 p.2) (Icc a b ×ˢ univ))
    (hi : ∀ x, u a x < 0)
    (ho : ∀ t ∈ Icc a b, ∀ x ∉ K, u t x < 0)
    (hs : ∀ t ∈ Ioc a b, ContDiff ℝ 2 (u t))
    (hd : ∀ t ∈ Ioc a b, ∀ x, u t x = 0 → (∀ r ∈ Icc a t, ∀ y, u r y ≤ 0) →
      (∀ v, fderiv ℝ (fderiv ℝ (u t)) x v v ≤ 0) →
      ∃ d : ℝ, HasDerivWithinAt (fun r => u r x) d (Icc a b) t ∧ d < 0) :
    ∀ t ∈ Icc a b, ∀ x, u t x < 0 := by
  by_contra! hf
  obtain ⟨t, ht, x, hx, hpre⟩ := exists_first_contact hK hc hi ho hf
  have hmax (y : E) : u t y ≤ u t x := hx.symm ▸ hpre t ⟨ht.1.le, le_rfl⟩ y
  obtain ⟨d, hdx, hneg⟩ := hd t ht x hx hpre (hessian_nonpos_of_max (hs t ht) hmax)
  exact hneg.not_ge (derivative_nonneg_at_contact ht
    (fun r hr => (hpre r hr x).trans (le_of_eq hx.symm)) hdx)

end Space

end Landau.Bernstein
