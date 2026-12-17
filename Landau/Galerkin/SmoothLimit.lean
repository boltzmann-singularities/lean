module

public import Landau.Galerkin.Project
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Recovering a spatially smooth limit on the whole phase space

Section 3.1. The Galerkin argument gives uniform Cauchy estimates for
each individual word on a closed box. Passing to the operator norm and
using completeness gives candidate tensors. Provided all these tensors
vanish off a closed subset of the interior, their zero extensions are
the spatial derivatives of a single globally defined smooth family.
-/

@[expose] public section

noncomputable section
open Set Filter Metric Topology
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)

/-- The k-th full phase derivative viewed as a field on time and space. -/
def jet (k : ℕ) (u : ℝ → Phase → ℝ) (p : ℝ × Phase) : Phase [×k]→L[ℝ] ℝ :=
  iteratedFDeriv ℝ k (u p.1) p.2

variable {a b t : ℝ} {K Q : Set Phase} {U : ℕ → ℝ → Phase → ℝ}
  {S : Set (ℝ × Phase)} {k : ℕ}

/-- Finitely many mixed components suffice to test a uniform operator-norm bound. -/
private theorem dist_of_words {A B : Phase [×k]→L[ℝ] ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ I : Word k, dist (A (dir 1 ∘ I)) (B (dir 1 ∘ I)) <
      δ / (Fintype.card (Word k) + 1 : ℝ)) : dist A B < δ := by
  let m : ℝ := Fintype.card (Word k)
  have hm : 0 < m + 1 := by unfold m; positivity
  rw [dist_eq_norm]
  refine (norm_le_sum_word _).trans_lt ?_
  refine (Finset.sum_le_card_nsmul _ _ (δ / (m + 1)) (fun I _ => ?_)).trans_lt ?_
  · simpa only [sub_apply, dist_eq_norm] using (h I).le
  rw [Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, div_lt_iff₀ hm]
  change m * δ < δ * (m + 1)
  linarith only [hδ]

/-- Transfer uniform Cauchy estimates on words to the entire multilinear tensor. -/
theorem cauchy_jet_of_words
    (hc : ∀ I : Word k, UniformCauchySeqOn
      (fun n (z : ℝ × Phase) => mixed I 1 (U n z.1) z.2) atTop S) :
    UniformCauchySeqOn (fun n => jet k (U n)) atTop S := by
  refine uniformCauchySeqOn_iff.mpr fun δ hδ => ?_
  choose N hN using fun I => uniformCauchySeqOn_iff.mp (hc I)
    (δ / (Fintype.card (Word k) + 1 : ℝ)) (by positivity)
  refine ⟨Finset.univ.sup N, fun m hm n hn z hz => dist_of_words hδ fun I => ?_⟩
  have hi := Finset.le_sup (f := N) (Finset.mem_univ I)
  exact hN I m (hi.trans hm) n (hi.trans hn) z hz

/-- Transfer vanishing residual estimates to the entire multilinear tensor. -/
theorem tendsto_zero_jet_of_words
    (hr : ∀ I : Word k, TendstoUniformlyOn
      (fun n (z : ℝ × Phase) => mixed I 1 (U n z.1) z.2) (fun _ => 0) atTop S) :
    TendstoUniformlyOn (fun n => jet k (U n)) 0 atTop S := by
  refine tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  have he := eventually_all.mpr fun I => tendstoUniformlyOn_iff.mp (hr I)
    (δ / (Fintype.card (Word k) + 1 : ℝ)) (by positivity)
  filter_upwards [he] with n hn z hz
  exact dist_of_words hδ fun I => hn I z hz

/-- A tensor limit gives uniform convergence of each component at fixed scale one. -/
theorem tendsto_words_of_jet {u : ℝ → Phase → ℝ}
    (h : TendstoUniformlyOn (fun n => jet k (U n)) (jet k u) atTop S) (I : Word k) :
    TendstoUniformlyOn (fun n (z : ℝ × Phase) => mixed I 1 (U n z.1) z.2)
      (fun z => mixed I 1 (u z.1) z.2) atTop S :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Phase) ℝ (dir 1 ∘ I)).uniformContinuous
    |>.comp_tendstoUniformlyOn h

namespace Extension

/-- The coordinatewise tensor limit inside the prescribed support, zero elsewhere. -/
def field (K : Set Phase) (U : ℕ → ℝ → Phase → ℝ) (k : ℕ) (p : ℝ × Phase) :
    Phase [×k]→L[ℝ] ℝ := by
  classical
  exact if p.2 ∈ K then limUnder atTop (fun n => jet k (U n) p) else 0

private theorem field_zero {p : ℝ × Phase} (hp : p.2 ∉ K) :
    field K U k p = 0 := by
  simp [field, hp]

/-- If all derivative fields vanish off K in the limit, the zero extension
retains uniform convergence on the entire box, including its boundary. -/
private theorem tendsto_field (hc : UniformCauchySeqOn (fun n => jet k (U n))
      atTop (Icc a b ×ˢ Q))
    (hz : ∀ t ∈ Icc a b, ∀ x ∈ Q, x ∉ K →
      Tendsto (fun n => jet k (U n) (t, x)) atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n => jet k (U n)) (field K U k) atTop (Icc a b ×ˢ Q) := by
  refine hc.tendstoUniformlyOn_of_tendsto fun p hp => ?_
  by_cases h : p.2 ∈ K
  · simp only [field, ite_eq_left h]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hp))
  rw [field_zero h]
  exact hz _ hp.1 _ hp.2 h

variable (hK : IsClosed K) (hi : K ⊆ interior Q)
  (hs : ∀ n, SpatiallySmooth a b (U n))
  (hc : ∀ k, TendstoUniformlyOn (fun n => jet k (U n)) (field K U k) atTop (Icc a b ×ˢ Q))
include hK hi hs hc

/-- The limits are jointly continuous on the full time slab. Points of K
have a neighbourhood in the box, while its complement is open. -/
private theorem continuousOn_field (k : ℕ) :
    ContinuousOn (field K U k) (Icc a b ×ˢ univ) := by
  have hh : ContinuousOn (field K U k) (Icc a b ×ˢ Q) :=
    (hc k).continuousOn (Eventually.frequently (Eventually.of_forall fun n =>
      ((hs n).joint k).mono (prod_mono_right (subset_univ _))))
  intro p hp
  by_cases hx : p.2 ∈ K
  · have hn : Q ∈ 𝓝 p.2 := mem_interior_iff_mem_nhds.mp (hi hx)
    refine (hh p ⟨hp.1, interior_subset (hi hx)⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt hn)] with z hz hq
    exact ⟨hz.1, hq⟩
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (field_zero hx)
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt (hK.isOpen_compl.mem_nhds hx))] with z hz
  exact field_zero hz

/-- At each point of K, simultaneous local convergence identifies the next
derivative. Away from K both fields are locally zero. -/
private theorem hasFDerivAt_field (ht : t ∈ Icc a b) (k : ℕ) (x : Phase) :
    HasFDerivAt (fun y => field K U k (t, y))
      (continuousMultilinearCurryLeftEquiv ℝ (n := k) (fun _ => Phase) ℝ
        (field K U (k + 1) (t, x))) x := by
  by_cases hx : x ∈ K
  · have hn : Q ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp (hi hx)
    let A := continuousMultilinearCurryLeftEquiv ℝ (n := k) (fun _ => Phase) ℝ
    apply hasFDerivAt_of_tendstoUniformlyOnFilter
      (l := atTop) (f := fun n => iteratedFDeriv ℝ k (U n t))
      (f' := fun n y => A (iteratedFDeriv ℝ (k + 1) (U n t) y))
      (g' := fun y => A (field K U (k + 1) (t, y)))
    · rw [tendstoUniformlyOnFilter_iff]
      intro δ hδ
      have hh := tendstoUniformlyOn_iff.mp (hc (k + 1)) δ hδ
      have hh' : ∀ᶠ y in 𝓝 x, y ∈ Q := hn
      filter_upwards [hh.prod_mk hh'] with p hp
      rw [A.isometry.dist_eq]
      exact hp.1 (t, p.2) ⟨ht, hp.2⟩
    · refine .of_forall fun p => ?_
      have hd := ((hs p.1).smooth t ht).differentiable_iteratedFDeriv
        (m := k) (mod_cast ENat.natCast_lt_top k) p.2
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      change HasFDerivAt _ (A (A.symm _)) _
      rw [A.apply_symm_apply]
      exact hd.hasFDerivAt
    · filter_upwards [hn] with y hy
      exact (hc k).tendsto_at (x := (t, y)) ⟨ht, hy⟩
  rw [field_zero (p := (t, x)) hx, LinearIsometryEquiv.map_zero]
  refine (hasFDerivAt_const (𝕜 := ℝ) 0 x).congr_of_eventuallyEq ?_
  filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
  exact field_zero (p := (t, y)) hy

/-- Recover the scalar solution by evaluating the order-zero tensor. -/
private def value (K : Set Phase) (U : ℕ → ℝ → Phase → ℝ) (t : ℝ) (x : Phase) : ℝ :=
  continuousMultilinearCurryFin0 ℝ Phase ℝ (field K U 0 (t, x))

private theorem jet_value (ht : t ∈ Icc a b) (k : ℕ) :
    iteratedFDeriv ℝ k (value K U t) = fun x => field K U k (t, x) := by
  induction k with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    funext x
    exact LinearIsometryEquiv.symm_apply_apply _ _
  | succ k ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, ih]
    funext x
    rw [Function.comp_apply, (hasFDerivAt_field hK hi hs hc ht k x).fderiv]
    exact LinearIsometryEquiv.symm_apply_apply _ _

private theorem regular : SpatiallySmooth a b (value K U) := by
  constructor
  · intro t ht
    have hd (k : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ k (value K U t)) := by
      rw [jet_value hK hi hs hc ht]
      exact fun x => (hasFDerivAt_field hK hi hs hc ht k x).differentiableAt
    exact contDiff_iff_continuous_differentiable.mpr
      ⟨fun k _ => (hd k).continuous, fun k _ => hd k⟩
  · intro k
    exact (continuousOn_field hK hi hs hc k).congr fun p hp =>
      congrFun (jet_value hK hi hs hc hp.1 k) p.2

end Extension

/-- A spatially smooth limit valid on the entire ambient space. The
vanishing condition concerns only points of the original box. -/
theorem exists_smooth_limit (hK : IsClosed K) (hi : K ⊆ interior Q)
    (hs : ∀ n, SpatiallySmooth a b (U n))
    (hc : ∀ k, UniformCauchySeqOn (fun n => jet k (U n)) atTop (Icc a b ×ˢ Q))
    (hz : ∀ k, ∀ t ∈ Icc a b, ∀ x ∈ Q, x ∉ K →
      Tendsto (fun n => jet k (U n) (t, x)) atTop (𝓝 0)) :
    ∃ u, SpatiallySmooth a b u ∧ (∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0) ∧
      ∀ k, TendstoUniformlyOn (fun n => jet k (U n)) (jet k u) atTop (Icc a b ×ˢ Q) := by
  have hh (k) := Extension.tendsto_field (hc k) (hz k)
  refine ⟨Extension.value K U, Extension.regular hK hi hs hh, ?_, fun k => ?_⟩
  · intro t _ x hx
    rw [Extension.value, Extension.field_zero (p := (t, x)) hx, LinearIsometryEquiv.map_zero]
  · exact (hh k).congr_right fun p hp =>
      (congrFun (Extension.jet_value hK hi hs hh hp.1 k) p.2).symm

end Landau.Galerkin
