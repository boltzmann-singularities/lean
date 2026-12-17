module

public import Boltzmann.Theorem.Family
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Locally uniform convergence of the collision sources

In the compactness argument of §5 (`sec:limit`), both the regularisation
index and the point of evaluation can vary. Translate the output velocity
to zero so that each azimuthal circle is fixed. The partner bound needed
in `eq:change` is then uniform on a neighbourhood of every point away
from the focus, including the two outer time endpoints.

See `PhaseConverges.sources_locallyUniformly` and
`Constructed.sources_locallyUniformly` for the selected subsequence.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology MeasureTheory Fast

variable {p γ s A M η ε : ℝ} {N : Bool} {f D : Gas} {F : ℕ → Gas} {n : ℕ → ℕ}

namespace Passage

/-- Cost of translating a velocity slice and controlling the quadratic
jump in relative velocity at an ordinary time. -/
def shiftCost (p A : ℝ) (z : ℝ × Vel × Vel) : ℝ :=
  A * lineFactor |1 - z.1| (z.2.1 - z.1 • z.2.2) z.2.2 * (1 + ‖z.2.2‖) ^ p

/-- The translated profile satisfies the same cancellation estimate at
zero. Only the constant in the partner bound changes. -/
theorem Slice.outside_view {z : ℝ × Vel × Vel} (h : Slice p A M z.1 f)
    (hp : 0 ≤ p) (hA : 0 ≤ A) (ht : z.1 ≠ 1) {B : ℝ} (hB : shiftCost p A z ≤ B) :
    Outside p B M 0 (view f z) := by
  obtain ⟨t,x,v⟩ := z
  have hδ := abs_pos.mpr (sub_ne_zero.mpr ht.symm)
  have ho := h.outside hp hA hδ le_rfl (x - t • v) v
  rw [sub_add_cancel] at ho
  refine ⟨ho.measurable.comp (show Measurable (fun w : Vel => v + w) by fun_prop),
    fun w => ?_, fun w => ho.bound (v + w), fun e b => ?_⟩
  · have hw : bracket w ≤ (1 + ‖v‖) * bracket (v + w) := by
      rw [add_mul, one_mul]
      have h₁ := Geometry.bracket_sub w v
      rw [add_comm w v] at h₁
      exact h₁.trans (add_le_add le_rfl
        (le_mul_of_one_le_right (norm_nonneg _) (one_le_bracket _)))
    have hh := ho.tail (v + w)
    rw [add_sub_cancel_left] at hh
    rw [sub_zero]
    refine hh.trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (bracket_pos _).le _))
    unfold shiftCost
    rw [mul_assoc (A * _)]
    exact mul_le_mul_of_nonneg_left (inverse_bracket hp (by positivity) hw)
      (mul_nonneg hA (lineFactor_pos _ _ _).le)
  · simpa only [view, zero_add, add_zero] using ho.average e b

private theorem outside_near (hp : 0 ≤ p) (hA : 0 ≤ A)
    {z : ℝ × Vel × Vel} (hz : z ∈ (Icc (0 : ℝ) 2 \ {1}) ×ˢ univ) (M : ℝ) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝[(Icc (0 : ℝ) 2 \ {1}) ×ˢ univ] z, ∀ g : Gas,
      (∀ t ∈ Icc (0 : ℝ) 2, Slice p A M t g) → Outside p B M 0 (view g y) := by
  have ht : |1 - z.1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hz.1.2))
  have hc : ContinuousAt (shiftCost p A) z := by
    unfold shiftCost lineFactor
    fun_prop (disch := positivity)
  refine ⟨shiftCost p A z + 1, ?_⟩
  have hb := hc.continuousWithinAt (s := (Icc (0 : ℝ) 2 \ {1}) ×ˢ univ) |>.tendsto.eventually
    (gt_mem_nhds (lt_add_one (shiftCost p A z)))
  filter_upwards [hb, self_mem_nhdsWithin] with y hy hmem g hg
  exact (hg y.1 hmem.1.1).outside_view hp hA hmem.1.2 hy.le

private theorem source_view (γ : ℝ) (μ : Measure ℝ) (f : Gas) (z : ℝ × Vel × Vel) :
    jointGas (source γ μ f) z = collision γ μ (view f z) (view f z) 0 :=
  collision_shift γ μ _ _ _

private theorem sources_view (γ : ℝ) (L : AngularLaw s N) (n : ℕ → ℕ) (F : ℕ → Gas)
    (i : ℕ) (z : ℝ × Vel × Vel) :
    jointGas (sources γ L n F i) z =
      carleman (radialApprox γ (n i)) (L.μn (n i)) (view (F i) z) (view (F i) z) 0 := by
  rw [jointGas, sources, regularQ_zero, carleman_shift, carleman_shift]
  simp only [view, zero_add, add_zero]

/-- The limiting collision is jointly continuous in all variables off
the focus, even without any positive order of time differentiability. -/
theorem source_joint_off_focus (hp : Parameters p γ s N) (L : AngularLaw s N) (hA : 0 ≤ A)
    (hf : ∀ t ∈ Icc (0 : ℝ) 2, Slice p A M t f) (hc : Joint (Icc 0 2) f) :
    Joint (Icc 0 2 \ {1}) (source γ L.μ f) := by
  intro z hz
  obtain ⟨B,hB⟩ := outside_near (by linarith [hp.p_gt] : 0 ≤ p) hA hz M
  have ho := hB.mono fun _ h => h f hf
  have hlim (w : Vel) := (hc.view w).mono
    (Set.prod_mono (sdiff_subset (s := Icc (0 : ℝ) 2) (t := {1})) Subset.rfl) z hz
  change Tendsto (fun y => jointGas (source γ L.μ f) y) _ (𝓝 (jointGas (source γ L.μ f) z))
  simp only [source_view]
  exact tendsto_collision hp L ho (ho.self_of_nhdsWithin hz) (fun w => (hlim w).tendsto)

end Passage

open Passage

/-- In a locally uniformly convergent sequence every fixed relative
velocity can be evaluated at a moving point of the time slab. -/
theorem PhaseConverges.tendsto_view (h : PhaseConverges F f) (hc : Joint (Icc 0 2) f)
    {ι : Type*} {l : Filter ι} {i : ι → ℕ} {y : ι → ℝ × Vel × Vel} {z : ℝ × Vel × Vel}
    (hi : Tendsto i l atTop) (hz : z ∈ Icc (0 : ℝ) 2 ×ˢ univ)
    (hy : Tendsto y l (𝓝[Icc (0 : ℝ) 2 ×ˢ univ] z)) (w : Vel) :
    Tendsto (fun j => view (F (i j)) (y j) w) l (𝓝 (view f z w)) := by
  let u := fun a : ℝ × Vel × Vel => (a.1, a.2.1, a.2.2 + w)
  have hu : MapsTo u (Icc (0 : ℝ) 2 ×ˢ univ) (Icc 0 2 ×ˢ univ) :=
    fun _ ha => ⟨ha.1, mem_univ _⟩
  have hv := (show Continuous u by unfold u; fun_prop).continuousWithinAt
    (x := z) |>.tendsto_nhdsWithin hu
  have hh : TendstoLocallyUniformlyOn (fun j => jointGas (F (i j))) (jointGas f) l
      (Icc (0 : ℝ) 2 ×ˢ univ) := by
    intro r hr a ha
    obtain ⟨t,ht,ht'⟩ := h.locallyUniformly r hr a ha
    exact ⟨t, ht, hi.eventually ht'⟩
  exact hh.tendsto_comp (hc _ (hu hz)) (hu hz) (hv.comp hy)

/-- The regularised collision sources converge locally uniformly in
time, position and velocity on the whole closed slab except time one. -/
theorem PhaseConverges.sources_locallyUniformly (h : PhaseConverges F f)
    (hp : Parameters p γ s N) (L : AngularLaw s N) (hε : 0 ≤ ε)
    (hn : Tendsto n atTop atTop) (hu : UniformWords p η (fun _ => ε) F D)
    (hf : PhaseRegular 0 f) :
    TendstoLocallyUniformlyOn (fun i => jointGas (sources γ L n F i))
      (jointGas (source γ L.μ f)) atTop ((Icc (0 : ℝ) 2 \ {1}) ×ˢ univ) := by
  have hp' : 0 ≤ p := by linarith [hp.p_gt]
  obtain ⟨A,M,hA,hF,hf'⟩ := common_slices hp' hε hu h hf
  have hc : Joint (Icc 0 2) f := by
    simpa only [slabD_zero] using (jets_slabD hf le_rfl).continuous
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun z hz => ?_
  let l := (atTop : Filter ℕ) ×ˢ 𝓝[(Icc (0 : ℝ) 2 \ {1}) ×ˢ univ] z
  have hi : Tendsto Prod.fst l atTop := tendsto_fst
  have hy : Tendsto Prod.snd l (𝓝[(Icc (0 : ℝ) 2 \ {1}) ×ˢ univ] z) := tendsto_snd
  have h₀ := (source_joint_off_focus hp L hA hf' hc z hz).tendsto.comp hy
  obtain ⟨B,hB⟩ := outside_near hp' hA hz M
  have h₁ : Tendsto (fun j : ℕ × ℝ × Vel × Vel => jointGas (sources γ L n F j.1) j.2)
      l (𝓝 (jointGas (source γ L.μ f) z)) := by
    simp only [source_view, sources_view]
    refine tendsto_regularized hp L (hn.comp hi) ?_ ((hB.self_of_nhdsWithin hz) f hf')
      (h.tendsto_view hc hi ⟨hz.1.1, hz.2⟩ (hy.mono_right ?_))
    · filter_upwards [hy.eventually hB] with j hj using hj (F j.1) (hF j.1)
    exact nhdsWithin_mono _ (Set.prod_mono sdiff_subset Subset.rfl)
  exact (h₀.prodMk_nhds h₁).mono_right (nhds_le_uniformity _)

/-- For each member of the constructed family, the very same subsequence
that identifies every phase tensor gives local uniform convergence of
its nonlinear sources. The positive regularisation indices are `φ a i + 1`. -/
theorem Constructed.sources_locallyUniformly {α : Type*} {ε : α → ℝ} {L : AngularLaw s N}
    {G f : α → Gas} {F : α → ℕ → Gas} {φ : α → ℕ → ℕ}
    (h : Constructed p γ s L ε G F φ f) (a : α) :
    TendstoLocallyUniformlyOn
      (fun i => jointGas (sources γ L (fun j => φ a j + 1) (F a ∘ φ a) i))
      (jointGas (source γ L.μ (f a))) atTop ((Icc (0 : ℝ) 2 \ {1}) ×ˢ univ) :=
  (h.limit.converges a).sources_locallyUniformly h.params L (h.pos a).le
    ((tendsto_add_atTop_nat 1).comp (h.limit.strict a).tendsto_atTop)
    (h.uniform.reindex fun i => (a,φ a i)) (h.limit.regular a)

end Boltzmann
