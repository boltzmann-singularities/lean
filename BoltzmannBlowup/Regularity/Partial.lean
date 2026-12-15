module

public import BoltzmannBlowup.Regularity.PartialPhase
public import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Joint smoothness on the closed time interval

In `sec:regular` the equation gives time derivatives of the regular gas
in a linear family of continuous fields closed under phase differentiation.
The rule `LinearFamily.slab_rule` combines the time and phase derivatives
in the interior and extends the full derivative to both time endpoints
by continuity. Iterating this rule in `regular_family` gives joint smoothness.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Regular

variable {T : ℝ} {E : Field → Prop} {F : Field}

private theorem extend_derivative (hT : 0 < T)
    {f : ℝ × Phase → ℝ} {D : ℝ × Phase → (ℝ × Phase) →L[ℝ] ℝ}
    (hf : ContinuousOn f (Icc 0 T ×ˢ univ))
    (hD : ContinuousOn D (Icc 0 T ×ˢ univ))
    (hd : ∀ p ∈ Ioo 0 T ×ˢ (univ : Set Phase), HasFDerivAt f (D p) p) :
    ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase),
      HasFDerivWithinAt f (D p) (Icc 0 T ×ˢ univ) p := by
  let U := Ioo 0 T ×ˢ (univ : Set Phase)
  have hcl : closure U = Icc 0 T ×ˢ (univ : Set Phase) := by
    unfold U
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_univ]
  have hsub : U ⊆ Icc 0 T ×ˢ (univ : Set Phase) := hcl ▸ subset_closure
  have hdiff : DifferentiableOn ℝ f U := fun p hp => (hd p hp).differentiableAt.differentiableWithinAt
  have hcont (p : ℝ × Phase) (hp : p ∈ closure U) : ContinuousWithinAt f U p :=
    (hf p (hcl ▸ hp)).mono hsub
  intro p hp
  have hlim : Tendsto (fun q => fderiv ℝ f q) (𝓝[U] p) (𝓝 (D p)) := by
    refine ((hD p hp).mono hsub).tendsto.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with q hq
    exact (hd q hq).fderiv.symm
  rw [← hcl]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv hdiff
    ((convex_Ioo _ _).prod convex_univ) (isOpen_Ioo.prod isOpen_univ) hcont hlim


/-- Full derivative on the slab, with each evaluation in the original family.
The time derivative is only required on the open interval. -/
theorem LinearFamily.slab_rule (hE : LinearFamily T E) (hT : 0 < T) (hF : E F)
    (ht : ∃ G, E G ∧ ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun s => F s z) (G t z) t)
    (hp : ∀ v : Phase, ∃ G, E G ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, HasLineDerivAt ℝ (F t) (G t z) z v) :
    ∃ D : ℝ × Phase → (ℝ × Phase) →L[ℝ] ℝ,
      (∀ v, E (fun t z => D (t,z) v)) ∧
      ∀ p ∈ Icc 0 T ×ˢ (univ : Set Phase),
        HasFDerivWithinAt (fun q : ℝ × Phase => F q.1 q.2) (D p) (Icc 0 T ×ˢ univ) p := by
  obtain ⟨G,hG,hg⟩ := ht
  obtain ⟨P,hP,hp'⟩ := hE.phase_rule hp
  let H := fun p : ℝ × Phase => ContinuousLinearMap.toSpanSingleton ℝ (G p.1 p.2)
  let D := fun p => (H p).coprod (P p)
  have hD (v : ℝ × Phase) : E (fun t z => D (t,z) v) :=
    hE.add _ _ (hE.smul v.1 G hG) (hP v.2)
  refine ⟨D,hD,extend_derivative hT (hE.cont _ hF) (hE.continuousOn_map hD) ?_⟩
  rintro ⟨t,z⟩ hpz
  have ht : t ∈ Ioo 0 T := hpz.1
  have hI : ∀ᶠ q in 𝓝 (t,z), q.1 ∈ Ioo 0 T :=
    (continuous_fst.tendsto (t,z)).eventually (isOpen_Ioo.mem_nhds ht)
  have h := hasStrictFDerivAt_uncurry_coprod (u := (t,z)) (f := F)
    (f₁ := fun t z => H (t,z)) (f₂ := fun t z => P (t,z))
    (hI.mono fun q hq => (hg q.1 hq q.2).hasFDerivAt)
    (hI.mono fun q hq => hp' q.1 hq q.2)
    ((hE.continuousOn_scalar hG).continuousAt (slab_mem_nhds ht z))
    ((hE.continuousOn_map hP).continuousAt (slab_mem_nhds ht z))
  exact h.hasFDerivAt

/-- A linear family of continuous fields closed under time and phase
directional derivatives on the interior consists of jointly smooth fields
up to the two endpoints. -/
theorem regular_family {T : ℝ} (hT : 0 < T) (E : Field → Prop)
    (hc : ∀ F, E F → ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ))
    (hadd : ∀ F G, E F → E G → E (fun t z => F t z + G t z))
    (hsc : ∀ a : ℝ, ∀ F, E F → E (fun t z => a * F t z))
    (ht : ∀ F, E F → ∃ G, E G ∧ ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, HasDerivAt (fun s => F s z) (G t z) t)
    (hp : ∀ F, E F → ∀ v : Phase, ∃ G, E G ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, HasLineDerivAt ℝ (F t) (G t z) z v)
    (F : Field) (hF : E F) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have hE : LinearFamily T E := ⟨by simpa only [zero_mul] using hsc 0 F hF, hc, hadd, hsc⟩
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero => simpa only [Nat.cast_zero, contDiffOn_zero] using hc F hF
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    obtain ⟨D,hD,hder⟩ := hE.slab_rule hT hF (ht F hF) (hp F hF)
    intro p hp'
    rw [insert_eq_of_mem hp']
    refine ⟨_,self_mem_nhdsWithin,?_,D,hder,contDiffOn_clm_apply.mpr (fun v => ih _ (hD v))⟩
    simp

end BoltzmannBlowup.Regular
