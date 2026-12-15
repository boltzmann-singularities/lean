module

public import BoltzmannBlowup.Regularity.Weights
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Continuous phase derivatives along lines

In §2.5 after `eq:product` (2.7), the differentiability argument uses
all directions of phase space. We recover Fréchet differentiability
from continuity of directional derivatives in `phase_differentiable`.
The proof adds one rank-one summand of the identity at a time. It also
retains membership of each derivative applied to a fixed direction in
a given linear family of continuous fields.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Regular

/-- A real linear family of jointly continuous fields on a compact time interval. -/
structure LinearFamily (T : ℝ) (E : Field → Prop) : Prop where
  /-- The family contains the identically zero field. -/
  zero : E (fun _ _ => 0)
  /-- Membership implies joint continuity on the closed slab. -/
  cont : ∀ F, E F → ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ)
  /-- Closure under addition. -/
  add : ∀ F G, E F → E G → E (fun t z => F t z + G t z)
  /-- Closure under multiplication by constants. -/
  smul : ∀ a : ℝ, ∀ F, E F → E (fun t z => a * F t z)

variable {T : ℝ} {E : Field → Prop} {F : Field}

/-- Because the phase space has finite dimension, joint continuity of
operator-valued data follows from continuity at every fixed argument. -/
theorem LinearFamily.continuousOn_map (hE : LinearFamily T E)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {D : ℝ × Phase → V →L[ℝ] ℝ} (hD : ∀ v, E (fun t z => D (t,z) v)) :
    ContinuousOn D (Icc 0 T ×ˢ univ) := by
  refine (contDiffOn_zero (𝕜 := ℝ)).mp (contDiffOn_clm_apply.mpr fun v => ?_)
  exact contDiffOn_zero.mpr (hE.cont _ (hD v))

/-- A scalar field read as its multiplication operator in the time variable. -/
theorem LinearFamily.continuousOn_scalar (hE : LinearFamily T E) {G : Field} (hG : E G) :
    ContinuousOn (fun p : ℝ × Phase => ContinuousLinearMap.toSpanSingleton ℝ (G p.1 p.2))
      (Icc 0 T ×ˢ univ) :=
  hE.continuousOn_map fun v => hE.smul v G hG

/-- Every interior point has the closed slab as a neighbourhood. -/
theorem slab_mem_nhds {t : ℝ} (ht : t ∈ Ioo 0 T) (z : Phase) :
    Icc (0 : ℝ) T ×ˢ (univ : Set Phase) ∈ 𝓝 (t,z) :=
  mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show (t,z) ∈ Ioo (0 : ℝ) T ×ˢ (univ : Set Phase) from ⟨ht,mem_univ _⟩))
      (fun _ hp => ⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2⟩)

/-- Translate a directional derivative to an arbitrary point of its parameter line. -/
theorem phase_line_at {f : Phase → ℝ} {y v : Phase} {s g : ℝ}
    (h : HasLineDerivAt ℝ f g (y + s • v) v) :
    HasDerivAt (fun r : ℝ => f (y + r • v)) g s := by
  have h' : HasDerivAt (fun r : ℝ => f (y + s • v + r • v)) g (s + -s) := by
    rw [add_neg_cancel]
    exact h
  have he (r : ℝ) : y + s • v + (r + -s) • v = y + r • v := by module
  simpa only [he] using h'.comp_add_const s (-s)

/-- Derivative of the phase field along an auxiliary linear map, with all
evaluations of the derivative represented in the given linear family. -/
private def PartialRule (T : ℝ) (E : Field → Prop) (F : Field) (A : Phase →L[ℝ] Phase) : Prop :=
  ∃ D : ℝ × Phase → Phase →L[ℝ] ℝ,
    (∀ v : Phase, E (fun t z => D (t,z) v)) ∧
    ∀ t ∈ Ioo (0 : ℝ) T, ∀ z w : Phase,
      HasFDerivAt (fun u => F t (z + A u)) (D (t,z + A w)) w

private theorem partial_zero (hE : LinearFamily T E) : PartialRule T E F 0 := by
  refine ⟨fun _ => 0, fun _ => hE.zero, fun t _ z w => ?_⟩
  simpa using (hasFDerivAt_const (𝕜 := ℝ) (F t z) w)

private theorem partial_add_rank_one (hE : LinearFamily T E)
    {A : Phase →L[ℝ] Phase} (ha : PartialRule T E F A)
    (v : Phase) (c : Phase →L[ℝ] ℝ) {G : Field} (hg : E G)
    (hv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, HasLineDerivAt ℝ (F t) (G t z) z v) :
    PartialRule T E F (A + c.smulRight v) := by
  obtain ⟨D,hD,hA⟩ := ha
  let P := (ContinuousLinearMap.id ℝ Phase).prod c
  let H := fun p : ℝ × Phase => ContinuousLinearMap.toSpanSingleton ℝ (G p.1 p.2)
  let L := fun p : ℝ × Phase => ((D p).coprod (H p)).comp P
  refine ⟨L, fun u => hE.add _ _ (hD u) (hE.smul (c u) G hg), ?_⟩
  intro t ht z w
  let Y := fun (u : Phase) (s : ℝ) => z + s • v + A u
  let Z := fun p : Phase × ℝ => (t,Y p.1 p.2)
  have hZ : Continuous Z := by unfold Z Y; fun_prop
  have hD' : ContinuousAt (D ∘ Z) (P w) := by
    have h := (hE.continuousOn_map hD).continuousAt (slab_mem_nhds ht (Y w (c w)))
    exact h.comp (x := P w) hZ.continuousAt
  have hH' : ContinuousAt (H ∘ Z) (P w) := by
    have h := (hE.continuousOn_scalar hg).continuousAt (slab_mem_nhds ht (Y w (c w)))
    exact h.comp (x := P w) hZ.continuousAt
  have hY (u : Phase) (s : ℝ) :
      HasFDerivAt (fun r => F t (Y u r)) (H (t,Y u s)) s := by
    have he (r : ℝ) : Y u r = z + A u + r • v := by unfold Y; module
    simp only [he]
    exact (phase_line_at (hv t ht (z + A u + s • v))).hasFDerivAt
  have h := hasStrictFDerivAt_uncurry_coprod
    (u := P w) (f := fun u s => F t (Y u s))
    (f₁ := fun u s => D (t,Y u s)) (f₂ := fun u s => H (t,Y u s))
    (Eventually.of_forall fun p => hA t ht (z + p.2 • v) p.1)
    (Eventually.of_forall fun p => hY p.1 p.2) hD' hH'
  have h' : HasFDerivAt (fun u => F t (Y u (c u))) (L (t,Y w (c w))) w :=
    h.hasFDerivAt.comp w P.hasFDerivAt
  have he (u : Phase) : Y u (c u) = z + (A + c.smulRight v) u := by
    simp only [Y, add_apply, ContinuousLinearMap.smulRight_apply]
    module
  simpa only [he] using h'

/-- A field with a continuous directional derivative in the family in every
phase direction has a Fréchet derivative whose evaluations belong to that family. -/
theorem LinearFamily.phase_rule (hE : LinearFamily T E)
    (hp : ∀ v : Phase, ∃ G, E G ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, HasLineDerivAt ℝ (F t) (G t z) z v) :
    ∃ D : ℝ × Phase → Phase →L[ℝ] ℝ, (∀ v : Phase, E (fun t z => D (t,z) v)) ∧
      ∀ t ∈ Ioo (0 : ℝ) T, ∀ z, HasFDerivAt (F t) (D (t,z)) z := by
  let b := Module.finBasis ℝ Phase
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let A := fun i => (c i).smulRight (b i)
  have hsum (s : Finset (Fin (Module.finrank ℝ Phase))) : PartialRule T E F (∑ i ∈ s, A i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact partial_zero hE
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm]
      obtain ⟨G,hg,hv⟩ := hp (b i)
      exact partial_add_rank_one hE ih _ (c i) hg hv
  have he : ∑ i, A i = ContinuousLinearMap.id ℝ Phase := by
    apply ContinuousLinearMap.ext
    intro u
    rw [sum_apply]
    exact b.sum_repr u
  have hall := hsum Finset.univ
  rw [he] at hall
  obtain ⟨D,hD,hd⟩ := hall
  refine ⟨D,hD,fun t ht z => ?_⟩
  simpa only [ContinuousLinearMap.id_apply, zero_add] using hd t ht 0 z

/-- Fréchet differentiability on phase space from continuous directional
derivatives. Only the derivatives are required to be continuous. -/
theorem phase_differentiable {f : Phase → ℝ}
    (hf : ∀ v, ∃ g : Phase → ℝ, Continuous g ∧ ∀ z, HasLineDerivAt ℝ f (g z) z v) :
    Differentiable ℝ f := by
  let E := fun H : Field => Continuous (fun p : ℝ × Phase => H p.1 p.2)
  have hE : LinearFamily 2 E :=
    ⟨continuous_const,fun _ h => Continuous.continuousOn h,
      fun _ _ h g => Continuous.add h g, fun _ _ h => Continuous.mul continuous_const h⟩
  have hp (v : Phase) : ∃ G, E G ∧
      ∀ t ∈ Ioo (0 : ℝ) 2, ∀ z, HasLineDerivAt ℝ f (G t z) z v := by
    obtain ⟨g,hg,h⟩ := hf v
    exact ⟨fun _ => g, hg.comp continuous_snd, fun _ _ => h⟩
  obtain ⟨D,_,hD⟩ := hE.phase_rule (F := fun _ => f) hp
  exact fun z => (hD 1 (by norm_num) z).differentiableAt

end BoltzmannBlowup.Regular
