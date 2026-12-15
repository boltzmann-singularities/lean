module

public import BoltzmannBlowup.Schwartz.Collision
public import BoltzmannBlowup.Regularity.Solution

/-!
# Differentiating the equation across the focusing time

For Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`) we use the same
family of weighted collision integrals as in the smoothness proof
of §2.5. The new domination on every finite time slab justifies the
differentiations even at time one. The main results are
`Solution.phase`, `Solution.jet_equation`, `Solution.time` and
`Solution.moving_smooth`.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Schwartz

open Regular

variable {k : Kernel} {d T : ℝ} {g : Phase → ℝ} {F U V : Field} {a : CollisionSpace → ℝ}

/-- Every expression formed from the solution's phase derivatives
and polynomially weighted collisions decreases rapidly. -/
theorem Solution.cascade (h : Solution k d g F) (T : ℝ) (hu : Cascade F U) :
    Rapid T U := by
  induction hu with
  | base l => exact h.rapid_jets T l
  | zero => exact rapid_zero T
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | scale b _ ih => exact ih.scale b
  | collide S ha _ _ ih₁ ih₂ => exact ih₁.bilinear ih₂ S ha

/-- This family is linear and jointly continuous on every closed time slab. -/
theorem Solution.linear (h : Solution k d g F) (T : ℝ) : LinearFamily T (Cascade F) :=
  ⟨.zero,fun _ hu => (h.cascade T hu).cont,fun _ _ => Cascade.add,fun b _ => Cascade.scale b⟩

/-- Every generating integral admits an integrable majorant, uniform
in the time and phase variables. -/
theorem Solution.represent (h : Solution k d g F) (T : ℝ) (S : Split) (ha : Poly a)
    (hu : Cascade F U) (hv : Cascade F V) :
    Representation T (Cascade F) (fun t z p => a p * pair S U V t z p) := by
  have hU := h.cascade T hu
  have hV := h.cascade T hv
  obtain ⟨W,hW,hw⟩ := hU.dominated hV S ha
  exact ⟨fun _ ht => hU.integrable hV S ha ht,fun _ => ⟨W,hW,fun t ht z _ => hw t ht z⟩,
    _,.collide S ha hu hv,fun _ _ _ => rfl⟩

/-- Closure of the family under every phase differentiation on the
closed slab. -/
theorem Solution.phase (h : Solution k d g F) (T : ℝ) (hu : Cascade F U) (v : Phase) :
    ∃ U', Cascade F U' ∧ ∀ t ∈ Icc 0 T, ∀ z, HasLineDerivAt ℝ (U t) (U' t z) z v := by
  induction hu with
  | base l => exact ⟨_,.base (v::l),(h.jets T).deriv l v⟩
  | zero => exact ⟨_,.zero,fun _ _ _ => hasDerivAt_const _ _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    refine ⟨_,.add hu' hv',fun t ht z => ?_⟩
    have h₁ := hd t ht z
    have h₂ := hg t ht z
    unfold HasLineDerivAt at h₁ h₂
    exact h₁.add h₂
  | scale b _ ih =>
    obtain ⟨U',hu',hd⟩ := ih
    refine ⟨_,.scale b hu',fun t ht z => ?_⟩
    have h₁ := hd t ht z
    unfold HasLineDerivAt at h₁
    exact h₁.const_mul b
  | @collide S a ha U V hu hv ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    have hrep := h.represent T S ha hu hv
    have hdiff := (h.represent T S ha hu' hv).add (h.represent T S ha hu hv') (h.linear T)
    obtain ⟨H,hH,he⟩ := hdiff.value
    refine ⟨_,hH,fun t ht z => ?_⟩
    have hd' := hrep.differentiate hdiff (fun _ => t) (fun r => z + r • v)
      (x := 0) (Eventually.of_forall fun _ => ht) (by fun_prop)
      (Eventually.of_forall fun s => pair_phase (hd t ht) (hg t ht) S a z s)
    rw [zero_smul,add_zero,he t ht z] at hd'
    exact hd'

private theorem Solution.phase_interior (h : Solution k d g F) (T : ℝ)
    (hu : Cascade F U) (v : Phase) :
    ∃ U', Cascade F U' ∧ ∀ t ∈ Ioo 0 T, ∀ z, HasLineDerivAt ℝ (U t) (U' t z) z v := by
  obtain ⟨U',hu',hd⟩ := h.phase T hu v
  exact ⟨U',hu',fun t ht => hd t (Ioo_subset_Icc_self ht)⟩

/-- The integrated equation for any mixed phase derivative. -/
theorem Solution.jet_equation (h : Solution k d g F) (hT : 0 < T) (l : List Phase) :
    ∃ W, Cascade F W ∧ ∀ t ∈ Icc 0 T, ∀ z, jet F l t z =
      jet F l 0 z + ∫ u in Icc 0 t, W u z := by
  induction l with
  | nil =>
    refine ⟨_,cascade_collision k F,fun t ht z => ?_⟩
    have h₀ : F 0 z = g z := by
      simpa [integral_Icc_eq_integral_Ioc] using h.equation 0 le_rfl z
    change F t z = F 0 z + _
    rw [h₀]
    exact h.equation t ht.1 z
  | cons v l ih =>
    obtain ⟨W,hW,hw⟩ := ih
    obtain ⟨V,hV,hv⟩ := h.phase T hW v
    exact ⟨V,hV,integral_phase_swap hT (h.cascade T hW).cont (h.cascade T hV).cont
      hw ((h.jets T).deriv l v) hv⟩

/-- The joint derivative of a scalar field in time and phase space. -/
private abbrev Joint := ℝ × Phase → (ℝ × Phase) →L[ℝ] ℝ

private theorem Solution.joint (h : Solution k d g F) (hT : 0 < T)
    (hu : Cascade F U) (ht : TimeMember T F U) :
    ∃ D : Joint, (∀ v, Cascade F (fun t z => D (t,z) v)) ∧
      ∀ t ∈ Ioo 0 T, ∀ z : Phase,
        HasFDerivAt (fun q : ℝ × Phase => U q.1 q.2) (D (t,z)) (t,z) := by
  obtain ⟨D,hD,hd⟩ := (h.linear T).slab_rule hT hu ht (h.phase_interior T hu)
  exact ⟨D,hD,fun t ht z => (hd (t,z) ⟨Ioo_subset_Icc_self ht,mem_univ _⟩).hasFDerivAt
    (slab_mem_nhds ht z)⟩

/-- Time derivative along the moving input to a collision. -/
private def shifted (D : Joint) (b : CollisionSpace → Vel) : Integrand :=
  fun t z p => D (t,shift t z (b p)) (1, -(b p), 0)

private theorem Solution.represent_left (h : Solution k d g F) (T : ℝ) (S : Split) (ha : Poly a)
    {D : Joint} (hD : ∀ v, Cascade F (fun t z => D (t,z) v)) (hv : Cascade F V) :
    Representation T (Cascade F) (fun t z p =>
      a p * (shifted D S.left t z p * V t (shift t z (S.right p)))) := by
  obtain ⟨n,c,hc,v,he⟩ := time_coefficients S.left S.left_cont (fun p => (S.displacements p).1)
  let A : Fin n → Integrand := fun i t z p =>
    a p * c i p * pair S (fun u y => D (u,y) (v i)) V t z p
  have ha' (i : Fin n) : Representation T (Cascade F) (A i) :=
    h.represent T S (ha.mul (hc i)) (hD (v i)) hv
  have he' (t : ℝ) (z : Phase) (p : CollisionSpace) :
      a p * (shifted D S.left t z p * V t (shift t z (S.right p))) = ∑ i, A i t z p := by
    simp only [shifted,he p,map_sum,map_smul,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold A pair
    ring
  simp only [he']
  exact Representation.sum (h.linear T) Finset.univ A ha'

private theorem Solution.represent_right (h : Solution k d g F) (T : ℝ) (S : Split) (ha : Poly a)
    {D : Joint} (hu : Cascade F U) (hD : ∀ v, Cascade F (fun t z => D (t,z) v)) :
    Representation T (Cascade F) (fun t z p =>
      a p * (U t (shift t z (S.left p)) * shifted D S.right t z p)) := by
  let S' : Split := ⟨S.right,S.left,S.right_cont,S.left_cont,fun x c p =>
    (add_comm _ _).trans (S.energy x c p)⟩
  simp only [mul_comm (U _ _) (shifted _ _ _ _ _)]
  exact h.represent_left T S' ha hD hu

private theorem Solution.time_collision (h : Solution k d g F) (hT : 0 < T)
    (S : Split) (ha : Poly a) (hu : Cascade F U) (hv : Cascade F V)
    (ht : TimeMember T F U) (hs : TimeMember T F V) :
    TimeMember T F (bilinear S a U V) := by
  obtain ⟨D,hD,hd⟩ := h.joint hT hu ht
  obtain ⟨B,hB,hb⟩ := h.joint hT hv hs
  have hrep := h.represent T S ha hu hv
  have hdiff := (h.represent_left T S ha hD hv).add
    (h.represent_right T S ha hu hB) (h.linear T)
  obtain ⟨H,hH,he⟩ := hdiff.value
  refine ⟨H,hH,fun t ht z => ?_⟩
  rw [← he t (Ioo_subset_Icc_self ht) z]
  refine hrep.differentiate hdiff id (fun _ => z) (Icc_mem_nhds ht.1 ht.2) continuousAt_const ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu'
  intro p
  rw [← mul_add]
  exact ((time_shift hd hu' z (S.left p)).mul
    (time_shift hb hu' z (S.right p))).const_mul (a p)

/-- Every interior time derivative has a representative that belongs to
the same family and extends continuously to the closed slab. -/
theorem Solution.time (h : Solution k d g F) (hT : 0 < T) (hu : Cascade F U) :
    TimeMember T F U := by
  induction hu with
  | base l =>
    obtain ⟨W,hW,hw⟩ := h.jet_equation hT l
    exact ⟨W,hW,integral_time_deriv (h.cascade T hW).cont hw⟩
  | zero => exact ⟨_,.zero,fun _ _ _ => hasDerivAt_const _ _⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    exact ⟨_,.add hu' hv',fun t ht z => (hd t ht z).add (hg t ht z)⟩
  | scale b _ ih =>
    obtain ⟨U',hu',hd⟩ := ih
    exact ⟨_,.scale b hu',fun t ht z => (hd t ht z).const_mul b⟩
  | collide S ha hu hv ih₁ ih₂ => exact h.time_collision hT S ha hu hv ih₁ ih₂

/-- Joint smoothness from time zero to an arbitrary positive endpoint
in free transport coordinates. -/
theorem Solution.moving_smooth (h : Solution k d g F) (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ) := by
  have hE := h.linear T
  exact regular_family hT (Cascade F) hE.cont hE.add hE.smul
    (fun _ => h.time hT) (fun _ => h.phase_interior T) _ (cascade_self _)

end BoltzmannBlowup.Schwartz
