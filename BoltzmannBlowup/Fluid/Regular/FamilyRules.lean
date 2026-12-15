module

public import BoltzmannBlowup.Fluid.Regular.Family

/-!
# Differentiating the generated family

For `sec:regular`, the displacements in physical coordinates depend on
neither time nor the observation phase point. Both time and space
differentiation of a collision pair thus use the ordinary product rule
without differentiating the velocities or the measure.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Topology
open BoltzmannBlowup.Regular (Split phase_line_at)

namespace BoltzmannBlowup.Fluid.Regular

variable {S : ℝ} {F U V : Material}

private theorem pair_phase {U' V' : Material} {v : Phase} {t : ℝ}
    (hu : ∀ z, HasLineDerivAt ℝ (U t) (U' t z) z v)
    (hv : ∀ z, HasLineDerivAt ℝ (V t) (V' t z) z v)
    (P : Split) (z : Phase) (s : ℝ) (p : CollisionSpace) :
    HasDerivAt (fun r => pairTerm P U V t (z + r • v) p)
      (pairTerm P U' V t (z + s • v) p + pairTerm P U V' t (z + s • v) p) s := by
  have h₁ := phase_line_at (hu (z + (0,P.left p) + s • v))
  have h₂ := phase_line_at (hv (z + (0,P.right p) + s • v))
  have he (r : ℝ) (b : Vel) : z + r • v + (0,b) = z + (0,b) + r • v := add_right_comm ..
  simp only [pairTerm,he]
  exact h₁.mul h₂

/-- The generated family is closed under all phase directional derivatives
on the closed time interval. -/
theorem FlowFamily.phase (hu : FlowFamily F U) (hj : PhysicalJets S F) (v : Phase) :
    ∃ U', FlowFamily F U' ∧ ∀ t ∈ Icc 0 S, ∀ z, HasLineDerivAt ℝ (U t) (U' t z) z v := by
  induction hu with
  | base l => exact ⟨_,.base (v::l),hj.deriv l v⟩
  | zero => exact ⟨_,.zero,fun _ _ _ => hasDerivAt_const _ _⟩
  | add hu hv ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    refine ⟨_,.add hu' hv',fun t ht z => ?_⟩
    have h₁ := hd t ht z
    have h₂ := hg t ht z
    unfold HasLineDerivAt at h₁ h₂
    exact h₁.add h₂
  | scale b hu ih =>
    obtain ⟨U',hu',hd⟩ := ih
    refine ⟨_,.scale b hu',fun t ht z => ?_⟩
    have h₁ := hd t ht z
    unfold HasLineDerivAt at h₁
    exact h₁.const_mul b
  | component c hu ih =>
    obtain ⟨U',hu',hd⟩ := ih
    refine ⟨_,.add (.scale (c v.2) hu) (.component c hu'),fun t ht z => ?_⟩
    have h₁ : HasLineDerivAt ℝ (fun y : Phase => c y.2) (c v.2) z v :=
      (c.comp (ContinuousLinearMap.snd ℝ Vel Vel)).hasFDerivAt.hasLineDerivAt v
    have h₂ := hd t ht z
    unfold HasLineDerivAt at h₁ h₂
    have hm := h₁.mul h₂
    rw [zero_smul,add_zero] at hm
    exact hm
  | @collide P U V hu hv ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    have hrep := hj.represent P hu hv
    have hdiff := (hj.represent P hu' hv).add (hj.represent P hu hv') hj.linear
    obtain ⟨H,hH,h⟩ := hdiff.value
    refine ⟨_,hH,fun t ht z => ?_⟩
    have hd' := hrep.differentiate hdiff (fun _ => t) (fun r => z + r • v)
      (x := 0) (Eventually.of_forall fun _ => ht) (by fun_prop)
      (Eventually.of_forall fun s => pair_phase (hd t ht) (hg t ht) P z s)
    rw [zero_smul,add_zero,h t ht z] at hd'
    exact hd'

/-- A time derivative in the interior represented in the same family. -/
def TimeRule (S : ℝ) (F U : Material) : Prop :=
  ∃ U', FlowFamily F U' ∧ ∀ t ∈ Ioo 0 S, ∀ z, HasDerivAt (fun s => U s z) (U' t z) t

/-- The time rule extends from all phase jets of the given field to the
whole family of expressions. -/
theorem FlowFamily.time (hu : FlowFamily F U) (hj : PhysicalJets S F)
    (hbase : ∀ l, TimeRule S F (phaseJet F l)) : TimeRule S F U := by
  induction hu with
  | base l => exact hbase l
  | zero => exact ⟨_,.zero,fun _ _ _ => hasDerivAt_const _ _⟩
  | add hu hv ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    exact ⟨_,.add hu' hv',fun t ht z => (hd t ht z).add (hg t ht z)⟩
  | scale b hu ih =>
    obtain ⟨U',hu',hd⟩ := ih
    exact ⟨_,.scale b hu',fun t ht z => (hd t ht z).const_mul b⟩
  | component c hu ih =>
    obtain ⟨U',hu',hd⟩ := ih
    exact ⟨_,.component c hu',fun t ht z => (hd t ht z).const_mul (c z.2)⟩
  | @collide P U V hu hv ih₁ ih₂ =>
    obtain ⟨U',hu',hd⟩ := ih₁
    obtain ⟨V',hv',hg⟩ := ih₂
    have hrep := hj.represent P hu hv
    have hdiff := (hj.represent P hu' hv).add (hj.represent P hu hv') hj.linear
    obtain ⟨H,hH,h⟩ := hdiff.value
    refine ⟨_,hH,fun t ht z => ?_⟩
    have hI : ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 S := isOpen_Ioo.mem_nhds ht
    have hd' := hrep.differentiate hdiff (fun s => s) (fun _ => z)
      (hI.mono fun _ hs => Ioo_subset_Icc_self hs) continuousAt_const
      (hI.mono fun s hs p => (hd s hs (z+(0,P.left p))).mul (hg s hs (z+(0,P.right p))))
    rw [h t (Ioo_subset_Icc_self ht) z] at hd'
    exact hd'

end BoltzmannBlowup.Fluid.Regular
