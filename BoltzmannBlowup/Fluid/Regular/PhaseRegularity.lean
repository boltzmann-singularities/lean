module

public import BoltzmannBlowup.Fluid.Regular.DifferenceRules
public import BoltzmannBlowup.Regularity.PhaseDerivative
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smooth phase variables and continuous jets

The second difference bound in `sec:regular` gives a Fréchet derivative
and a uniform error for each line quotient. Passing to the limit in one
increment preserves difference estimates of arbitrary remaining order.
This proves smoothness of every phase slice and joint continuity with
time of each mixed derivative.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff
open BoltzmannBlowup.Regular (diff diff_const_mul diff_cons SecondBound derivative_of_increments
  continuous_line_deriv eventually_short_step)

namespace BoltzmannBlowup.Fluid.Regular

variable {ι : Type*} {S : ℝ} {F : ι → Material}

/-- Local phase Lipschitz bound uniform over a regular family. -/
theorem SmoothBounds.first (hf : SmoothBounds S F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i t, t ∈ Icc 0 S → ∀ z h : Phase, ‖h‖ ≤ 1 →
      |F i t (z+h) - F i t z| ≤ A * ‖h‖ := by
  obtain ⟨A,hA,ha⟩ := hf.estimates 1
  refine ⟨A,hA,fun i t ht z h hh => ?_⟩
  have h₀ : Short [] := by simp [Short,BoltzmannBlowup.Regular.Small]
  simpa only [diff,steps,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    using ha i t ht [h] (h₀.cons hh) rfl z

/-- Uniform local quadratic error control. -/
theorem SmoothBounds.second (hf : SmoothBounds S F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i t, t ∈ Icc 0 S → ∀ z, SecondBound (F i t) z B := by
  obtain ⟨B,hB,hb⟩ := hf.estimates 2
  refine ⟨B,hB,fun i t ht z h k hh hk => ?_⟩
  have h₀ : Short [] := by simp [Short,BoltzmannBlowup.Regular.Small]
  have h₂ := hb i t ht [h,k] ((h₀.cons hk).cons hh) rfl z
  simp only [diff,steps,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h₂
  exact h₂.trans_eq (by ring)

/-- Differentiability at every phase point of each time slice. -/
theorem SmoothBounds.differentiable (hf : SmoothBounds S F) (i : ι)
    {t : ℝ} (ht : t ∈ Icc 0 S) : Differentiable ℝ (F i t) := by
  obtain ⟨_,_,h₁⟩ := hf.first
  obtain ⟨_,_,h₂⟩ := hf.second
  exact fun z => (derivative_of_increments (h₁ i t ht z) (h₂ i t ht z)).1

private theorem tendsto_diff {f : Phase → ℝ} {Q : ℝ → Phase → ℝ}
    (hq : ∀ z, Tendsto (fun r => Q r z) (𝓝[≠] 0) (𝓝 (f z))) (l : List Phase) (z : Phase) :
    Tendsto (fun r => diff (Q r) l z) (𝓝[≠] 0) (𝓝 (diff f l z)) := by
  induction l generalizing z with
  | nil => exact hq z
  | cons h l ih => exact (ih (z+h)).sub (ih z)

/-- Every phase line derivative belongs to the same regularity class. -/
theorem SmoothBounds.line (hf : SmoothBounds S F) (h : Phase) :
    SmoothBounds S (fun i t z => lineDeriv ℝ (F i t) z h) := by
  refine ⟨fun i => ?_,fun n => ?_⟩
  · obtain ⟨A,_,h₁⟩ := hf.first
    obtain ⟨B,_,h₂⟩ := hf.second
    exact continuous_line_deriv (F := F i) (b := fun _ => B)
      (hf.cont i) continuous_const (h₂ i) (fun t ht z => ⟨A,h₁ i t ht z⟩) h
  obtain ⟨A,hA,ha⟩ := hf.estimates (n+1)
  refine ⟨A * ‖h‖,by positivity,fun i t ht l hl hn z => ?_⟩
  let Q := fun (r : ℝ) (w : Phase) => BoltzmannBlowup.Regular.quotient (F i t) w h r
  have hq (w : Phase) : Tendsto (fun r => Q r w) (𝓝[≠] 0) (𝓝 (lineDeriv ℝ (F i t) w h)) :=
    ((hf.differentiable i ht w).lineDifferentiableAt (v := h)).hasLineDerivAt.tendsto_slope_zero
  refine le_of_tendsto (tendsto_diff hq l z).abs ?_
  filter_upwards [eventually_short_step h,eventually_mem_nhdsWithin] with r hr hn'
  have hne : r ≠ 0 := hn'
  have hi := ha i t ht ((r • h)::l) (hl.cons hr) (by rw [List.length_cons,hn]) z
  unfold Q BoltzmannBlowup.Regular.quotient
  rw [diff_const_mul,diff_cons,abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hne)]
  unfold steps at hi ⊢
  rw [List.map_cons,List.prod_cons,norm_smul,Real.norm_eq_abs] at hi
  exact hi.trans_eq (by ring)

/-- All prescribed directional derivatives remain regular, including
at the time endpoints. -/
theorem SmoothBounds.mixed (hf : SmoothBounds S F) (l : List Phase) :
    SmoothBounds S (fun i t => InitialChain.mixed (F i t) l) := by
  induction l with
  | nil => exact hf
  | cons h l ih => exact ih.line h

/-- Infinite differentiability in the full phase space. -/
theorem SmoothBounds.smooth (hf : SmoothBounds S F) (i : ι)
    {t : ℝ} (ht : t ∈ Icc 0 S) : ContDiff ℝ ∞ (F i t) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (hf.differentiable i ht).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv_apply]
    have hd := hf.differentiable i ht
    refine ⟨hd,fun h => False.elim (WithTop.coe_ne_top h),fun v => ?_⟩
    have he : (fun z => fderiv ℝ (F i t) z v) = fun z => lineDeriv ℝ (F i t) z v :=
      funext fun z => ((hd z).lineDeriv_eq_fderiv (v := v)).symm
    rw [he]
    exact ih (hf.line v)

/-- Evaluation of an iterated derivative is a fixed list of line
derivatives, independent of the smooth function. -/
theorem iterated_eq_mixed {n : ℕ} (u : Fin n → Phase) :
    ∃ l : List Phase, ∀ f : Phase → ℝ, ContDiff ℝ ∞ f →
      (fun z => iteratedFDeriv ℝ n f z u) = InitialChain.mixed f l := by
  induction n with
  | zero => exact ⟨[],fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨l,he⟩ := ih (Fin.tail u)
    refine ⟨u 0 :: l,fun f hf => ?_⟩
    funext z
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) z :=
      ContDiff.differentiable_iteratedFDeriv (m := n) (n := ((n+1 : ℕ) : ℕ∞ω))
        (by exact_mod_cast Nat.lt_succ_self n) (contDiff_infty.mp hf (n+1)) z
    rw [hd.iteratedFDeriv_succ_apply_left',InitialChain.mixed,← he f hf]
    exact ((hd.continuousMultilinear_apply_const (Fin.tail u)).lineDeriv_eq_fderiv
      (v := u 0)).symm

end BoltzmannBlowup.Fluid.Regular
