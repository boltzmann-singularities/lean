module

public import BoltzmannSoft.Regularity.PhaseSmooth
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Continuity of phase derivatives in operator norm

For the critical Sobolev continuity assertion of Theorem 1 (`theo:main`),
proved in §2.4 after `eq:product` (2.8), the time parameter can approach
zero from the right.
Joint continuity of all fixed-direction derivatives suffices because
phase space is finite-dimensional. The passage to operator norms uses
currying and preserves continuity on the closed slab. The main result
is `phase_frechet_smooth`.
-/

@[expose] public section
noncomputable section

open Set
open scoped ContDiff

namespace BoltzmannSoft.Regular

variable {k : Kernel} {F : Field} {T t : ℝ} {m : ℕ}

/-- Each time slice is smooth in all phase variables. This assertion
uses only the mixed-increment estimates. -/
theorem PhaseBounds.contDiff (hb : PhaseBounds k F T m) (ht : t ∈ Icc 0 T) :
    ContDiff ℝ ∞ (F t) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F m with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (hb.differentiable ht).continuous
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    have hd := hb.differentiable ht
    refine ⟨hd, fun h => False.elim (WithTop.coe_ne_top h), fun v => ?_⟩
    have he : (fun z => fderiv ℝ (F t) z v) = fun z => lineDeriv ℝ (F t) z v :=
      funext fun z => ((hd z).lineDeriv_eq_fderiv (v := v)).symm
    rw [he]
    exact ih (hb.deriv v)

private theorem continuousOn_multilinear {j : ℕ}
    {D : ℝ × Phase → ContinuousMultilinearMap ℝ (fun _ : Fin j => Phase) ℝ}
    (h : ∀ u, ContinuousOn (fun p => D p u) (Icc 0 T ×ˢ univ)) :
    ContinuousOn D (Icc 0 T ×ˢ univ) := by
  induction j with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ Phase ℝ
    have h' : ContinuousOn (e ∘ D) (Icc 0 T ×ˢ univ) := h 0
    exact (e.symm.continuous.comp_continuousOn h').congr
      (fun p _ => (e.symm_apply_apply (D p)).symm)
  | succ j ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => Phase) ℝ
    have h' : ContinuousOn (e ∘ D) (Icc 0 T ×ˢ univ) := by
      refine (contDiffOn_zero (𝕜 := ℝ)).mp (contDiffOn_clm_apply.mpr fun v =>
        contDiffOn_zero.mpr ?_)
      exact ih fun u => h (Fin.cons v u)
    exact (e.symm.continuous.comp_continuousOn h').congr
      (fun p _ => (e.symm_apply_apply (D p)).symm)

private theorem mixed_evaluation (hb : PhaseBounds k F T 0) {j : ℕ} (u : Fin j → Phase) :
    ∃ l : List Phase, l.length = j ∧ ∀ t ∈ Icc 0 T, (fun z => iteratedFDeriv ℝ j (F t) z u) =
      InitialChain.mixed (F t) l := by
  induction j with
  | zero => exact ⟨[], rfl, fun _ _ => rfl⟩
  | succ j ih =>
    obtain ⟨l,hl,he⟩ := ih (Fin.tail u)
    refine ⟨u 0 :: l, by rw [List.length_cons,hl], fun t ht => ?_⟩
    funext z
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j (F t)) z :=
      ContDiff.differentiable_iteratedFDeriv (m := j) (n := ((j + 1 : ℕ) : ℕ∞ω))
        (by exact_mod_cast Nat.lt_succ_self j) (contDiff_infty.mp (hb.contDiff ht) (j+1)) z
    rw [hd.iteratedFDeriv_succ_apply_left', InitialChain.mixed, ← he t ht]
    exact ((hd.continuousMultilinear_apply_const (Fin.tail u)).lineDeriv_eq_fderiv
      (v := u 0)).symm

/-- The phase derivative of each order depends continuously on time and
phase in the multilinear operator norm, and all time slices are smooth. -/
theorem phase_frechet_smooth
    (hc : ContinuousOn (fun p : ℝ × Phase => F p.1 p.2) (Icc 0 T ×ˢ univ))
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ l : List Phase, l.length = j →
      Small l → ∀ z : Phase, |diff (F t) l z| ≤
        C * (l.map norm).prod * Z k j (1/2) z) :
    (∀ i : ℕ, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ i (F p.1) p.2)
      (Icc 0 T ×ˢ univ)) ∧ ∀ t ∈ Icc 0 T, ContDiff ℝ ∞ (F t) := by
  have hb' : PhaseBounds k F T 0 := by simpa only [PhaseBounds, zero_add] using hb
  refine ⟨fun i => continuousOn_multilinear fun u => ?_, fun _ ht => hb'.contDiff ht⟩
  obtain ⟨l,_,he⟩ := mixed_evaluation hb' u
  exact (hb'.mixed hc l).2.congr fun p hp => congrFun (he p.1 hp.1) p.2

/-- Passing from fixed directional derivatives to an operator norm bound
retains the exact spatial and velocity weights for every order. -/
theorem PhaseBounds.frechet_bound (hb : PhaseBounds k F T 0) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (F t) z‖ ≤ C * Z k j (1/2) z := by
  let A := fun p : (Icc (0:ℝ) T) × Phase =>
    (Z k j (1/2) p.2)⁻¹ • iteratedFDeriv ℝ j (F p.1) p.2
  have h (u : Fin j → Phase) : ∃ C : ℝ, ∀ p, ‖A p u‖ ≤ C := by
    obtain ⟨l,hl,he⟩ := mixed_evaluation hb u
    have hm : PhaseBounds k (fun t => InitialChain.mixed (F t) l) T l.length := by
      clear he hl
      induction l with
      | nil => exact hb
      | cons v l ih => exact ih.deriv v
    obtain ⟨C,_,hc⟩ := hm 0
    refine ⟨C,fun p => ?_⟩
    have hp := Z_pos k j (1/2) p.2
    unfold A
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp, Real.norm_eq_abs, congrFun (he _ p.1.property) p.2, mul_comm]
    simpa only [diff, List.map_nil, List.prod_nil, mul_one, Nat.add_zero, hl] using
      hc _ p.1.property [] rfl (by simp [Small]) p.2
  obtain ⟨C,hC⟩ := InitialChain.uniform_norm_family (A := Phase) A h
  refine ⟨max C 1,zero_lt_one.trans_le (le_max_right _ _),fun t ht z => ?_⟩
  have hz := Z_pos k j (1/2) z
  have hs := (hC (⟨t,ht⟩,z)).trans (le_max_left C 1)
  change ‖(Z k j (1/2) z)⁻¹ • iteratedFDeriv ℝ j (F t) z‖ ≤ max C 1 at hs
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),inv_mul_le_iff₀ hz,mul_comm] at hs
  exact hs

end BoltzmannSoft.Regular
