module

public import Boltzmann.Fast.Joint
public import Boltzmann.Radial.Sharpness
public import Boltzmann.Main

/-!
# Exact joint differentiability at the focus

The mixed estimates in Theorem 1(ii) imply joint Cᵏ regularity on the
closed slab. We use the finite-order version of the phase and time
argument in `Fast.smooth_of_evolution`. The limit in `eq:blow` (1.4)
excludes even one-sided joint Cᵏ⁺¹ regularity at the focus.

See `PhaseRegular.contDiffOn` and `FocusingSolution.exact_joint_order`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology Fast
open scoped ContDiff

variable {j i n : ℕ} {f : Gas}

private theorem slab_time (hr : PhaseRegular j f) (hi : i < j) :
    TimeOn (Icc 0 2) (slabD i f) (slabD (i+1) f) := by
  intro t ht x v
  have h := (hr.time x v).differentiableOn_iteratedDerivWithin
    (m := i) (by exact_mod_cast hi) (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2))
  rw [slabD, iteratedDerivWithin_succ]
  exact (h t ht).hasDerivWithinAt

/-- Cartesian phase derivatives commute with time differentiation up to
order j, including at both endpoints of the slab. -/
theorem PhaseRegular.slabD_chain (hr : PhaseRegular j f) (hi : i ≤ j)
    (I : List PhaseIndex) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    slabD i (chain I f) t x v = chain I (slabD i f) t x v := by
  induction i generalizing t with
  | zero => simp
  | succ i ih =>
    have h := ((slab_time hr hi).chain (jets_slabD hr (by omega)) (jets_slabD hr hi) I)
      t ht x v
    rw [slabD, iteratedDerivWithin_succ]
    refine Eq.trans (derivWithin_congr ?_ ?_) (h.derivWithin (uniqueDiffOn_Icc (by norm_num) _ ht))
    · exact fun _ hs => ih (by omega) hs
    · exact ih (by omega) ht

/-- A phase derivative of a time derivative of order i has simultaneous
regularity through every order n with i + n ≤ j. -/
theorem PhaseRegular.mixed_contDiffOn (hr : PhaseRegular j f) (hin : i + n ≤ j)
    (I : List PhaseIndex) :
    ContDiffOn ℝ n (jointGas (chain I (slabD i f))) (Icc 0 2 ×ˢ univ) := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 2 ×ˢ (univ : Set (Vel × Vel))) :=
    (uniqueDiffOn_Icc (by norm_num)).prod uniqueDiffOn_univ
  induction n generalizing i I with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (jets_slabD hr hin).joint I
  | succ n ih =>
    have hj := jets_slabD hr (show i ≤ j by omega)
    have hj' := jets_slabD hr (show i+1 ≤ j by omega)
    have ht := (slab_time hr (show i < j by omega)).chain hj hj' I
    have hd := fun z hz => ht.jointDerivative (hj.chain I) (hj'.chain I) (z := z) hz
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin hu]
    refine ⟨fun z hz => (hd z hz).differentiableWithinAt, by simp, ?_⟩
    have hphase : ContDiffOn ℝ n
        (fun z => ∑ l, jointGas (axis l (chain I (slabD i f))) z • component l)
        (Icc 0 2 ×ˢ univ) := by
      refine ContDiffOn.sum fun l _ => ?_
      rw [← chain_last]
      exact (ih (i := i) (by omega) _).smul contDiffOn_const
    have hjoint : ContDiffOn ℝ n
        (jointDerivative (chain I (slabD i f)) (chain I (slabD (i+1) f))) (Icc 0 2 ×ˢ univ) :=
      ((ih (i := i+1) (by omega) I).smul contDiffOn_const).add (hphase.clm_comp contDiffOn_const)
    exact hjoint.congr fun z hz => (hd z hz).fderivWithin (hu z hz)

/-- Full joint regularity on the slab, with one-sided derivatives
at times zero and two. -/
theorem PhaseRegular.contDiffOn (hr : PhaseRegular j f) :
    ContDiffOn ℝ j (jointGas f) (Icc 0 2 ×ˢ univ) := by
  simpa only [chain_nil, slabD_zero] using hr.mixed_contDiffOn (Nat.zero_add j).le []

private theorem finite_left_limit {g : ℝ → ℝ}
    (h : ContDiffWithinAt ℝ n g (Iic 1) 1) :
    ¬ Tendsto (iteratedDeriv n g) (𝓝[<] 1) atBot := by
  obtain ⟨u, hu, _, hc⟩ := h.contDiffOn le_rfl (by simp)
  rw [insert_eq_of_mem (show (1 : ℝ) ∈ Iic 1 by simp)] at hu
  obtain ⟨a, ha, hs⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp hu
  have hd := hc.mono hs
  have h₁ := hd.continuousOn_iteratedDerivWithin (m := n) le_rfl (uniqueDiffOn_Icc ha)
  have ht : ContinuousWithinAt (iteratedDerivWithin n g (Icc a 1)) (Iio 1) 1 :=
    (h₁ 1 ⟨ha.le, le_rfl⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT ha) Ioo_subset_Icc_self)
  apply not_tendsto_atBot_of_tendsto_nhds (ht.tendsto.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT ha] with t h'
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ha)
    (hd.contDiffAt (Icc_mem_nhds h'.1 h'.2)) (Ioo_subset_Icc_self h')

/-- At every phase point of the ball, the joint regularity in Theorem 1
is sharp even when time is restricted to the left of the focus. -/
theorem FocusingSolution.exact_joint_order {p γ s ε δ c C : ℝ} {N : Bool}
    {L : AngularLaw s N} {A : ℕ → ℝ} (hf : FocusingSolution p γ s L ε δ c C A f)
    (hε : 0 < ε) (hc : 0 < c) :
    ContDiffOn ℝ (k p γ s) (jointGas f) (Icc 0 2 ×ˢ univ) ∧
      ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
        ¬ ContDiffWithinAt ℝ (↑(k p γ s + 1)) (jointGas f) (Iic 1 ×ˢ univ) (1,x,v) := by
  refine ⟨hf.regular.contDiffOn, ?_⟩
  intro x v hxv h
  have ht : ContDiffWithinAt ℝ (↑(k p γ s + 1)) (fun t => f t x v) (Iic 1) 1 :=
    h.comp (f := fun t => (t, x, v)) 1 (by fun_prop) (fun _ ht => ⟨ht, mem_univ _⟩)
  exact finite_left_limit ht (hf.blowup.tendsto_atBot hε hc hxv)

end Boltzmann
