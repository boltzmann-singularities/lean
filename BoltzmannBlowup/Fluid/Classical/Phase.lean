module

public import BoltzmannBlowup.Fluid.Classical.Compactness

/-!
# Regularity before the focus and local velocity moments

Section 5, `eq:control`. The estimates of the upper derivatives from each
closed slab agree on the entire half-open interval. On bounded spatial
sets the narrow part of the weight has extra decay. Together with the
strengthened power 11/2 this yields local integrable majorants with two
velocity moments at every order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- All statements about phase derivatives on the open-ended slab. -/
structure PhaseRegular (ε T : ℝ) (F : Gas) : Prop where
  /-- The phase slices are smooth. -/
  smooth : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (Function.uncurry (F t))
  /-- The phase derivatives are jointly continuous. -/
  continuous : ∀ m : ℕ, ContinuousOn (Function.uncurry (jet m F)) (Ico 0 T ×ˢ univ)
  /-- The derivative bound on each closed subinterval. -/
  bound : ∀ m : ℕ, ∀ S ∈ Ico 0 T, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 S, Ordinary ε T t F m D

variable {ε T S U B : ℝ} {F : Gas} {g : ℕ → Gas}

/-- Phase regularity of the mild solution by smooth approximation. -/
theorem phase_regular (hε : 0 < ε) (hTU : T ≤ U) (hB : 0 ≤ B)
    (hF : Mild.Solution ε T U B F) (hg : Data ε T F g) : PhaseRegular ε T F := by
  have hp (S : ℝ) (hS : S ∈ Ico 0 T) :
      (∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (Function.uncurry (F t))) ∧
      (∀ m : ℕ, ContinuousOn (Function.uncurry (jet m F)) (Icc 0 S ×ˢ univ)) ∧
      ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc 0 S, Ordinary ε T t F m D := by
    obtain ⟨q⟩ := scheme hε hS.1 hS.2 hTU hB hF hg
    obtain ⟨_,h⟩ := estimates hε hS.1 hS.2
    exact q.regular hε hS.1 hS.2 h (hF.restrict (hS.2.le.trans hTU)).continuous
  refine ⟨fun t ht => (hp t ht).1 t ⟨ht.1,le_rfl⟩, ?_, fun m S hS => (hp S hS).2.2 m⟩
  intro m p hps
  obtain ⟨S,htS,hST⟩ := exists_between hps.1.2
  have hS : S ∈ Ico 0 T := ⟨hps.1.1.trans htS.le,hST⟩
  refine ((hp S hS).2.1 m p ⟨⟨hps.1.1,htS.le⟩,hps.2⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    ((continuous_fst.tendsto p).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds htS)] with q hq hq'
  exact ⟨⟨hq.1.1,hq'.le⟩,hq.2⟩

/-- Before the focus the stronger weight has uniform decay of order 11/2
on spatial balls. -/
theorem local_weight (hε : 0 < ε) (hST : S < T) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 S, ∀ x v : Vel, ‖x‖ ≤ R →
      weight ε T t x v ≤ C * bracket v ^ (-(11 : ℝ)/2) := by
  obtain ⟨c,hc,hgap⟩ := cone_parameter hε hST
  let K := (2*c + 1 + |R|) / (2*c)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K ^ ((11:ℝ)/2) + 1,by positivity,?_⟩
  intro t ht x v hx
  have hh := (local_velocity hε ht hc hgap hx v).trans
    (mul_le_mul_of_nonneg_left (Gain.bracket_le_narrow_bracket ε T t x v) hK.le)
  have ha := Gain.decay_compare (bracket_pos v) (bracket_pos _) hK
    (by norm_num : 0 ≤ (11:ℝ)/2) hh
  rw [weight,narrow,add_mul,one_mul,neg_div]
  refine add_le_add (le_trans ?_ ha) le_rfl
  refine (mul_le_of_le_one_left (Real.rpow_nonneg (bracket_pos _).le _)
    (Gain.decay_le_one (by norm_num [decayP] : 0 ≤ decayP) _)).trans ?_
  exact Gain.decay_mono (by norm_num : (11:ℝ)/2 ≤ 8) _

/-- An integrable majorant for each phase derivative on compact subsets
of spacetime, including the velocity weight for energy. -/
theorem PhaseRegular.moments (h : PhaseRegular ε T F) (hε : 0 < ε) (m : ℕ)
    (S : ℝ) (hS : S ∈ Ico 0 T) (R : ℝ) :
    ∃ b : Vel → ℝ, Integrable b ∧ ∀ t ∈ Icc 0 S, ∀ x v : Vel, ‖x‖ ≤ R →
      bracket v ^ 2 * ‖jet m F t (x,v)‖ ≤ b v := by
  obtain ⟨C,hC,hc⟩ := local_weight hε hS.2 R
  obtain ⟨D,hD,hd⟩ := h.bound m S hS
  refine ⟨_,(Gain.integrable_bracket (by norm_num : 3 < (7:ℝ)/2)).const_mul
    (D * (1+|R|)^m * C),?_⟩
  intro t ht x v hx
  have hb := (bracket_le x).trans (add_le_add (le_refl (1 : ℝ)) (hx.trans (le_abs_self _)))
  have hb' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos x).le hb m) hD
  have hj := (hd t ht x v).trans (mul_le_mul hb' (hc t ht x v hx)
    (weight_pos ..).le (by positivity))
  refine (mul_le_mul_of_nonneg_left hj (sq_nonneg _)).trans_eq ?_
  have he : bracket v ^ 2 * bracket v ^ (-(11:ℝ)/2) = bracket v ^ (-((7:ℝ)/2)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add (bracket_pos v)]
    norm_num
  rw [← he]
  ring

end BoltzmannBlowup.Fluid.Classical
