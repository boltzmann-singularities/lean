module

public import BoltzmannBlowup.Fluid.Pulse.Tail

/-!
# Uniform high-order bounds and removal of the cutoff

For `sec:perturbation`, the estimates for every order are uniform in
the upper cutoff. Local equality transfers the same bounds to the
untruncated data. The low-order estimates also give the boundedness
through order three stated in `th:main`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Pulse

variable {ε T d : ℝ} {S : Packets} {N : ℕ}

private theorem partial_jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : ℕ) (x : E) (m : ℕ) (f : ℕ → E → ℝ) {C w : ℝ} (hC : 0 < C) (hw : 0 ≤ w)
    (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (h : ∀ k, ‖iteratedFDeriv ℝ m (f k) x‖ ≤ C * rate (N+k) * w) :
    ‖iteratedFDeriv ℝ m (fun y => ∑ k ∈ Finset.range J, f k y) x‖ ≤ C * tail N * w := by
  rw [iteratedFDeriv_sum (fun k _ => (hf k).of_le (by simp)), Finset.sum_apply]
  exact (norm_sum_le _ _).trans (partial_bound hC.le hw N J h)

/-- Uniform derivative estimates for all truncated data. -/
theorem ReadyFrom.cut_derivatives (hN : ReadyFrom S N) (hε : 0 < ε) (hT : 0 < T)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    DerivativeBounds ε T (cut ε T S d N) := by
  constructor
  · intro m
    obtain ⟨C,hC,h⟩ := S.initial_rate hε hT hl hd m
    refine ⟨C * tail N, mul_nonneg hC.le (tail_nonneg _), fun J x v => ?_⟩
    rw [mul_assoc (C * tail N)]
    exact partial_jet J (x,v) m
      (fun k => Function.uncurry (cell ε T S d (N+k) 0)) hC
      (mul_nonneg (pow_nonneg (bracket_pos x).le _) (narrow_pos _ _ _ _ _ _).le)
      (fun k => (hN.add k).cell_smooth _ _ _ _) (fun k => h _ (hN.add k) x v)
  · intro m
    obtain ⟨C,hC,h⟩ := S.joint_rate hε T hl hd m
    refine ⟨C * tail N, mul_nonneg hC.le (tail_nonneg _), fun J x v => ?_⟩
    exact partial_jet J 0 m
      (fun k => transform ε T (cell ε T S d (N+k)) x v) hC
      (narrow_pos _ _ _ _ _ _).le
      (fun k => transform_smooth ((hN.add k).cell_smooth _ _ _ _) _ _ _ _)
      (fun k => h _ (hN.add k) x v)

/-- The transformed functions also stabilise near the identity. -/
theorem eventually_cut_joint (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ)
    (N : ℕ) (x v : Vel) :
    ∀ᶠ J in atTop, transform ε T (cut ε T S d N J) x v
      =ᶠ[𝓝 0] transform ε T (pulse ε T S d N) x v := by
  let f (q : Param) := (x + q.1 x - (T/ε) • q.2, v + q.1 v + q.2)
  have hf : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝 0) (𝓝 (x,v)) := by simpa [f] using hf.tendsto 0
  filter_upwards [eventually_cut_phase hε T S d N 0 (x,v)] with J hJ
  have he := hJ.comp_tendsto ht
  change transform ε T (cut ε T S d N J) x v =ᶠ[𝓝 0] transform ε T (pulse ε T S d N) x v at he
  exact he

/-- The bounds needed in the commuting vector field argument pass to the full data. -/
theorem pulse_derivatives (hε : 0 < ε)
    (h : DerivativeBounds ε T (cut ε T S d N)) :
    DerivativeBounds ε T (fun _ => pulse ε T S d N) := by
  constructor
  · intro m
    obtain ⟨C,hC,hb⟩ := h.ordinary m
    refine ⟨C,hC,fun _ x v => ?_⟩
    obtain ⟨J,hJ⟩ := (eventually_cut_phase hε T S d N 0 (x,v)).exists
    exact (congrArg norm (hJ.iteratedFDeriv ℝ m).eq_of_nhds).symm.trans_le (hb J x v)
  · intro m
    obtain ⟨C,hC,hb⟩ := h.joint m
    refine ⟨C,hC,fun _ x v => ?_⟩
    obtain ⟨J,hJ⟩ := (eventually_cut_joint hε T S d N x v).exists
    exact (congrArg norm (hJ.iteratedFDeriv ℝ m).eq_of_nhds).symm.trans_le (hb J x v)

/-- Global boundedness of all phase derivatives of the initial pulse
through order three. -/
theorem ReadyFrom.pulse_three (hN : ReadyFrom S N) (hε : 0 < ε) (T : ℝ)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) (m : ℕ) (hm : m ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖iteratedFDeriv ℝ m
      (Function.uncurry (pulse ε T S d N 0)) p‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := S.three_rate hε T hl hd hm
  refine ⟨C * tail N * 1, mul_nonneg (mul_nonneg hC.le (tail_nonneg _)) zero_le_one, fun p => ?_⟩
  obtain ⟨J,hJ⟩ := (eventually_cut_phase hε T S d N 0 p).exists
  rw [← (hJ.iteratedFDeriv ℝ m).eq_of_nhds]
  exact partial_jet J p m
    (fun k => Function.uncurry (cell ε T S d (N+k) 0)) hC zero_le_one
    (fun k => (hN.add k).cell_smooth _ _ _ _)
    (fun k => by rw [mul_one]; exact h _ (hN.add k) p)

end BoltzmannBlowup.Fluid.Pulse
