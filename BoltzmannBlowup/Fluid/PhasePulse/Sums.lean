module

public import BoltzmannBlowup.Fluid.PhasePulse.Gradient

/-!
# Summation of the phase gradients

For `eq:data` (3.6), we control the Euclidean length of the gradient
by the sum of the operator norms of the individual derivatives. Local
stabilisation of the phase functions gives equality of the gradients on
a sufficiently long truncation. Fatou's lemma in `Pulse.phase_limit`
then gives the weighted phase estimate on the infinite sum.
The estimates `cut_gradient` and `eventually_gradient` include t = T.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology

namespace BoltzmannBlowup.Fluid.PhasePulse

open Pulse

/-- The two full phase gradient bounds in `eq:data` (3.6), including
integrability of the weighted Euclidean length of the gradient. -/
structure GradientBounds (ε T δ : ℝ) (H : Gas) : Prop where
  /-- The pointwise bound includes the same narrow profile as for the spatial derivatives. -/
  pointwise : ∀ t ∈ Icc 0 T, ∀ x v, gradient H t x v ≤ δ * narrow ε T decayQ t x v
  /-- Smallness in the weighted phase integral. -/
  moment : ∀ t ∈ Icc 0 T,
    Integrable (phaseWeight (7/4) (gradient H t)) (volume.prod volume) ∧
      phaseNorm (7/4) (gradient H t) ≤ δ

variable {ε T d δ : ℝ} {S : Packets} {N : ℕ}

/-- Differentiation of a finite sum followed by the triangle inequality. -/
theorem cut_gradient_le (hN : ReadyFrom S N) (ε T d : ℝ) (J : ℕ) (t : ℝ) (x v : Vel) :
    gradient (cut ε T S d N J) t x v ≤
      ∑ k ∈ Finset.range J, derivative (cell ε T S d (N+k)) t x v := by
  refine (gradient_le_derivative _ _ _ _).trans ?_
  let F k := Function.uncurry (cell ε T S d (N+k) t)
  have h (k : ℕ) : DifferentiableAt ℝ (F k) (x,v) :=
    ((hN.add k).cell_smooth ε T d t).differentiable (by simp) _
  change ‖fderiv ℝ (fun p => ∑ k ∈ Finset.range J, F k p) (x,v)‖ ≤ _
  rw [fderiv_fun_sum (A := F) (fun k _ => h k)]
  exact norm_sum_le _ _

private theorem dominated_sum {g : Vel → Vel → ℝ} {F : ℕ → Vel → Vel → ℝ} {j : ℝ}
    {a : ℕ → ℝ} {I : Finset ℕ} (hg : Continuous (Function.uncurry g))
    (he : ∀ x v, |g x v| ≤ ∑ k ∈ I, |F k x v|)
    (hf : ∀ k ∈ I, Integrable (phaseWeight j (F k)) (volume.prod volume) ∧
      phaseNorm j (F k) ≤ a k) :
    Integrable (phaseWeight j g) (volume.prod volume) ∧ phaseNorm j g ≤ ∑ k ∈ I, a k := by
  let f (k : ℕ) := phaseWeight j (F k)
  have hi (k : ℕ) (hk : k ∈ I) : Integrable (f k) (volume.prod volume) := (hf k hk).1
  have hsum := integrable_finsetSum I hi
  have hle (p : Phase) : phaseWeight j g p ≤ ∑ k ∈ I, f k p := by
    simp only [f, phaseWeight, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (he p.1 p.2) (Real.rpow_nonneg (bracket_pos _).le _)
  have hgi := hsum.mono' (phase_continuous hg j).aestronglyMeasurable
    (ae_of_all _ fun p => by rw [Real.norm_of_nonneg (phase_nonneg _ _ _)]; exact hle p)
  refine ⟨hgi, (integral_mono hgi hsum hle).trans ?_⟩
  rw [integral_finsetSum I hi]
  exact Finset.sum_le_sum fun k hk => (hf k hk).2

/-- The pointwise and weighted bounds hold for every partial sum,
with a geometric tail independent of the upper cutoff. -/
theorem cut_gradient (S : Packets) (hε : 0 < ε) (hT : 0 ≤ T)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, ReadyFrom S N → ∀ J,
      GradientBounds ε T (C * tail N) (cut ε T S d N J) := by
  obtain ⟨A,hA,ha⟩ := derivative_rate S hε hT hl hd
  obtain ⟨B,hB,hb⟩ := derivative_moment_rate S hε hT hl hd
  refine ⟨A+B, add_pos hA hB, fun N hN J => ⟨?_, ?_⟩⟩
  · intro t ht x v
    refine (cut_gradient_le hN ε T d J t x v).trans ?_
    refine (partial_bound hA.le (narrow_pos _ _ _ _ _ _).le N J
      (fun k => ha _ (hN.add k) t ht x v)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB.le) (tail_nonneg _)) (narrow_pos _ _ _ _ _ _).le
  · intro t ht
    have hp := dominated_sum (F := fun k => derivative (cell ε T S d (N+k)) t)
      (a := fun k => B * rate (N+k)) (I := Finset.range J) (j := 7/4)
      (gradient_continuous (hN.cut_smooth ε T d J t))
      (fun x v => by
        rw [abs_of_nonneg (show 0 ≤ gradient (cut ε T S d N J) t x v from Real.sqrt_nonneg _)]
        refine (cut_gradient_le hN ε T d J t x v).trans ?_
        exact Finset.sum_le_sum fun _ _ => le_abs_self _)
      (fun k _ => hb _ (hN.add k) t ht)
    rw [← Finset.mul_sum] at hp
    exact ⟨hp.1, hp.2.trans (mul_le_mul (le_add_of_nonneg_left hA.le) (rate_le_tail _ _)
      (Finset.sum_nonneg fun _ _ => (rate_pos _).le) (add_pos hA hB).le)⟩

/-- At any phase point, the gradients of the partial sums eventually
coincide with the gradient of the pulse. -/
theorem eventually_cut_gradient (hε : 0 < ε) (T : ℝ) (S : Packets) (d : ℝ)
    (N : ℕ) (t : ℝ) (x v : Vel) :
    ∀ᶠ J in atTop, gradient (cut ε T S d N J) t x v = gradient (pulse ε T S d N) t x v := by
  filter_upwards [eventually_cut_phase hε T S d N t (x,v)] with J hJ
  unfold gradient
  rw [hJ.fderiv_eq]

/-- The weighted bounds on all partial sums pass to the full pulse. -/
theorem pulse_gradient (hN : ReadyFrom S N) (hε : 0 < ε)
    (h : ∀ J, GradientBounds ε T δ (cut ε T S d N J)) :
    GradientBounds ε T δ (pulse ε T S d N) := by
  constructor
  · intro t ht x v
    obtain ⟨J,hJ⟩ := (eventually_cut_gradient hε T S d N t x v).exists
    exact hJ.symm.trans_le ((h J).pointwise t ht x v)
  · intro t ht
    exact phase_limit (F := fun J => gradient (cut ε T S d N J) t)
      (fun J => (h J).moment t ht) (gradient_continuous (hN.pulse_smooth hε T d t))
      (eventually_cut_gradient hε T S d N t)

/-- Gradient smallness holds for the pulse and all of its truncations
for every sufficiently late starting index. -/
theorem eventually_gradient (S : Packets) (hε : 0 < ε) (hT : 0 ≤ T)
    (hl : -(1:ℝ)/256 ≤ d) (hd : d ≤ 1/128) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, GradientBounds ε T δ (pulse ε T S d N) ∧
      ∀ J, GradientBounds ε T δ (cut ε T S d N J) := by
  obtain ⟨C,_,h⟩ := cut_gradient S hε hT hl hd
  filter_upwards [S.ready_from, tail_small C hδ] with N hN hC
  have hj (J : ℕ) : GradientBounds ε T δ (cut ε T S d N J) := by
    have hb := h N hN J
    exact ⟨fun t ht x v => (hb.pointwise t ht x v).trans
        (mul_le_mul_of_nonneg_right hC (narrow_pos _ _ _ _ _ _).le),
      fun t ht => ⟨(hb.moment t ht).1, (hb.moment t ht).2.trans hC⟩⟩
  exact ⟨pulse_gradient hN hε hj, hj⟩

end BoltzmannBlowup.Fluid.PhasePulse
