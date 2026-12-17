module

public import Boltzmann.Data.SchwartzAlgebra
public import Boltzmann.Fast.Smooth
public import Boltzmann.Fast.JointOn

/-!
# All time derivatives of a Schwartz solution

The rapid decay assertion of the corollary of §6 extends to all mixed derivatives,
including one-sided derivatives at the outer endpoints. In `SchwartzJets.pair` the
first input carries an arbitrary spatial weight through the velocity estimate.
`SchwartzJets.time` then applies the recurrence of §5 for `eq:boltz` (1.1).
The theorem `Solves.rapid_time` gives the uniform estimates and bundles the time
derivatives as Schwartz maps on every phase slice.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Fast
open scoped ContDiff

variable {p γ s : ℝ} {N : Bool} {f g : Gas} {g₀ : Vel → Vel → ℝ}

namespace SchwartzJets

/-- Velocity bounds at fixed x retaining arbitrary decay in x. -/
theorem velocity (hf : SchwartzJets f) (m : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x,
      VelocityJet q (C / (1 + ‖x‖) ^ m) (f t x) := by
  obtain ⟨A, hA, ha⟩ := hf.decay [] m q hq
  obtain ⟨B, hB, hb⟩ := hf.tensor 2 m q hq
  refine ⟨A + B, add_nonneg hA hB, fun t ht x => ?_⟩
  refine velocityJet_of_phase (by positivity) (hf.smooth t ht) (fun v => ?_) (fun v => ?_)
  · exact (ha t ht x v).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) (by positivity))
      (Real.rpow_nonneg (bracket_pos v).le _))
  · exact (hb t ht x v).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA) (by positivity))
      (Real.rpow_nonneg (bracket_pos v).le _))

variable (hp : Parameters p γ s N) (L : AngularLaw s N)
include hp

/-- Uniform phase decay of the collision term itself. The arbitrary
spatial power is placed on the first input only. -/
theorem decay_pair (hf : SchwartzJets f) (hg : SchwartzJets g) :
    PhaseDecay (Fast.pair γ L.μ f g) := by
  intro m q hq
  obtain ⟨C, _, hc⟩ := hf.velocity m (q + 3 + 8) (by linarith)
  obtain ⟨D, _, hd⟩ := hg.velocity 0 (q + 3) (by linarith)
  simp only [pow_zero, div_one] at hd
  let B := rapidFactor q C D L.μ * (∫ z, rapidKernel γ 0 z)
  refine ⟨|B|, abs_nonneg _, fun t ht x v => ?_⟩
  apply (collision_decay L hp (hc t ht x) (hd t ht x) hq v).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (bracket_pos v).le _)
  refine le_trans ?_ (div_le_div_of_nonneg_right (le_abs_self B) (by positivity))
  apply le_of_eq
  unfold B rapidFactor
  ring

/-- Every phase derivative of the collision term decays in all six variables. -/
theorem pair (hf : SchwartzJets f) (hg : SchwartzJets g) :
    SchwartzJets (Fast.pair γ L.μ f g) := by
  obtain ⟨hj, hi⟩ := Pairs.jets L hp (A := SchwartzJets)
    (fun h => h.localRapid _ (residue_pos hp).le) (fun h => h.axis) (.one hf hg)
  refine ⟨hj, fun I => ?_⟩
  have hd {u} (hu : Pairs γ L.μ (Icc 0 2) SchwartzJets u) : PhaseDecay u := by
    induction hu with
    | one h k => exact decay_pair hp L h k
    | add _ _ ih ik => exact ih.add ik
    | congr _ he ih => exact ih.congr he
  exact hd (hi I)

/-- Rapid phase decay passes to the binomial sum at each time order. -/
theorem nonlinear {n : ℕ} (h : ∀ i ≤ n, SchwartzJets (slabD i f)) :
    SchwartzJets (Fast.nonlinear (Icc 0 2) γ L.μ f n) := by
  refine sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact (pair hp L (h _ (Nat.sub_le n i)) (h i (by omega))).smul _

/-- Every one-sided time derivative is a rapidly decreasing profile. -/
theorem time (hf : SchwartzJets f) (hs : Solves γ L.μ g₀ f) (i : ℕ) :
    SchwartzJets (slabD i f) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rwa [slabD_zero]
    | succ n =>
      have he := (rapid_evolution hp L (a := 0) (b := 2) (by norm_num)
        (along_solves hs le_rfl le_rfl) hf.localRapid (n + 1)).1
      have hn : ∀ i ≤ n, SchwartzJets (slabD i f) := fun i hi => ih i (by omega)
      exact ((nonlinear hp L hn).sub (hn n le_rfl).drift).congr
        fun t ht => (he.equation n (by omega) t ht).symm

end SchwartzJets

/-- Uniform joint phase bounds at every time order on [0,2], including
the focusing time and the one-sided derivatives at the endpoints. -/
theorem Solves.rapid_time {L : AngularLaw s N} (hs : Solves γ L.μ g₀ f)
    (hp : Parameters p γ s N) (hf : PhaseRegular 0 f)
    (h : Rapid f (fun _ x v => phaseRadius (x, v))) (i : ℕ) :
    Rapid (slabD i f) (fun _ x v => phaseRadius (x, v)) ∧
      ∀ t ∈ Icc (0 : ℝ) 2, ∃ g : SchwartzMap (Vel × Vel) ℝ, ∀ x v, g (x, v) = slabD i f t x v := by
  have hj := SchwartzJets.of_rapid (jets_restrict hf (Subset.refl _)) h
  have hd := hj.time hp L hs i
  exact ⟨hd.rapid, fun t ht => ⟨hd.rapid.schwartz ht (hd.smooth t ht),
    hd.rapid.schwartz_apply ht (hd.smooth t ht)⟩⟩

/-- Smoothness on the closed slab gives the phase hypotheses needed in
the time induction, including at the two endpoints. -/
theorem phaseRegular_of_smooth {f : Gas}
    (hf : ContDiffOn ℝ ∞ (jointGas f) (Icc 0 2 ×ˢ univ)) : PhaseRegular 0 f :=
  Fast.phaseRegular_of_smoothOn hf 0

end Boltzmann
