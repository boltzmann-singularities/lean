module

public import BoltzmannBlowup.Fluid.Averaging.Main

/-!
# Simultaneous compactness for finitely many velocity tests

For the gain comparison in Remark 4 (`sec:conclude`), the same
subsequence must work for a finite collection of tests. This includes
averages over a bounded velocity range with a sharp cutoff.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace BoltzmannBlowup.Fluid.Averaging

variable {ε U R : ℝ} {F : ℕ → Gas}

private theorem finite_extraction {X : Type*} (S : Finset X) (d : X → ℕ → ℕ → ℝ)
    (hd : ∀ x ∈ S, ∀ σ : ℕ → ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, d x (σ (τ i)) (σ (τ j)) ≤ δ)
    (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∑ x ∈ S, d x (σ (τ i)) (σ (τ j))) ≤ δ := by
  classical
  induction S using Finset.induction_on generalizing σ with
  | empty =>
    exact ⟨id, strictMono_id, fun _ hδ => ⟨0, fun _ _ _ _ => by simpa using hδ.le⟩⟩
  | @insert x S hx ih =>
    obtain ⟨τ, hτ, ht⟩ := hd x (Finset.mem_insert_self _ _) σ
    obtain ⟨ρ, hρ, hr⟩ := ih (fun y hy => hd y (Finset.mem_insert_of_mem hy)) (σ ∘ τ)
    refine ⟨τ ∘ ρ, hτ.comp hρ, fun δ hδ => ?_⟩
    obtain ⟨N, hN⟩ := ht _ (half_pos hδ)
    obtain ⟨M, hM⟩ := hr _ (half_pos hδ)
    refine ⟨max N M, fun i hi j hj => ?_⟩
    rw [Finset.sum_insert hx]
    obtain ⟨hi, hi'⟩ := max_le_iff.mp hi
    obtain ⟨hj, hj'⟩ := max_le_iff.mp hj
    exact (add_le_add (hN _ (hi.trans (hρ.id_le i)) _ (hj.trans (hρ.id_le j)))
      (hM i hi' j hj')).trans (add_halves δ).le

/-- A single further subsequence makes the sum of the integral test errors small. -/
theorem FlightFamily.finite (h : FlightFamily (fun _ => ε) F) (hε : 0 < ε)
    (hU : 0 < U) (hR : 0 < R) (S : Finset (Vel → ℝ))
    (hS : ∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∑ ψ ∈ S, ∫ z, |average ψ (F (σ (τ i))) z - average ψ (F (σ (τ j))) z| ∂box U R) ≤ δ :=
  finite_extraction S (fun ψ i j => ∫ z, |average ψ (F i) z - average ψ (F j) z| ∂box U R)
    (fun ψ hψ => h.compact hε hU hR (hS ψ hψ).1 (hS ψ hψ).2) σ

private def testBall (V : ℝ) (ψ : Vel → ℝ) := (closedBall (0 : Vel) V).indicator ψ

private theorem testBall_window {ψ : Vel → ℝ} (hψ : Continuous ψ) (hk : HasCompactSupport ψ)
    (V R : ℝ) : ∃ C, Window (testBall V ψ) (max V (R + 1)) C := by
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuous hψ
  refine ⟨max 1 B, ⟨hψ.measurable.indicator measurableSet_closedBall,
    lt_max_of_lt_left zero_lt_one, fun v => ?_, fun v hv => ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self ψ v).trans (le_max_of_le_right (hB _))
  exact indicator_of_notMem (by
    rw [mem_closedBall, dist_zero_right]
    exact not_le_of_gt ((le_max_left _ _).trans_lt hv)) _

private theorem average_testBall (V : ℝ) (ψ : Vel → ℝ) (G : Gas) (z : ST) :
    average (testBall V ψ) G z = ∫ v, G z.1 z.2 v * ψ v ∂BV V := by
  rw [average, BV, ← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun v => ?_)
  by_cases hv : v ∈ closedBall (0 : Vel) V <;> simp [testBall, hv, mul_comm]

/-- The simultaneous test estimate also holds when the velocity integral is cut off sharply. -/
theorem FlightFamily.finite_ball (h : FlightFamily (fun _ => ε) F) (hε : 0 < ε)
    (hU : 0 < U) (hR : 0 < R) (V : ℝ) (S : Finset (Vel → ℝ))
    (hS : ∀ ψ ∈ S, Continuous ψ ∧ HasCompactSupport ψ) (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      (∑ ψ ∈ S, ∫ z, |(∫ v, F (σ (τ i)) z.1 z.2 v * ψ v ∂BV V) -
                        ∫ v, F (σ (τ j)) z.1 z.2 v * ψ v ∂BV V| ∂box U R) ≤ δ := by
  simp_rw [← average_testBall]
  refine finite_extraction S
    (fun ψ i j => ∫ z, |average (testBall V ψ) (F i) z - average (testBall V ψ) (F j) z|
      ∂box U R) (fun ψ hψ => ?_) σ
  obtain ⟨_, hw⟩ := testBall_window (hS ψ hψ).1 (hS ψ hψ).2 V R
  exact h.compact_window hε hU hR (le_max_right _ _) hw

end BoltzmannBlowup.Fluid.Averaging
