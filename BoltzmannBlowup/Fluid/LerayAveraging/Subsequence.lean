module

public import BoltzmannBlowup.Fluid.LerayAveraging.Statistics

/-!
# Weak spatial limits of the time pairings

For Remark 4 of `sec:conclude`, the same time test is paired against
all three velocity components. Weak L² compactness in space then gives
a common subsequence of the three profiles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayAveraging

open Averaging Energy LerayEntropy LerayFlight

variable {U A C : ℝ} {u : ℕ → Field} {v : Field}
  {a : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {W : Probe}

/-- Spatial vector pairing in terms of its three real components. -/
def spatialPair (G W : Probe) := ∑ i, ∫ x, G i x * W i x

/-- The velocity integrated against one scalar time test. -/
def timeTest (U : ℝ) (a : ℝ → ℝ) (v : Field) : Probe :=
  fun i => profile U a (trim U v i)

/-- The time and space pairings agree, using the actual velocity on the time interval. -/
theorem timeTest_pairing (hv : ∀ i, SquareBound volume (trim U v i) C)
    (ha : MemLp a 2 (times U)) (hw : ∀ i, Good (W i)) :
    spatialPair (timeTest U a v) W = ∫ t, a t * evaluate v W t ∂times U := by
  have hp (i) := profile_pairing (reduce (hv i) (slab_le U)).memLp ha (hw i).sq.memLp
  have hi (i) (_ : i ∈ Finset.univ) :
      Integrable (fun t => a t * observation (W i) (trim U v i) t) (times U) := by
    have hb := (hw i).sq.widen (le_add_of_nonneg_right zero_le_one)
    exact ha.integrable_mul (observation_bound (hv i) U (add_pos_of_nonneg_of_pos
      (hw i).sq.nonneg zero_lt_one) hb).memLp
  unfold spatialPair timeTest
  simp_rw [hp]
  rw [← integral_finsetSum _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [evaluate, Finset.mul_sum, observation, trim_eq (z := (t,_)) _ _ ht]

private theorem extract_finite {f : ℕ → Probe}
    (hb : ∀ n i, SquareBound volume (f n i) C) (s : Finset (Fin 3)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ s, ∃ G,
      Weak volume (fun k => f (σ k) i) G := by
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨σ,hσ,hg⟩ := ih
    have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
    obtain ⟨τ,hτ,g,_,hw,_⟩ := weak_compact (μ := (volume : Measure Vel))
      (fun k => (hb (σ k) i).memLp) (fun k => (hb (σ k) i).le)
    refine ⟨σ ∘ τ,hσ.comp hτ,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact ⟨g,hw⟩
    obtain ⟨g',hw'⟩ := hg j hj'
    exact ⟨g',hw'.subseq hτ⟩

/-- Simultaneous weak extraction from any subsequence of the tested fields. -/
theorem VelocityData.extract (h : VelocityData U u v) (hg : WeakNull U g)
    (σ : ℕ → ℕ) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ G : Probe, ∀ i,
      Weak volume (fun k => timeTest U (g (σ (τ k))) (u (σ (τ k))) i) (G i) := by
  obtain ⟨A,hA,ha⟩ := hg.bounded
  obtain ⟨C,_,hb⟩ := h.bounded
  let f (n) := timeTest U (g (σ n)) (u (σ n))
  have hs (n i) : SquareBound volume (f n i) (A*C) :=
    profile_bound (hb (σ n) i) hA (ha (σ n))
  obtain ⟨τ,hτ,hw⟩ := extract_finite hs Finset.univ
  choose G hG using fun i => hw i (Finset.mem_univ i)
  exact ⟨τ,hτ,G,hG⟩

/-- Any common weak limit identifies the limits of the probe pairings. -/
theorem tested_limit (h : VelocityData U u v) (hg : WeakNull U g)
    {σ : ℕ → ℕ} {G : Probe}
    (hl : ∀ i, Weak volume (fun k => timeTest U (g (σ k)) (u (σ k)) i) (G i))
    (hw : ∀ i, Good (W i)) :
    Tendsto (fun k => ∫ t, g (σ k) t * evaluate (u (σ k)) W t ∂times U)
      atTop (𝓝 (spatialPair G W)) := by
  obtain ⟨_,_,ha⟩ := hg.bounded
  obtain ⟨_,_,hb⟩ := h.bounded
  simp_rw [← timeTest_pairing (hb _) (ha _).memLp hw]
  exact tendsto_finsetSum _ fun i _ => (hl i).test _ (hw i).sq.memLp

end BoltzmannBlowup.Fluid.LerayAveraging
