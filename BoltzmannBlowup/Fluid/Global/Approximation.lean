module

public import BoltzmannBlowup.Fluid.Global.Data
public import BoltzmannBlowup.Fluid.Capped.Main
public import BoltzmannBlowup.Fluid.CappedEntropy.Entropy
public import BoltzmannBlowup.Fluid.Renormalized.Finite

/-!
# Global approximate evolutions

Remark 4 (`sec:conclude`). The density cap may depend on the index, but
the initial entropy is controlled by the restart datum alone. The
same uniform estimates will be used after extracting subsequences.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

namespace Global

variable {ε t U : ℝ} {f : Vel → Vel → ℝ} {a : ℕ → ℝ} {F : ℕ → Gas}

/-- Existence of a sequence of global capped evolutions starting from
the truncated data and respecting the original entropy budget. -/
theorem Restart.approximation (h : Restart f) (hε : 0 < ε) :
    ∃ a F, Approximation ε f a F := by
  let b (n : ℕ) : ℝ := (n:ℝ)+1
  have hp (n) : 0 < b n := by unfold b; positivity
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  choose G hg using fun n => Capped.existence hε (hp n) (h.trimmed_data (b n)).1
  refine ⟨b,G,hε,hb,h.integrable,?_,?_,?_,?_⟩
  · intro i
    rw [(hg i).initial]
    exact hg i
  · intro i
    rw [(hg i).initial]
    exact (h.trimmed_data (b i)).2
  · intro i
    rw [(hg i).initial]
    exact h.trimmed_entropy _
  · intro R
    filter_upwards [hb.eventually (eventually_ge_atTop R)] with n hn x v hx hv
    rw [(hg n).initial,trimmed_inside (hx.trans hn) (hv.trans hn)]

/-- Passing to a subsequence preserves the capped approximation properties. -/
theorem Approximation.subseq (h : Approximation ε f a F) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Approximation ε f (a ∘ σ) (F ∘ σ) :=
  ⟨h.knudsen,h.threshold.comp hσ.tendsto_atTop,h.entropy_integrable,
    fun n => h.solution (σ n),fun n => h.spatial (σ n),fun n => h.initial_entropy (σ n),
    fun R => hσ.tendsto_atTop.eventually (h.initial R)⟩

/-- The approximations satisfy a single entropy bound at all times. -/
theorem Approximation.slice (h : Approximation ε f a F) (i : ℕ) (ht : 0 ≤ t) :
    Renormalized.FiniteEntropy (F i t) (entropy f) := by
  have hs := h.solution i
  exact ⟨(hs.joint.phase ht).measurable,.of_forall fun _ => (hs.positive _ ht _ _).le,
    hs.entropy_integrable (h.spatial _) ht,
    (hs.entropy_mono (h.spatial _) le_rfl ht).trans (h.initial_entropy _)⟩

/-- Dissipation of the approximate solutions, integrated in time. -/
theorem Approximation.production_bound (h : Approximation ε f a F) (i : ℕ) (hU : 0 ≤ U) :
    (∫ t in Icc 0 U, Capped.dissipation (a i) (F i) t) ≤ ε^2 * entropy f := by
  have he := ((h.solution i).entropy_identity (h.spatial _) hU).trans_le (h.initial_entropy _)
  have h₀ : 0 ≤ entropy (F i U) := integral_nonneg
    fun z => Moments.entropyTerm_nonneg _ ((h.solution i).positive _ hU z.1 z.2)
  exact (inv_mul_le_iff₀ (pow_pos h.knudsen 2)).mp ((le_add_of_nonneg_left h₀).trans he)

end Global

end BoltzmannBlowup.Fluid
