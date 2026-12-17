module

public import Landau.Data.Statements
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Bounded continuous derivatives in Theorem 1

The Cᵦⁿ norm on a smooth phase function is the maximum of the uniform
norms of its Fréchet derivatives of orders zero through n. We package
these derivatives into a finite product of Mathlib bounded continuous
function spaces. The condition `RealisesJet` identifies the derivative
fields with the derivatives of the zeroth order function. The product
norm and topology then give the Cᵦⁿ norm and topology on such jets.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped BoundedContinuousFunction

namespace Landau

/-- The ambient normed space of bounded continuous fields of derivatives
of orders zero to n, with its finite product norm. -/
abbrev CbJet (n : ℕ) :=
  ∀ j : Fin (n + 1), Phase →ᵇ (ContinuousMultilinearMap ℝ (fun _ : Fin (j : ℕ) => Phase) ℝ)

/-- The fields form the actual bounded n-jet of F. -/
def RealisesJet {n : ℕ} (F : Phase → ℝ) (u : CbJet n) : Prop :=
  ContDiff ℝ n F ∧ ∀ j q, u j q = iteratedFDeriv ℝ (j : ℕ) F q

variable {n : ℕ} {F : Phase → ℝ} {u v : CbJet n}

/-- A jet realising a given field is unique. -/
theorem RealisesJet.unique (hu : RealisesJet F u) (hv : RealisesJet F v) : u = v := by
  funext j
  exact BoundedContinuousFunction.ext fun q => (hu.2 j q).trans (hv.2 j q).symm

/-- A common derivative estimate is equivalent to a bound in the finite
product of spaces with the uniform norm. -/
theorem RealisesJet.norm_le_iff (hu : RealisesJet F u) {M : ℝ} :
    ‖u‖ ≤ M ↔ ∀ j : ℕ, j ≤ n → ∀ q : Phase, ‖iteratedFDeriv ℝ j F q‖ ≤ M := by
  rw [pi_norm_le_iff_of_nonempty]
  constructor
  · intro h j hj q
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    exact (congrArg norm (hu.2 i q).symm).le.trans
      (BoundedContinuousFunction.norm_le_of_nonempty.mp (h i) q)
  · intro h j
    refine BoundedContinuousFunction.norm_le_of_nonempty.mpr fun q => ?_
    rw [hu.2]
    exact h j (Nat.le_of_lt_succ j.2) q

/-- Bundle all the bounded derivatives of a Cⁿ function. -/
theorem exists_realisesJet (hF : ContDiff ℝ n F)
    (hb : ∀ j : ℕ, j ≤ n → ∃ M : ℝ, ∀ q, ‖iteratedFDeriv ℝ j F q‖ ≤ M) :
    ∃ u : CbJet n, RealisesJet F u := by
  have hj (j : Fin (n + 1)) : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.2
  choose M hM using fun j : Fin (n + 1) => hb (j : ℕ) (hj j)
  refine ⟨fun j => BoundedContinuousFunction.ofNormedAddCommGroup
    (iteratedFDeriv ℝ (j : ℕ) F) ?_ (M j) (hM j), hF, fun _ _ => rfl⟩
  exact hF.continuous_iteratedFDeriv (by exact_mod_cast hj j)

/-- The datum (1.2) has a bounded 2-jet with norm linear in the amplitude. -/
theorem SmallDatum.bounded {ε C : ℝ} (h : SmallDatum ε C) :
    ∃ u : CbJet 2, RealisesJet (fun z : Phase => datum ε z.1 z.2) u ∧ ‖u‖ ≤ C * ε := by
  obtain ⟨u, hu⟩ := exists_realisesJet (n := 2) h.2.2.1
    (fun j hj => ⟨_, (h.2.2.2 j hj).1⟩)
  exact ⟨u, hu, hu.norm_le_iff.mpr (fun j hj => (h.2.2.2 j hj).1)⟩

/-- A pre-focusing slice in Theorem 1 determines a bounded jet up to order two. -/
theorem PhaseRegularity.bounded {f : Gas} (hf : PhaseRegularity f) (hn : n ≤ 2)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ u : CbJet n, RealisesJet (fun z : Phase => f t z.1 z.2) u :=
  exists_realisesJet ((hf t ht).1.of_le (by exact_mod_cast hn))
    (fun j hj => ((hf t ht).2 j (hj.trans hn)).1)

/-- The trace in Theorem 1 determines a bounded first jet. -/
theorem Trace.bounded {f : Gas} (hf : Trace f F) :
    ∃ u : CbJet 1, RealisesJet F u :=
  exists_realisesJet hf.1 (fun j hj => (hf.2.1 j hj).1)

/-- Norm convergence of bounded jets is exactly uniform convergence
of each corresponding derivative, including the values. -/
theorem RealisesJet.tendsto_iff {ι : Type*} {l : Filter ι} {U : ι → CbJet n}
    {G : ι → Phase → ℝ} (hu : RealisesJet F u) (hU : ∀ᶠ i in l, RealisesJet (G i) (U i)) :
    Tendsto U l (𝓝 u) ↔ ∀ j : ℕ, j ≤ n →
      TendstoUniformly (fun i => iteratedFDeriv ℝ j (G i)) (iteratedFDeriv ℝ j F) l := by
  rw [tendsto_pi_nhds]
  constructor
  · intro h j hj
    let k : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (h k)
    refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp hh δ hδ, hU] with i hi hi'
    intro q
    simpa only [hu.2, hi'.2] using hi q
  · intro h k
    refine BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr
      (Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_)
    have hh := h k (Nat.le_of_lt_succ k.2)
    filter_upwards [Metric.tendstoUniformly_iff.mp hh δ hδ, hU] with i hi hi'
    intro q
    simpa only [hu.2, hi'.2] using hi q

end Landau
