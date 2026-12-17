module

public import Landau.Approximation.Columns
public import Landau.Diffusion.Slab
public import Landau.Linear.Slab

/-!
# A single delayed step

On a slab of length at most 1/n the past density is already known.
We keep the prescribed input h separate from the unknown g when
solving (3.3) (`eq:delay`) of §3.1. Positivity of h is used both in
factoring the diffusion and in showing positivity of g.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
open Landau.Linear (SpatiallySmooth)

namespace Landau.Approximation

/-- Equation (3.3) with prescribed input h in the diffusion matrix and
in the source, but with the spatial Hessian evaluated on g. -/
def frozenRhs (ε : ℝ) (n : ℕ) (h g : ℝ → Phase → ℝ) (t : ℝ) (q : Phase) : ℝ :=
  ε * (diffuse (1 - t) (cutMatrix (cutoff n) (1 - t) (h t) q) (g t) q +
    8 * Real.pi * cutoff n q ^ 2 * h t q ^ 2)

/-- The output of the linear problem on a closed slab. -/
structure Step (ε : ℝ) (n : ℕ) (a b : ℝ) (h : ℝ → Phase → ℝ)
    (g₀ : Phase → ℝ) (g : ℝ → Phase → ℝ) : Prop where
  /-- Smooth spatial slices with jointly continuous derivatives. -/
  smooth : SpatiallySmooth a b g
  /-- The time derivative has the same spatial regularity. -/
  rhs_smooth : SpatiallySmooth a b (frozenRhs ε n h g)
  /-- Agreement with the preceding solution at the join. -/
  initial_eq : g a = g₀
  /-- Agreement with the preceding solution where the cut-off vanishes. -/
  stationary : ∀ t ∈ Icc a b, ∀ q : Phase, cutoff n q = 0 → g t q = g₀ q
  /-- The density remains strictly positive. -/
  positive : ∀ t ∈ Icc a b, ∀ q, 0 < g t q
  /-- The linear equation, including one-sided derivatives at the endpoints. -/
  equation : ∀ t ∈ Icc a b, ∀ q,
    HasDerivWithinAt (fun r => g r q) (frozenRhs ε n h g t q) (Icc a b) t

/-- Solving one step of (3.3) with h prescribed. Knowing that h equals
P outside a fixed ball allows the use of the slab estimates on the
uncut Coulomb integral. -/
theorem exists_step {a b ε : ℝ} {n : ℕ} {h : ℝ → Phase → ℝ} {g₀ : Phase → ℝ}
    (hε : 0 < ε) (hn : 0 < n) (ha : 0 ≤ a) (hb : b < 1)
    (hs : SpatiallySmooth a b h) (hp : ∀ t ∈ Icc a b, ∀ q, 0 < h t q)
    (ho : ∀ t ∈ Icc a b, ∀ q : Phase, 2 * n ≤ ‖q‖ → h t q = initial q)
    (h₀ : ContDiff ℝ ∞ g₀) (h₀p : ∀ q, 0 < g₀ q) :
    ∃ g, Step ε n a b h g₀ g := by
  let A := fun t => diffusion (1 - t) (h t)
  let V := columns ε n A
  let F := reaction ε n h
  obtain ⟨hA, hint⟩ := slab_diffusion ha hb hs ho
  have hAp (t : ℝ) (ht : t ∈ Icc a b) (q : Phase) : (A t q).PosDef :=
    diffusion_posDef (hint t ht q) (hs.smooth t ht).continuous.measurable (hp t ht)
  have hV : ∀ l, SpatiallySmooth a b (V l) := columns_smooth ε n hA hAp
  have hF : SpatiallySmooth a b F := reaction_smooth ε n hs
  let K := Metric.closedBall (0 : Phase) (2 * n)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hS (t : ℝ) (_ : t ∈ Icc a b) (q : Phase) (hq : q ∉ K) :
      F t q = 0 ∧ ∀ l, V l t q = 0 := by
    rw [show K = _ from rfl, Metric.mem_closedBall, dist_zero_right, not_le] at hq
    exact coefficients_zero ε A h t (cutoff_eq_zero hn hq.le)
  obtain ⟨g, hg, hi, hout, he⟩ := Linear.exists_forced hV hF K hK hS h₀
  have hst (t : ℝ) (ht : t ∈ Icc a b) (q : Phase) (hq : cutoff n q = 0) : g t q = g₀ q := by
    rw [Linear.stationary hg he q (fun r _ => coefficients_zero ε A h r hq) t ht, hi]
  have hr (t : ℝ) (ht : t ∈ Icc a b) (q : Phase) :
      frozenRhs ε n h g t q = Linear.diffusion (fun i => V i t q) (g t) q + F t q := by
    dsimp [V, F, frozenRhs, cutMatrix, reaction]
    rw [diffusion_columns hε.le n _ _ _ (hAp t ht q), mul_add]
  refine ⟨g, hg, ((hg.diffusion hV).add hF).congr (fun t ht => funext (hr t ht)), hi, hst,
    Linear.positive hK hg (by rw [hi]; exact h₀p)
      (fun t ht q hq => by rw [hout t ht q hq]; exact h₀p q) he ?_,
    fun t ht q => (he t ht q).congr_deriv (hr t ht q).symm⟩
  intro t ht q heq
  have hχ : cutoff n q ≠ 0 := fun hz => (h₀p q).ne ((heq.symm).trans (hst t ht q hz))
  have hh := hp t ht q
  dsimp [F, reaction]
  positivity

end Landau.Approximation
