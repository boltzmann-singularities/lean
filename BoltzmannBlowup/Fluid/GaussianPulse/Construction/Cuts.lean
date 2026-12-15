module

public import BoltzmannBlowup.Fluid.GaussianPulse.Truncations.Transfer
public import BoltzmannBlowup.Fluid.GaussianPulse.Uniform.Main

/-!
# Upper truncations for the chosen temperature and background

In §5.2, the approximation in (5.1) (`eq:datum`) is by nonlinear
solutions from the finite partial sums. Choose the lower cutoff so that
whichever temperature gives the bounded density condition, the full
solution is itself the limit of these upper cuts.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Pulse Lift

open BoltzmannBlowup.Fluid.Regular

/-- Every term of a selected tail satisfies the pointwise requirements
of (3.1) and (3.4). -/
structure Active (T : ℝ) (P : Packets) (b : Bool) (N : ℕ) : Prop where
  /-- All velocity scales exceed the corresponding support thresholds. -/
  valid : Data.Valid P N
  /-- The full time window is in the range of the given profile. -/
  scales : ∀ k : ℕ, radius (N+k) ∈ scaleRange T
  /-- Pointwise domination with the factor one half. -/
  domination : ∀ k : ℕ, ∀ y z : Vel,
    |(P.P (N+k)).A (speed (N+k)) (y,z)| ≤ correction (exponent b) (N+k) (y,z) / 2

/-- The entire tail is admissible once its first index is sufficiently large. -/
theorem eventually_active {T : ℝ} {P : Packets} (hT : 0 < T) (hP : Slow P) (b : Bool) :
    ∀ᶠ N in atTop, Active T P b N := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp
    ((eventually_scale hT).and (dominates hP (exponent_upper b)))
  filter_upwards [Data.eventually_valid P, eventually_ge_atTop j] with N hv hn
  have hk (k : ℕ) := hj (N+k) (hn.trans (Nat.le_add_right N k))
  exact ⟨hv,fun k => (hk k).1,fun k => (hk k).2⟩

/-- Nonlinear approximants with the same background and thermal shift,
retaining the full list of phase derivative norms of §5.2 and the
uniform constants of (5.3), (5.5), (6.1) and (6.2). The representative
on the mild slab is retained when the gas is extended globally. -/
def UpperCuts (ε T U : ℝ) (P : Packets) (b : Bool) (N : ℕ) (A F : Gas) : Prop :=
  Active T P b N ∧ ∃ (B c δ K L C : ℝ) (X : Gas) (Y : ℕ → Gas),
    0 < B ∧ 0 < c ∧ 0 < δ ∧ 0 < K ∧ 0 < L ∧ 0 < C ∧ (∀ t ≤ U, F t = X t) ∧
    Uniform.Result ε T U B c K L C δ b A P N X Y ∧ TruncatedJets.Result ε T U F Y

/-- The cutoff can be chosen independently of the regular background and
of the later choice of density parameter. -/
def CompatibleCuts (ε T δ : ℝ) (P : Packets) (b : Bool) (N : ℕ) : Prop :=
  ∀ {U B c a d : ℝ} {G : ℝ → Gas} {u : Field} {F : Gas},
    T ≤ U → U ≤ T + 1 → 0 < B → 0 < c → Background ε T U d u G → a ∈ parameters ε →
    (∀ {K : Gas}, Pulse.Bounds ε T δ b K → ∃ f, Mild.Perturbation ε T U B c δ b (G a) K f) →
    Mild.Perturbation ε T U B c δ b (G a) (series ε T P (exponent b) N) F →
    UpperCuts ε T U P b N (G a) F

/-- A single lower cutoff suffices for all the comparisons. -/
theorem compatible_cuts {ε T δ : ℝ} {P : Packets} {w : Field} (hε : 0 < ε) (hT : 0 < T)
    (hw : Profile T w) (hP : Slow P) (hp : Tracks T w P) (b : Bool) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, CompatibleCuts ε T δ P b N := by
  have hd : exponent b ∈ Icc (-(1:ℝ)/256) (1/128) := ⟨exponent_lower b,exponent_upper b⟩
  filter_upwards [Truncations.result P hε hT hd, eventually_bounds hP hε hT b hδ,
    eventually_active hT hP b, Uniform.free hε hT hw hP hp b]
    with N hr hn hab hh U B c a d G u F hU hU' hB hc hG ha hall hF
  choose Y hY using (fun j => hall (hn.2 j))
  have hj := hr hU hU' hB hG ha hF.initial hF.toSolution
    (fun j => (hY j).initial) (fun j => (hY j).toSolution)
  obtain ⟨K,L,C,hK,hL,hC,hu⟩ := Current.uniform
    ⟨hε,hT,hU,hU',hB,hδ.le,hG.toRegularFamily⟩
  refine ⟨hab,B,c,δ,K,L,C,F,Y,hB,hc,hδ,hK,hL,hC,fun _ _ => rfl,
    ⟨hj,hF,hu ha hc hδ.le le_rfl hn.1 hh.1 hF hj.regularity,hY,fun j => ?_⟩,hj⟩
  have hi := Truncations.segment_data hε hT hd.2 hab.valid (hT.le.trans hU) hG ha j (hY j).initial T
  have hs := Classical.propagation hε hT hU hB.le (hY j).toSolution hi
  exact hu ha hc hδ.le le_rfl (hn.2 j) (hh.2 j) (hY j) hs

/-- The nonlinear upper cuts witness the same limit after continuation. -/
theorem UpperCuts.transfer {ε T U : ℝ} {P : Packets} {b : Bool} {N : ℕ} {A F G : Gas}
    (h : UpperCuts ε T U P b N A F) (hT : 0 < T) (hU : T ≤ U) (he : ∀ t ≤ U, G t = F t) :
    UpperCuts ε T U P b N A G := by
  obtain ⟨hab,B,c,δ,K,L,C,X,Y,hB,hc,hδ,hK,hL,hC,hx,hY,hr⟩ := h
  exact ⟨hab,B,c,δ,K,L,C,X,Y,hB,hc,hδ,hK,hL,hC,fun t ht => (he t ht).trans (hx t ht),
    hY,transfer_truncations hr hT hU he⟩

end BoltzmannBlowup.Fluid.GaussianPulse
