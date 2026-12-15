module

public import BoltzmannBlowup.Fluid.TruncatedJets.Convergence

/-!
# Differentiation and convergence for the exact truncated solutions

§5.2, `eq:control`. The estimates are for the nonlinear solutions with their exact
finite initial superpositions. Each fixed cut satisfies arbitrary phase
weights for derivatives of the perturbation of equilibrium. On shorter
intervals the estimates and convergence hold uniformly in the upper
cutoff, in the indicated weighted norm at each derivative order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Fluid.Regular (parameters)
namespace BoltzmannBlowup.Fluid.TruncatedJets


/-- A sequence of finite upper truncations with the hypotheses of §3. -/
structure Cuts (ε T δ : ℝ) (b : Bool) (H : Gas) (J : ℕ → Gas) : Prop where
  /-- Uniform free estimates. -/
  pulse : ∀ j, Pulse.Bounds ε T δ b (J j)
  /-- Each truncated initial perturbation is compactly supported. -/
  compact : ∀ j, HasCompactSupport (Function.uncurry (J j 0))
  /-- Truncating less of the free series increases it. -/
  mono : ∀ j t x v, J j t x v ≤ J (j+1) t x v ∧ J j t x v ≤ H t x v
  /-- Uniform convergence in the narrow weight. -/
  limit : ∀ η > (0:ℝ), ∀ᶠ j in atTop, ∀ t x v, H t x v - J j t x v ≤ η * narrow ε T decayP t x v
  /-- The uniform derivative estimates on the truncated data. -/
  derivatives : Pulse.DerivativeBounds ε T J

/-- Conclusions of §5.2 for the nonlinear solutions with the finite upper cuts.
The all-power bounds on the closed slab are individual, whereas the pre-focus
bounds are common to the entire sequence. -/
structure Result (ε T U : ℝ) (F : Gas) (P : ℕ → Gas) : Prop where
  /-- Arbitrary powers and derivatives for each exact truncated solution. -/
  finite : ∀ j, Bounds U (P j)
  /-- The classical regularity of the full solution. -/
  regularity : Classical.Regularity ε T F
  /-- The original transported norm convergence on the whole interval. -/
  converges : Mild.Converges atTop U (envelope ε T) P F
  /-- Common pre-focus bounds, including the improved estimate on the exterior cone. -/
  uniform : ∀ S ∈ Ico 0 T, Uniform ε T S P
  /-- Strong convergence of all phase derivatives before the focus, with weights. -/
  jets : ∀ S ∈ Ico 0 T, JetLimit ε T S P F

variable {ε T U B c δ d a : ℝ} {F H : Gas} {J P : ℕ → Gas} {G : ℝ → Gas}
  {u w : Field} {b : Bool}

/-- Existence of cuts carrying all the required estimates. -/
theorem cuts (hh : Pulse.Output ε T w b δ H) : ∃ J, Cuts ε T δ b H J := by
  obtain ⟨J,h₁,h₂,h₃,h₄,h₅⟩ := hh.truncations
  exact ⟨J,h₁,h₂,h₃,h₄,h₅⟩

/-- The finite-solution data constitute admissible approximants for the full solution. -/
theorem Cuts.data (h : Cuts ε T δ b H J) (hu : 0 ≤ U)
    (hg : Regular.Background ε T U d u G) (ha : a ∈ parameters ε)
    (hf : Mild.Perturbation ε T U B c δ b (G a) H F)
    (hp : ∀ j, Mild.Perturbation ε T U B c δ b (G a) (J j) (P j)) :
    Classical.Data ε T F P := by
  obtain ⟨R,hR,hr⟩ := hg.support
  have hd := Classical.data_of_truncations
    ((regular_slab hg.toRegularFamily ha).rapid (show (0:ℝ) ∈ Icc 0 U from ⟨le_rfl,hu⟩))
    ⟨R,hR,hr a ha⟩ (Real.exp_pos _) hf.initial
    (fun j => (h.pulse j).smooth 0) h.compact (fun j x v => (h.mono j 0 x v).2)
    (fun η hη => (h.limit η hη).mono fun _ hn => hn 0) h.derivatives
  refine replace_data hd fun j => ?_
  funext x v
  exact (hp j).initial x v

/-- The compensated initial error tends to zero in the stronger envelope. -/
theorem Cuts.initial (h : Cuts ε T δ b H J) {A : Gas}
    (hf : Mild.Perturbation ε T U B c δ b A H F)
    (hp : ∀ j, Mild.Perturbation ε T U B c δ b A (J j) (P j)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ x v, |P j 0 x v - F 0 x v| ≤
      η * Classical.weight ε T 0 x v := by
  intro η hη
  have he := Real.exp_pos (T / ε ^ 2)
  filter_upwards [h.limit _ (div_pos hη he)] with j hj
  intro x v
  rw [abs_sub_comm,hf.initial,(hp j).initial,add_sub_add_left_eq_sub,← mul_sub,abs_mul,
    abs_of_pos he,abs_of_nonneg (sub_nonneg.mpr (h.mono j 0 x v).2)]
  refine (mul_le_mul_of_nonneg_left (hj 0 x v) he.le).trans ?_
  rw [← mul_assoc,mul_div_cancel₀ _ he.ne']
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.rpow_nonneg (bracket_pos _).le _)) hη.le

/-- Stability and weighted convergence for any approximating family of
solutions with common data estimates, individual full-slab bounds and
initial errors tending to zero in the stronger weight. -/
theorem result_of_data (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hB : 0 < B) (hf : Mild.Solution ε T U B F)
    (hp : ∀ j, Mild.Solution ε T U B (P j)) (hd : Classical.Data ε T F P)
    (hb : ∀ j, Bounds U (P j)) (hi : ∀ η > (0:ℝ), ∀ᶠ j in atTop, ∀ x v,
      |P j 0 x v - F 0 x v| ≤ η * Classical.weight ε T 0 x v) :
    Result ε T U F P := by
  have hr := Classical.propagation hε hT hTU hB.le hf hd
  have hlim := Mild.converges_of_initial hε hT hU hB (Eventually.of_forall hp) hf hd.approx
  have hs (S : ℝ) (hS : S ∈ Ico 0 T) (j : ℕ) :=
    (hp j).restrict (hS.2.le.trans hTU)
  have hu (S : ℝ) (hS : S ∈ Ico 0 T) := uniform hε hS.1 hS.2 hB (hs S hS) hd
  refine ⟨hb,hr,hlim,hu,fun S hS => ?_⟩
  have hv := (hu S hS).converges hε hS hr (hf.restrict (hS.2.le.trans hTU))
    (hs S hS) hi
  exact (hu S hS).jet_limit hε hS hr
    (fun j t ht => (hb j).phase t ⟨ht.1,ht.2.trans (hS.2.le.trans hTU)⟩) hv

/-- Weighted passage to the limit for any given solutions with the prescribed
cutoffs and a common perturbation constant. -/
theorem Cuts.result (h : Cuts ε T δ b H J) (hε : 0 < ε) (hT : 0 < T)
    (hTU : T ≤ U) (hU : U ≤ T + 1) (hg : Regular.Background ε T U d u G)
    (ha : a ∈ parameters ε) (hB : 0 < B)
    (hf : Mild.Perturbation ε T U B c δ b (G a) H F)
    (hp : ∀ j, Mild.Perturbation ε T U B c δ b (G a) (J j) (P j)) :
    Result ε T U F P :=
  result_of_data hε hT hTU hU hB hf.toSolution (fun j => (hp j).toSolution)
    (h.data (hT.le.trans hTU) hg ha hf hp)
    (fun j => finite hε hT hTU hU hg ha hB (h.pulse j) (h.compact j) (hp j))
    (h.initial hf hp)

/-- Existence, all-order propagation and weighted convergence for the actual
nonlinear solutions driven by any sufficiently small output of §3. -/
theorem truncations (hε : 0 < ε) (hT : 0 < T) (hTU : T ≤ U) (hU : U ≤ T + 1)
    (hg : Regular.Background ε T U d u G) :
    ∃ B c δ₀ : ℝ, 0 < B ∧ 0 < c ∧ 0 < δ₀ ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ δ₀ →
      ∀ {w : Field} {b : Bool} {H : Gas}, Pulse.Output ε T w b δ H →
      ∀ a ∈ parameters ε, ∃ (F : Gas) (J P : ℕ → Gas),
        Mild.Perturbation ε T U B c δ b (G a) H F ∧ Cuts ε T δ b H J ∧
        (∀ j, Mild.Perturbation ε T U B c δ b (G a) (J j) (P j)) ∧ Result ε T U F P := by
  obtain ⟨B,c,δ₀,hB,hc,hδ₀,hp⟩ := Mild.perturb hε hT hTU hU hg.toRegularFamily
  refine ⟨B,c,δ₀,hB,hc,hδ₀,?_⟩
  intro δ hδ hs w b H hh a ha
  obtain ⟨F,hf⟩ := hp hδ hs hh.toBounds a ha
  obtain ⟨J,h⟩ := cuts hh
  choose P hP using (fun j => hp hδ hs (h.pulse j) a ha)
  exact ⟨F,J,P,hf,h,hP,h.result hε hT hTU hU hg ha hB hf hP⟩

end BoltzmannBlowup.Fluid.TruncatedJets
