module

public import Landau.MainTheorem
public import Landau.Exterior.Main
public import Landau.Sharp.Main
public import Landau.Data.EntropyIdentity

/-!
# Further conclusions of kinetic focusing

The paragraph after Theorem 1 and §§4.1–4.2. We exhibit the same f and
F in the entropy balance, local limits away from the focus, sharp
supremum growth and failure of differentiability. The last two results
record the existence of arbitrarily small data and of rational choices
of the constants in Theorem 1.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau

/-- The additional assertions following Theorem 1 and in its proof,
for a single solution and trace. -/
structure FurtherConclusions (ε A D₀ : ℝ) (f : Gas) (F : Phase → ℝ) : Prop where
  /-- Dissipation estimate and integrated entropy identity through time one. -/
  entropy : EntropyIdentity ε D₀ f F
  /-- Uniform slab estimates, convergence off the origin and divergence at the focus. -/
  fields : ExteriorFields f F
  /-- The sharp rates of both temporal supremum norms. -/
  sharp : SharpDerivativeBounds ε A f
  /-- The ordinary time derivative at the centre tends to negative infinity. -/
  blowup : Tendsto (deriv (fun r => f r 0 0)) (𝓝[<] 1) atBot
  /-- Even agreement only on the central line prevents a differentiable extension. -/
  no_extension : ∀ G : ℝ × Phase → ℝ, (∀ᶠ r in 𝓝[<] (1 : ℝ), G (r, 0) = f r 0 0) →
    ¬ DifferentiableAt ℝ G (1, 0)
  /-- The trace is not twice differentiable in space at the centre. -/
  cusp : ¬ DifferentiableAt ℝ (fderiv ℝ (fun x : Vel => F (x, 0))) 0

/-- All auxiliary conclusions for the witnesses used by Theorem 1. -/
theorem Controlled.further {ε B c : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ}
    (hg : Controlled ε C g)
    (h : FocusingSolution ε B (physical ε g) (focusTrace ε g) c) :
    FurtherConclusions ε (6 * mixedConst C 1) (dissipationConst C)
      (physical ε g) (focusTrace ε g) where
  entropy := hg.entropyIdentity
  fields := hg.exterior
  sharp := hg.sharp hg.physical_contDiffOn h.coefficient_pos h.singularity
  blowup := Singularity.time_tendsto_atBot hg.pos h.coefficient_pos h.singularity.time
  no_extension := fun _ he => h.singularity.no_extension hg.pos h.coefficient_pos he
  cusp := h.singularity.trace_not_twice_differentiable hg.pos h.coefficient_pos

/-- The original theorem together with the estimates following it. All
four constants are chosen before the amplitude and are strictly positive. -/
theorem kinetic_focusing_full :
    ∃ ε₀ C A D₀ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < A ∧ 0 < D₀ ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      SmallDatum ε C ∧ ∃ f F c, FocusingSolution ε C f F c ∧ FurtherConclusions ε A D₀ f F := by
  obtain ⟨ε₀, B, h₀, hB, C, _, h⟩ := kinetic_focusing
  obtain ⟨_, g₀, hg₀, _⟩ := h ε₀ ⟨h₀, le_rfl⟩
  refine ⟨ε₀, B, 6 * mixedConst C 1, dissipationConst C, h₀, hB,
    mul_pos (by norm_num) (mixedConst_pos hg₀ _), dissipationConst_pos hg₀, ?_⟩
  intro ε hε
  obtain ⟨hi, g, hg, hf⟩ := h ε hε
  exact ⟨hi, _, _, _, hf, hg.further hf⟩

/-- Arbitrarily small data in both initial norms with the same singular
behaviour, using a positive amplitude below any prescribed tolerance. -/
theorem arbitrarily_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε C A D₀ : ℝ, 0 < ε ∧ ε < δ ∧ C * ε < δ ∧ SmallDatum ε C ∧
      ∃ f F c, FocusingSolution ε C f F c ∧ FurtherConclusions ε A D₀ f F := by
  obtain ⟨ε₀, C, A, D₀, he, hc, _, _, h⟩ := kinetic_focusing_full
  obtain ⟨ε, hp, hs⟩ := exists_between (lt_min he (lt_min hδ (div_pos hδ hc)))
  obtain ⟨h₁, h₂, h₃⟩ := (and_congr_right' lt_min_iff).mp (lt_min_iff.mp hs)
  exact ⟨ε, C, A, D₀, hp, h₂, (lt_div_iff₀' hc).mp h₃, h ε ⟨hp, h₁.le⟩⟩

/-- Enlargement of the single numerical bound preserves all clauses. -/
theorem FocusingSolution.mono {ε A B c : ℝ} {f : Gas} {F : Phase → ℝ}
    (h : FocusingSolution ε A f F c) (hε : 0 ≤ ε) (hAB : A ≤ B) :
    FocusingSolution ε B f F c := by
  have he := mul_le_mul_of_nonneg_right hAB hε
  exact { h with
    bounded := fun t ht x v => (h.bounded t ht x v).trans he
    profile := fun t ht x v => (h.profile t ht x v).trans
      (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg (bracket_pos _).le _))
    coefficient := h.coefficient.trans he }

/-- Numerical choices can be taken of the form ε₀ = 1/(n+1) and C = m+1.
This existence theorem does not evaluate the integers. -/
theorem rational_parameters :
    ∃ n m : ℕ, ∀ ε ∈ Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)),
      SmallDatum ε (m + 1) ∧ ∃ f F c, FocusingSolution ε (m + 1) f F c := by
  obtain ⟨ε₀, C, h₀, _, h⟩ := kinetic_focusing_holds
  obtain ⟨n, hn⟩ := exists_nat_gt ε₀⁻¹
  obtain ⟨m, hm⟩ := exists_nat_gt C
  have he : 1 / ((n : ℝ) + 1) ≤ ε₀ := by
    rw [one_div, inv_le_comm₀ (by positivity) h₀]
    exact (hn.trans (lt_add_one _)).le
  have hc := (hm.trans (lt_add_one _)).le
  refine ⟨n, m, ?_⟩
  intro ε hε
  obtain ⟨hi, f, F, c, hf⟩ := h ε ⟨hε.1, hε.2.trans he⟩
  exact ⟨hi.mono hε.1.le hc, f, F, c, hf.mono hε.1.le hc⟩

end Landau
