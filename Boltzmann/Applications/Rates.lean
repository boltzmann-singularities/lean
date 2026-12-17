module

public import Boltzmann.MainTheorem

/-!
# Examples of singular orders and rates from §1

The examples following Theorem 1 (`theo:main`) use the order and rate
in (1.4), `eq:blow`. The results below specialise the existence theorem
to actual laws. They give families of solutions at orders one, two,
three and seven. The two logarithms in the noncutoff order-zero case
both occur for a concrete density.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter Topology

/-- A solution family with a prescribed explicit divergent derivative
and two-sided rate. All the other conclusions of Theorem 1 and the
uniqueness proposition hold for each member as well. -/
def ExplicitRate (p γ s : ℝ) {N : Bool} (L : AngularLaw s N)
    (j : ℕ) (R : ℝ → ℝ) : Prop :=
  ∃ ε₀ δ c C : ℝ, ∃ A : ℕ → ℝ, 0 < ε₀ ∧ 0 < δ ∧ 0 < c ∧ 0 < C ∧
    (∀ i, 0 < A i) ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ f : Gas,
      FocusingSolution p γ s L ε δ c C A f ∧ Additional p γ s L ε f ∧
      (∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
        Tendsto (fun t => timeD j f t x v) (𝓝[<] 1) atBot) ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ x v : Vel, ‖x‖ + ‖v‖ ≤ δ →
        c * ε ^ 2 * R u ≤ -timeD j f (1 - u) x v ∧
        -timeD j f (1 - u) x v ≤ C * ε ^ 2 * R u

/-- Specialise Theorem 1 using a calculation of the order and the rate. -/
theorem explicitRate_of_eq {p γ s : ℝ} {N : Bool} (hp : Parameters p γ s N)
    (L : AngularLaw s N) {j : ℕ} {R : ℝ → ℝ}
    (hj : k p γ s + 1 = j) (hR : ∀ u, rate (alpha p γ s) (nu N s) u = R u) :
    ExplicitRate p γ s L j R := by
  obtain ⟨ε₀, δ, c, C, A, hε₀, hδ, hc, hC, hA, h⟩ := focusingWithUniqueness_holds hp L
  refine ⟨ε₀, δ, c, C, A, hε₀, hδ, hc, hC, hA, ?_⟩
  intro ε hε
  obtain ⟨_, f, hf, ha⟩ := h ε hε
  subst j
  refine ⟨f, hf, ha, fun _ _ hball => hf.blowup.tendsto_atBot hε.1 hc hball, ?_⟩
  rw [← funext hR]
  exact hf.blowup

/-- The noncutoff power law β(θ) = θ^(-5/2). -/
def threeQuarterLaw : AngularLaw (3/4) true :=
  AngularLaw.power _ (by norm_num) (by norm_num)

/-- At γ = 1 even the first time derivative diverges like u^(-1/4). -/
theorem first_derivative_example :
    ExplicitRate (21/4) 1 (3/4) threeQuarterLaw 1 (fun u => u ^ (-(1/4) : ℝ)) :=
  explicitRate_of_eq (by constructor <;> norm_num) threeQuarterLaw
    quarter_rate_hard.1 quarter_rate_hard.2

/-- The same datum and angular law give the same rate in the second
derivative for Maxwell molecules. -/
theorem maxwell_example :
    ExplicitRate (21/4) 0 (3/4) threeQuarterLaw 2 (fun u => u ^ (-(1/4) : ℝ)) :=
  explicitRate_of_eq (by constructor <;> norm_num) threeQuarterLaw
    quarter_rate_maxwell.1 quarter_rate_maxwell.2

/-- The logarithmically divergent angular density β(θ) = 1/θ. -/
def logarithmicLaw : AngularLaw 0 true := AngularLaw.power _ le_rfl one_pos

/-- At α = 0 in (N) with s = 0 the signed rate is the square of a logarithm. -/
theorem double_log_example :
    ExplicitRate 6 1 0 logarithmicLaw 3 (fun u => Real.log (1 / u) ^ 2) := by
  have hk : k 6 1 0 = 2 := by
    rw [k, Nat.ceil_eq_iff (by norm_num), d]
    norm_num
  refine explicitRate_of_eq (by constructor <;> norm_num) _ (by rw [hk]) ?_
  intro u
  norm_num [rate, hk, alpha, nu, d, sq]

/-- A seventh-order singularity for a soft potential with an integrable
angular law of constant density in the polar angle. -/
theorem seventh_order_example :
    ExplicitRate 6 (-(5/2)) 0 AngularLaw.unitCutoff 7 (fun u => u ^ (-(1/2) : ℝ)) := by
  have hj := order_seven (γ := -(5/2)) (s := 0) (by norm_num [d, mem_Ioo])
  refine explicitRate_of_eq (by constructor <;> norm_num) _ hj ?_
  intro u
  have hk : k 6 (-(5/2)) 0 = 6 := by omega
  norm_num [rate, hk, alpha, nu, d]

end Boltzmann
