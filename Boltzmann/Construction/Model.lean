module

public import Boltzmann.Construction.Development
public import Boltzmann.Limit.InitialDecay

/-!
# A common choice of constants for all velocity truncations

For Proposition 3 (`prop:uniform`) and the corollary in §6, the
reciprocal cutoff radius τ may vary over the reals. In particular
τ = 0 yields the original datum. The initial estimates hold uniformly
with a single choice of the coefficient of each word in (4.6) `eq:uniform`.

Main declaration
* `model_weightedData`
-/

@[expose] public section
namespace Boltzmann

/-- The hypotheses on the initial values in the regularised construction
are met uniformly over reciprocal cutoff radii and amplitudes. -/
theorem model_weightedData {p : ℝ} (hp : 5 < p) :
    ∃ U : WordConstants, ∀ ε : ℝ, 0 < ε → ∀ τ : ℝ, WeightedData p ε U (Initial.model p ε τ 0) := by
  choose U _ h using Initial.word_bound hp
  refine ⟨U,fun ε hε τ => ⟨?_,Initial.model_smooth p ε τ 0,fun I => ?_⟩⟩
  · exact fun x v => (mul_pos (Real.exp_pos _) (free_pos p hε 0 x v)).le
  · exact (h I ε hε τ 0).congr (word_congr (t := 0)
      (f := Initial.model p ε τ) (g := fun _ => Initial.model p ε τ 0) rfl I)

end Boltzmann
