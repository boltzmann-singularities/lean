module

public import BoltzmannBlowup.Fluid.Classical.OrdinaryStep

/-!
# Uniform bounds for all phase derivatives

Section 5, `eq:control`. The exterior estimate and the interior integral
estimate combine at every order to yield a uniform bound with one
spatial power per derivative. This closes the induction for the smooth
Picard approximants.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- The positive cone parameter used to separate the regions. -/
theorem cone_parameter {ε T S : ℝ} (hε : 0 < ε) (hST : S < T) :
    ∃ c : ℝ, 0 < c ∧ 2 * c ≤ (T-S)/ε := by
  have hg := sub_pos.mpr hST
  exact ⟨((T-S)/ε)/2, by positivity, by linarith⟩

namespace Scheme

variable {ε T S C : ℝ} {F : Gas} (q : Scheme ε T S F)

/-- For every order the entire approximation scheme has the uniform
derivative bound with respect to the stronger weight. -/
theorem ordinary_all (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (h : Estimates ε T S C)
    (k : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ n, ∀ t ∈ Icc 0 S, Ordinary ε T t (q.P n) k D := by
  obtain ⟨c,hc,hgap⟩ := cone_parameter hε hST
  have hT := hS.trans hST.le
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      obtain ⟨D,hD,hd⟩ := q.strong hT h
      refine ⟨D,zero_le_one.trans hD,fun n t ht x v => ?_⟩
      rw [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
      exact hd n t ht x v
    obtain ⟨A,hA,ha⟩ := common_bound (m := k-1) (fun i hi => ih i (by omega))
    obtain ⟨B,hB,hb⟩ := q.data.ordinary k
    obtain ⟨E,hE,he⟩ := q.exterior hε hS hST h hc k
    have hA' := zero_le_one.trans hA
    let D := max A (max E (cost ε S ^ k * (B * interiorFactor ε S c ^ k)))
    have hD : A ≤ D := le_max_left ..
    have hD' := hA'.trans hD
    have heD : E ≤ D := (le_max_left ..).trans (le_max_right ..)
    have hbD : cost ε S ^ k * (B * interiorFactor ε S c ^ k) ≤ D :=
      (le_max_right ..).trans (le_max_right ..)
    let K := ordinaryRate ε S C c k A
    have hK : 0 ≤ K := by
      have hp := multiplier_nonneg ε k hA' h.pos.le
      unfold K ordinaryRate cost interiorFactor
      positivity
    have hlow (n i : ℕ) (hi : i < k) (s : ℝ) (hs : s ∈ Icc 0 S) :
        Ordinary ε T s (q.P n) i A := by
      obtain ⟨L,hL,_,hl⟩ := ha i (by omega)
      exact (hl n s hs).enlarge hL
    have hstep (n : ℕ) : ∀ t ∈ Icc 0 S,
        Ordinary ε T t (q.P n) k (D * Mild.clock T K t) := by
      induction n with
      | zero =>
        intro t _ x v
        have hz : Function.uncurry (q.P 0 t) = 0 := by
          rw [q.zero]
          rfl
        rw [jet,hz,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hD' (Mild.clock_pos ..).le)
          (pow_nonneg (bracket_pos _).le _)) (weight_pos ..).le
      | succ n hin =>
        intro t ht x v
        rcases le_total (c * bracket v) ‖Y ε T t x v‖ with hy|hy
        · have hd := heD.trans (le_mul_of_one_le_right hD' (Mild.clock_one hK T t))
          have hd' := hd.trans (le_mul_of_one_le_right (hE.trans hd)
            (one_le_pow₀ (one_le_bracket x) (n := k)))
          exact (he (n+1) t ht x v hy).trans (mul_le_mul_of_nonneg_right hd' (weight_pos ..).le)
        · exact q.inside_step hε hT ht h hc hgap hy (Nat.pos_of_ne_zero hk) hA' hD hB hb hbD n
            (hlow n) rfl hK hin
    exact ⟨D * Mild.clock T K S,mul_nonneg hD' (Mild.clock_pos ..).le,
      fun n t ht => (hstep n t ht).enlarge
        (mul_le_mul_of_nonneg_left (Mild.clock_mono hK T ht.2) hD')⟩

end Scheme
end BoltzmannBlowup.Fluid.Classical
