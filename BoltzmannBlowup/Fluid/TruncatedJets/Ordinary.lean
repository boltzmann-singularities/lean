module

public import BoltzmannBlowup.Fluid.TruncatedJets.Moving

/-!
# Uniform ordinary derivatives of the exact truncations

§5.2, `eq:control`. On the interior of the focusing cone the derivative budget
is controlled by the spatial powers. Passing to the limit in the inner
approximation index preserves the estimates at every cut, with a common
constant on any slab ending strictly before the focus.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open BoltzmannBlowup.Fluid.Classical
namespace BoltzmannBlowup.Fluid.TruncatedJets


variable {ε T S B C : ℝ} {F : Gas} {P : ℕ → Gas}

/-- Uniform bounds up to any order on all approximations of the family.
One power of position is allowed per phase derivative. -/
theorem Family.ordinary (p : Family ε T S B F P) (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T)
    (h : Estimates ε T S C) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j n, ∀ t ∈ Icc 0 S, Ordinary ε T t ((p.q j).P n) k D := by
  obtain ⟨c,hc,hgap⟩ := cone_parameter hε hST
  have hT := hS.trans hST.le
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst k
      obtain ⟨D,hD,hd⟩ := p.strong hT h
      refine ⟨D,hD,fun j n t ht x v => ?_⟩
      rw [jet,norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_zero,mul_one]
      exact hd j n t ht x v
    obtain ⟨A,hA,ha⟩ := common_bound (m := k-1) (fun i hi => ih i (by omega))
    obtain ⟨H,hH,hh⟩ := p.data.ordinary k
    obtain ⟨E,hE,he⟩ := p.exterior hε hS hST h hc k
    have hA' := zero_le_one.trans hA
    let D := max A (max E (cost ε S ^ k * (H * interiorFactor ε S c ^ k)))
    have hD : A ≤ D := le_max_left ..
    have hD' := hA'.trans hD
    have heD : E ≤ D := (le_max_left ..).trans (le_max_right ..)
    have hhD : cost ε S ^ k * (H * interiorFactor ε S c ^ k) ≤ D :=
      (le_max_right ..).trans (le_max_right ..)
    let K := ordinaryRate ε S C c k A
    have hK : 0 ≤ K := by
      have hp := multiplier_nonneg ε k hA' h.pos.le
      unfold K ordinaryRate cost interiorFactor
      positivity
    have hlow (j n i : ℕ) (hi : i < k) (s : ℝ) (hs : s ∈ Icc 0 S) :
        Ordinary ε T s ((p.q j).P n) i A := by
      obtain ⟨L,hL,_,hl⟩ := ha i (by omega)
      exact (hl j n s hs).enlarge hL
    have hg (j r : ℕ) : Ordinary ε T 0 ((p.q j).g r) k H := by
      rw [p.initial]
      exact hh j
    have hstep (j n : ℕ) : ∀ t ∈ Icc 0 S,
        Ordinary ε T t ((p.q j).P n) k (D * Mild.clock T K t) := by
      induction n with
      | zero =>
        intro t _ x v
        have hz : Function.uncurry ((p.q j).P 0 t) = 0 := by rw [Scheme.zero]; rfl
        rw [jet,hz,iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hD' (Mild.clock_pos ..).le)
          (pow_nonneg (bracket_pos _).le _)) (Classical.weight_pos ..).le
      | succ n hin =>
        intro t ht x v
        rcases le_total (c * bracket v) ‖Y ε T t x v‖ with hy|hy
        · have hd := heD.trans (le_mul_of_one_le_right hD' (Mild.clock_one hK T t))
          have hd' := hd.trans (le_mul_of_one_le_right (hE.trans hd)
            (one_le_pow₀ (one_le_bracket x) (n := k)))
          exact (he j (n+1) t ht x v hy).trans
            (mul_le_mul_of_nonneg_right hd' (Classical.weight_pos ..).le)
        · exact (p.q j).inside_step hε hT ht h hc hgap hy (Nat.pos_of_ne_zero hk)
            hA' hD hH (hg j) hhD n (hlow j n) rfl hK hin
    exact ⟨D * Mild.clock T K S,mul_nonneg hD' (Mild.clock_pos ..).le,
      fun j n t ht => (hstep j n t ht).enlarge
        (mul_le_mul_of_nonneg_left (Mild.clock_mono hK T ht.2) hD')⟩

/-- Uniform high-order estimates of §5.2 for the exact solutions on a closed slab. -/
structure Uniform (ε T S : ℝ) (P : ℕ → Gas) : Prop where
  /-- Global bounds on ordinary derivatives in the stronger envelope. -/
  ordinary : ∀ m, ∃ D : ℝ, 0 ≤ D ∧ ∀ j, ∀ t ∈ Icc 0 S, Ordinary ε T t (P j) m D
  /-- Exterior estimates have no dependence on position beyond the envelope. -/
  exterior : ∀ c > (0:ℝ), ∀ m : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ j, ∀ t ∈ Icc 0 S, ∀ x v,
    c * bracket v ≤ ‖Y ε T t x v‖ →
      ‖jet m (P j) t (x,v)‖ ≤ D * Classical.weight ε T t x v

/-- Pass the weighted jet inequalities to every exact solution by taking the inner
limit with the truncation index still free. -/
theorem uniform (hε : 0 < ε) (hS : 0 ≤ S) (hST : S < T) (hB : 0 < B)
    (hp : ∀ j, Mild.Solution ε T S B (P j)) (hg : Data ε T F P) : Uniform ε T S P := by
  obtain ⟨p⟩ := family hε hS hST hB hp hg
  obtain ⟨C,h⟩ := estimates hε hS hST
  have hl (j m : ℕ) := ((p.q j).jets hε hS hST h (hp j).continuous m).2
  constructor
  · intro m
    obtain ⟨D,hD,hd⟩ := p.ordinary hε hS hST h m
    exact ⟨D,hD,fun j t ht x v => le_of_tendsto (hl j m t ht (x,v)).norm
      (Eventually.of_forall fun n => hd j n t ht x v)⟩
  · intro c hc m
    obtain ⟨D,hD,hd⟩ := p.exterior hε hS hST h hc m
    exact ⟨D,hD,fun j t ht x v hy => le_of_tendsto (hl j m t ht (x,v)).norm
      (Eventually.of_forall fun n => hd j n t ht x v hy)⟩

/-- Local integrable majorant with two velocity moments common to all exact cuts. -/
theorem Uniform.moments (h : Uniform ε T S P) (hε : 0 < ε) (hST : S < T) (m : ℕ) (R : ℝ) :
    ∃ b : Vel → ℝ, Integrable b ∧ ∀ j, ∀ t ∈ Icc 0 S, ∀ x v : Vel, ‖x‖ ≤ R →
      bracket v ^ 2 * ‖jet m (P j) t (x,v)‖ ≤ b v := by
  obtain ⟨C,hC,hc⟩ := local_weight hε hST R
  obtain ⟨D,hD,hd⟩ := h.ordinary m
  refine ⟨_,(Gain.integrable_bracket (by norm_num : 3 < (7:ℝ)/2)).const_mul
    (D * (1+|R|)^m * C),fun j t ht x v hx => ?_⟩
  have hb := (bracket_le x).trans (add_le_add (le_refl (1 : ℝ)) (hx.trans (le_abs_self _)))
  have hb' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos x).le hb m) hD
  have hj := (hd j t ht x v).trans (mul_le_mul hb' (hc t ht x v hx)
    (Classical.weight_pos ..).le (by positivity))
  refine (mul_le_mul_of_nonneg_left hj (sq_nonneg _)).trans_eq ?_
  have he : bracket v ^ 2 * bracket v ^ (-(11:ℝ)/2) = bracket v ^ (-((7:ℝ)/2)) := by
    rw [← Real.rpow_natCast,← Real.rpow_add (bracket_pos v)]
    norm_num
  rw [← he]
  ring

end BoltzmannBlowup.Fluid.TruncatedJets
