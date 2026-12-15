module

public import BoltzmannBlowup.Fluid.HeatPositive.Bump
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Strict positivity of the transported temperature

For §2 (`sec:regular`, `eq:approx`), we obtain a lower bound along
every straight path starting at a positive point of the initial datum.
The path velocity is arbitrary and the damping rate depends on it.
At every positive time the endpoints cover all of space.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal

open Thermal.Positive

variable {S : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ}

/-- A single compact seed can be chosen independently of the fluid
velocity and of every time and space rescaling. -/
theorem seed_exists : ∃ ψ : Vel → ℝ, Seed ψ := by
  let χ : ContDiffBump (0 : Vel) := ⟨1,2,zero_lt_one,one_lt_two⟩
  refine ⟨χ,χ.contDiff,χ.hasCompactSupport,χ.nonneg',0,?_⟩
  rw [χ.one_of_mem_closedBall (by simp [χ])]
  exact zero_lt_one

/-- A positive lower bound transported along all rays from a point
of positivity of the initial datum. -/
theorem Heat.path (hS : 0 < S) (hu : HydroSolution S U p)
    (h : Heat S U θ) (hp : Seed (θ 0)) :
    ∃ (y : Vel) (c : ℝ), 0 < c ∧ ∀ v : Vel, ∃ K : ℝ, 0 < K ∧
      ∀ t ∈ Icc 0 S, c * Real.exp (-K * t) ≤ θ t (y + t • v) := by
  obtain ⟨y,r,a,hr,ha,h₀⟩ := bump_fits hp
  refine ⟨y,a * (r^2)^2,by positivity,?_⟩
  intro v
  obtain ⟨C,hC,hc⟩ := relative_speed hu v
  let K := damping C r
  let R := ‖y‖ + S * (1 + ‖v‖) + r
  have hn := h.nonnegative hu hp.nonnegative
  have he : ∀ t ∈ Icc 0 S, ∀ x, bump y v r a K t x ≤ θ t x := by
    refine comparison h R ?_ (h₀ v K) ?_ ?_
    · unfold Function.uncurry bump deficit offset
      fun_prop
    · intro t ht x hx
      have hz : ‖y‖ + S * ‖v‖ + r ≤ ‖x‖ := by
        unfold R at hx
        linarith only [hx,hS]
      rw [bump_far hr ht hz]
      exact hn t ht x
    · intro t ht x hx
      have ht' : t ∈ Icc 0 S := ⟨ht.1.le,ht.2⟩
      exact bump_below hr ha (hc t ht' x) ((hn t ht' x).trans_lt hx)
  refine ⟨K,by unfold K damping; positivity,?_⟩
  intro t ht
  have hm := he t ht (y + t • v)
  simp only [bump,deficit,offset,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,sub_zero,max_eq_right (sq_nonneg _)] at hm
  exact le_trans (le_of_eq (by ring)) hm

/-- A nonnegative, nontrivial temperature seed becomes strictly positive
at every point and at each positive time, including the final time. -/
theorem Heat.positive (hS : 0 < S) (hu : HydroSolution S U p) (h : Heat S U θ)
    (hp : Seed (θ 0)) (t : ℝ) (ht : t ∈ Ioc 0 S) (x : Vel) : 0 < θ t x := by
  obtain ⟨y,c,hc,he⟩ := h.path hS hu hp
  obtain ⟨K,_,hk⟩ := he (t⁻¹ • (x - y))
  have hn := hk t ⟨ht.1.le,ht.2⟩
  rw [smul_inv_smul₀ ht.1.ne',add_sub_cancel] at hn
  exact (mul_pos hc (Real.exp_pos _)).trans_le hn

end BoltzmannBlowup.Fluid.Thermal
