module

public import BoltzmannBlowup.Fluid.Capped.Reference
public import BoltzmannBlowup.Fluid.Capped.Limit

/-!
# Propagation of two phase moments in the capped equation

Use the signed difference estimate of `eq:integrated` with the Maxwellian
as comparison state. Nonnegativity makes the capping factor contractive.
Fatou passes the time-dependent estimate from every iterate to the limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Capped

open Moments (Bound equilibrium moment)

variable {ε n A B C D U t : ℝ} {F : Gas} {d : Vel → Vel → ℝ}

/-- Growth rate for the phase norm on a velocity slab with bound B and
kernel constant C. -/
def momentRate (ε n B C : ℝ) :=
  frequency ε n + (ε ^ 2)⁻¹ * (4 * (B * C + 2 * moment 2 M))

/-- Positivity of the rate used for the phase norm. -/
theorem momentRate_pos (hε : 0 < ε) (hn : 0 < n) (hB : 0 < B) (hC : 0 < C) :
    0 < momentRate ε n B C := by
  have hν := frequency_pos hε hn
  have hm := Moments.equilibrium_moment.nonneg
  unfold momentRate
  positivity

/-- The deviation of the jump forcing is bounded in the phase norm. -/
theorem Slab.forcing_moment (h : Slab U B F) (hm : Slab U B reference)
    (hε : 0 < ε) (hn : 0 < n) (hk : Mild.KernelBounds ε (U+1) U C) (ht : t ∈ Icc 0 U)
    (hD : Bound 2 (F t - equilibrium) D) :
    Bound 2 ((forcing ε n F - forcing ε n reference) t)
      (Real.exp (frequency ε n*t) * (momentRate ε n B C * D)) := by
  have ht' : t ∈ Mild.regularTimes (U+1) U := by rwa [regular]
  have hq := Moments.signed_difference hk h.pos.le Moments.equilibrium_moment.nonneg
    (h.weighted _ _) hm.joint ht' (fun _ => Moments.equilibrium_moment) hD
  have hs := ((h.forcing_source hε hn).sub (hm.forcing_source hε hn)).joint.phase ht'
  have hb := (hD.scale (frequency ε n)).scale (Real.exp (frequency ε n*t))
  have hc := hq.scale (Real.exp (frequency ε n*t))
  refine (hb.add_of_le hc hs.measurable ?_).widen ?_
  · intro x v
    rw [forcing_abs, abs_mul (Real.exp _), abs_mul (Real.exp _), abs_of_pos (Real.exp_pos _),
      ← mul_add]
    exact mul_le_mul_of_nonneg_left
      ((h.slice t ht x).jump_deviation (hm.slice t ht x) ε hn v) (Real.exp_pos _).le
  · rw [unit_weight ht, abs_of_pos (Real.exp_pos _), abs_of_pos (frequency_pos hε hn)]
    exact le_of_eq (by unfold momentRate; ring)

/-- The damped transport response preserves the exponential phase bound. -/
theorem Slab.respond_moment (h : Slab U B F) (hm : Slab U B reference)
    (hε : 0 < ε) (hn : 0 < n) (hk : Mild.KernelBounds ε (U+1) U C)
    (h₀ : Bound 2 (d - equilibrium) D)
    (hF : ∀ s ∈ Icc 0 U, Bound 2 (F s - equilibrium) (major D (momentRate ε n B C) s))
    (ht : t ∈ Icc 0 U) :
    Bound 2 (respond ε n d F t - equilibrium) (major D (momentRate ε n B C) t) := by
  let K := momentRate ε n B C
  let g := fun s => Real.exp (frequency ε n*s) * (K * major D K s)
  have hi : IntegrableOn g (Icc 0 t) :=
    (show Continuous g by unfold g major; fun_prop).continuousOn.integrableOn_Icc
  have hs := (h.forcing_source hε hn).sub (hm.forcing_source hε hn)
  have hu := Moments.Bound.transport (j := 2) hs ht hi (fun s hr => by
    have hr' := Icc_subset_Icc le_rfl ht.2 hr.1
    exact h.forcing_moment hm hε hn hk hr' (hF s hr')) ε
  have hfree := h₀.flight ε (-t)
  rw [h.respond_deviation hm hε hn ht]
  refine ((hfree.add hu).scale _).widen ?_
  rw [abs_of_pos (Real.exp_pos _)]
  have hle := comparison (K := K) (frequency_pos hε hn).le ht.1 h₀.nonneg zero_le_one
    (le_of_eq (mul_one D).symm) hi (fun _ _ => by simp only [g,mul_one,le_refl])
  simpa only [mul_one] using hle

/-- Uniform second moment along the entire iteration. -/
theorem Setup.moment (h : Setup ε n A d) (hk : Mild.KernelBounds ε (U+1) U C)
    (h₀ : Bound 2 (d - equilibrium) D) (j : ℕ) :
    ∀ t ∈ Icc 0 U, Bound 2 (iterate ε n d j t - equilibrium)
      (major D (momentRate ε n (major A (growth ε n) U) C) t) := by
  induction j with
  | zero =>
    intro t ht
    change Bound 2 (equilibrium - equilibrium) _
    rw [sub_self]
    exact (Bound.zero 2).widen (mul_nonneg h₀.nonneg (Real.exp_pos _).le)
  | succ j ih =>
    exact fun _ ht => (h.slab U j).respond_moment (h.reference_slab U) h.knudsen h.cap
      hk h₀ ih ht

/-- The limit propagates the integrated second moment of its initial
deviation, without extra spatial decay hypotheses. -/
theorem Approaches.moment_bound (hf : Approaches ε n d F) (h : Setup ε n A d)
    (hi : Integrable (phaseWeight 2 (d - equilibrium)) (volume.prod volume))
    (U : ℝ) (hU : 0 ≤ U) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Icc 0 U, Bound 2 (F t - equilibrium) D := by
  obtain ⟨C,hk⟩ := Mild.kernel_bounds h.knudsen (show 0 ≤ U+1 by positivity)
    (show U ≤ U+1+1 by linarith)
  have h₀ : Bound 2 (d - equilibrium) (phaseNorm 2 (d - equilibrium) + 1) :=
    ⟨h.data.continuous.measurable.sub Moments.equilibrium_meas,hi,le_add_of_nonneg_right zero_le_one⟩
  let K := momentRate ε n (major A (growth ε n) U) C
  have hK : 0 < K := momentRate_pos h.knudsen h.cap (major_pos h.background.pos _ _) hk.pos
  have hD : 0 < phaseNorm 2 (d - equilibrium) + 1 :=
    add_pos_of_nonneg_of_pos (Moments.phaseNorm_nonneg _ _) zero_lt_one
  refine ⟨_,major_pos hD K U,fun t ht => ?_⟩
  refine Bound.limit (u := fun j => iterate ε n d j t - equilibrium)
    (fun j => (h.moment hk h₀ j t ht).widen (major_mono hD.le hK.le ht.2)) ?_
  exact fun x v => (hf t ht.1 x v).sub_const (equilibrium x v)

end BoltzmannBlowup.Fluid.Capped
