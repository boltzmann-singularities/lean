module

public import Boltzmann.Data.Schwartz
public import Boltzmann.Fast.JetAlgebra
public import Boltzmann.Fast.Tail

/-!
# Uniform phase decay in separate variables

Corollary 5 (`sec:consequences`) concerns rapid decay in the whole phase space.
For the time recurrence in §5, `SchwartzJets` expresses this property using the
six coordinate derivatives and separate spatial and velocity powers. The lemmas
`SchwartzJets.of_rapid` and `SchwartzJets.rapid` convert to and from the uniform
tensor estimate. Keeping the space and velocity weights separate permits applying
the collision estimate at a fixed position without losing spatial decay.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Fast

/-- Joint polynomial decay of all orders, uniform in time. -/
def PhaseDecay (f : Gas) : Prop :=
  ∀ (m : ℕ) (q : ℝ), 0 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
    ‖f t x v‖ ≤ C / (1 + ‖x‖) ^ m * bracket v ^ (-q)

/-- The phase derivatives are jointly continuous and decay uniformly
in every pair of polynomial weights. -/
structure SchwartzJets (f : Gas) : Prop extends Jets (Icc 0 2) f where
  /-- Uniform decay of each Cartesian derivative. -/
  decay : ∀ I, PhaseDecay (chain I f)

variable {f g : Gas}

/-- The triangle inequality for uniform phase decay. -/
theorem PhaseDecay.add (hf : PhaseDecay f) (hg : PhaseDecay g) : PhaseDecay (f + g) := by
  intro m q hq
  obtain ⟨C, hC, hb⟩ := hf m q hq
  obtain ⟨D, hD, hd⟩ := hg m q hq
  refine ⟨C + D, add_nonneg hC hD, fun t ht x v => ?_⟩
  rw [add_div, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb t ht x v) (hd t ht x v))

/-- Phase decay depends only on values on the slab. -/
theorem PhaseDecay.congr (hf : PhaseDecay f) (he : ∀ t ∈ Icc (0 : ℝ) 2, f t = g t) :
    PhaseDecay g := by
  intro m q hq
  obtain ⟨C, hC, hb⟩ := hf m q hq
  exact ⟨C, hC, fun t ht => he t ht ▸ hb t ht⟩

/-- Multiplication by a velocity factor costs at most one power. -/
theorem PhaseDecay.mul (hf : PhaseDecay f) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, ‖g t x v‖ ≤ B * bracket v) :
    PhaseDecay (g * f) := by
  intro m q hq
  obtain ⟨C, hC, hb⟩ := hf m (q + 1) (by linarith)
  refine ⟨B * C, mul_nonneg hB hC, fun t ht x v => ?_⟩
  simp only [Pi.mul_apply, norm_mul]
  refine (mul_le_mul (hg t ht x v) (hb t ht x v) (norm_nonneg _)
    (mul_nonneg hB (bracket_pos _).le)).trans_eq ?_
  have he : bracket v * bracket v ^ (-(q + 1)) = bracket v ^ (-q) := by
    rw [mul_comm, ← Real.rpow_add_one (bracket_pos v).ne', show -(q + 1) + 1 = -q by ring]
  rw [← he]
  ring

namespace SchwartzJets

/-- The common tensor estimates imply uniform decay of all Cartesian chains. -/
theorem of_rapid (hj : Jets (Icc 0 2) f)
    (h : Rapid f (fun _ x v => phaseRadius (x, v))) : SchwartzJets f := by
  refine ⟨hj, fun I m q hq => ?_⟩
  obtain ⟨j, J, rfl⟩ := directions_surj I
  obtain ⟨C, hC, hb⟩ := h j (m + ⌈q⌉₊)
  refine ⟨C, hC.le, fun t ht x v => ?_⟩
  rw [chain_eval (hj.smooth _ ht)]
  have h₁ (i : PhaseIndex) : ‖phaseAxis i‖ = 1 := by
    cases i <;> simp [phaseAxis, Prod.norm_def, norm_coord]
  have he := (phaseD j f t x v).le_opNorm (fun i => phaseAxis (J i))
  simp only [h₁, Finset.prod_const_one, mul_one] at he
  refine he.trans ?_
  have hv := bracket_pos v
  have hu := one_le_phaseRadius (x, v)
  have hx : 1 + ‖x‖ ≤ phaseRadius (x, v) := le_add_of_nonneg_right (norm_nonneg _)
  have hv' : bracket v ^ q ≤ phaseRadius (x, v) ^ ⌈q⌉₊ := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow hv.le ?_ hq).trans
      (Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil q))
    change bracket v ≤ 1 + ‖x‖ + ‖v‖
    linarith [bracket_le v, norm_nonneg x]
  rw [Real.rpow_neg hv.le, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity),
    mul_comm]
  have hprod := mul_le_mul (pow_le_pow_left₀ (by positivity) hx m) hv'
    (Real.rpow_nonneg hv.le _) (pow_nonneg (zero_le_one.trans hu) _)
  rw [← pow_add] at hprod
  exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans (hb t ht (x, v))

/-- Joint rapid decay implies locally uniform velocity bounds. -/
theorem localRapid (hf : SchwartzJets f) : LocalRapid (Icc 0 2) f := by
  intro q hq
  refine ⟨hf.toJets, fun I => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.decay I 0 q hq
  apply decay_uniform hC
  simpa only [pow_zero, div_one] using hb

/-- Taking any one of the six phase derivatives preserves rapid decay. -/
theorem axis (hf : SchwartzJets f) (i : PhaseIndex) : SchwartzJets (Fast.axis i f) :=
  ⟨hf.toJets.axis i, fun I => hf.decay (i :: I)⟩

/-- Reassembly of the full phase tensors with separate weights. -/
theorem tensor (hf : SchwartzJets f) (j m : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v,
      ‖phaseD j f t x v‖ ≤ C / (1 + ‖x‖) ^ m * bracket v ^ (-q) := by
  obtain ⟨R, hR⟩ := exists_reconstruction j
  choose M hM hD using fun J : Fin j → PhaseIndex => hf.decay (directions J) m q hq
  have hs : 0 ≤ ∑ J, M J := Finset.sum_nonneg fun J _ => hM J
  refine ⟨‖R‖ * ∑ J, M J, by positivity, fun t ht x v => ?_⟩
  have hv := Real.rpow_nonneg (bracket_pos v).le (-q)
  rw [← hR (phaseD j f t x v), mul_div_assoc, mul_assoc]
  refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro J
  rw [← chain_eval (hf.smooth t ht)]
  exact (hD J t ht x v).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right
      (Finset.single_le_sum (fun J _ => hM J) (Finset.mem_univ J)) (by positivity)) hv)

/-- The uniform phase tensor estimate used for the Schwartz approximation. -/
theorem rapid (hf : SchwartzJets f) : Rapid f (fun _ x v => phaseRadius (x, v)) := by
  intro j N
  obtain ⟨C, hC, hb⟩ := hf.tensor j N N (by positivity)
  refine ⟨2 ^ N * C + 1, by positivity, fun t ht z => ?_⟩
  have hv := bracket_pos z.2
  have hx : 1 ≤ 1 + ‖z.1‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hR : phaseRadius z ≤ 2 * ((1 + ‖z.1‖) * bracket z.2) := by
    unfold phaseRadius
    linarith only [norm_le_bracket z.2, le_mul_of_one_le_right (zero_le_one.trans hx)
      (one_le_bracket z.2), le_mul_of_one_le_left hv.le hx]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (zero_le_one.trans (one_le_phaseRadius z)) hR N) (norm_nonneg _)).trans
  rw [mul_pow, mul_pow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := hb t ht z.1 z.2
  rw [Real.rpow_neg hv.le, Real.rpow_natCast, ← div_eq_mul_inv,
    div_div, le_div_iff₀ (by positivity), mul_comm] at h
  exact h

end SchwartzJets
end Boltzmann
