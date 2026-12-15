module

public import BoltzmannBlowup.Fluid.Renormalized.Pair
public import BoltzmannBlowup.Fluid.Renormalized.Fatou

/-!
# Limits of entropy production at vacuum

For Remark 4, `sec:conclude`, `cost_lower` proves the pointwise
lower bound used in Fatou's lemma. The stronger `cost_pair` shows
that the two products must vanish together wherever the limiting
lower production is finite.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace BoltzmannBlowup.Fluid.Renormalized

variable {A B K : ℕ → ℝ} {a b : ℝ}

/-- Interchange the incoming and outgoing products in the cost. -/
theorem cost_comm (a b : ℝ) : cost a b = cost b a := by
  unfold cost
  rw [← inv_div a b,Real.log_inv]
  ring

/-- The extended-real lower limit dominates the real production formula. -/
theorem cost_lower (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hk : Tendsto K atTop (𝓝 1)) :
    ENNReal.ofReal (cost a b) ≤
      liminf (fun i => ENNReal.ofReal (K i * cost (A i) (B i))) atTop := by
  by_cases ha' : a = 0
  · simp [ha',cost]
  by_cases hb' : b = 0
  · simp [hb',cost]
  have h₁ := (ha.div hb hb').log (div_ne_zero ha' hb')
  have h₂ := hk.mul (((ha.sub hb).mul h₁).div_const 4)
  rw [one_mul] at h₂
  exact (ENNReal.tendsto_ofReal h₂).liminf_eq.ge

/-- A positive product divided by one tending to zero forces arbitrarily
large local production, even with a cap tending to one. -/
theorem cost_infinite (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 0))
    (hk : Tendsto K atTop (𝓝 1)) (hp : 0 < a) (hB : ∀ i, 0 < B i) :
    liminf (fun i => ENNReal.ofReal (K i * cost (A i) (B i))) atTop = ∞ := by
  have h₁ : Tendsto B atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb,Eventually.of_forall hB⟩
  have h₂ : Tendsto (fun i => A i / B i) atTop atTop := by
    simp only [div_eq_mul_inv]
    exact ha.pos_mul_atTop hp h₁.inv_tendsto_nhdsGT_zero
  have h₃ := (ha.sub hb).pos_mul_atTop (by simpa using hp) (Real.tendsto_log_atTop.comp h₂)
  have h₄ := hk.pos_mul_atTop zero_lt_one (h₃.atTop_div_const (by norm_num : (0:ℝ) < 4))
  exact (ENNReal.tendsto_ofReal_atTop.comp h₄).liminf_eq

/-- At a point of finite lower production there can be no mismatch
between vanishing incoming and outgoing products. -/
theorem cost_pair (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (hk : Tendsto K atTop (𝓝 1)) (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i)
    (hf : liminf (fun i => ENNReal.ofReal (K i * cost (A i) (B i))) atTop < ∞) :
    a = 0 ↔ b = 0 := by
  have h₁ : 0 ≤ a := le_of_tendsto_of_tendsto' tendsto_const_nhds ha (fun i => (hA i).le)
  have h₂ : 0 ≤ b := le_of_tendsto_of_tendsto' tendsto_const_nhds hb (fun i => (hB i).le)
  constructor
  · rintro rfl
    by_contra h
    simp_rw [cost_comm (A _) (B _)] at hf
    exact hf.ne (cost_infinite hb ha hk (lt_of_le_of_ne h₂ (Ne.symm h)) hA)
  · rintro rfl
    by_contra h
    exact hf.ne (cost_infinite ha hb hk (lt_of_le_of_ne h₁ (Ne.symm h)) hB)

end BoltzmannBlowup.Fluid.Renormalized
