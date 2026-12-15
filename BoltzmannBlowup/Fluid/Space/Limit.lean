module

public import BoltzmannBlowup.Fluid.Space.Sobolev

/-!
# Limits in the profile norm

Limit rules for the topology in `eq:profile`. Using the whole-space
Sobolev inequality, convergence of the three spatial derivatives is
enough for convergence in X.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {α : Type*} {l : Filter α} {u v : α → Vel → Vel} {f g : Vel → Vel}

/-- Convergence of smooth representatives in X, including membership. -/
structure XLimit (u : α → Vel → Vel) (l : Filter α) (f : Vel → Vel) : Prop where
  /-- The limit is an element of X. -/
  target : MemX f
  /-- All sufficiently late elements belong to X. -/
  mem : ∀ᶠ a in l, MemX (u a)
  /-- Convergence in the sum norm. -/
  tendsto : Tendsto (fun a => xNorm (u a - f)) l (𝓝 0)

/-- A constant family converges. -/
theorem MemX.const_limit (hf : MemX f) : XLimit (fun _ : α => f) l f :=
  ⟨hf, .of_forall fun _ => hf, by simp [xNorm_zero, tendsto_const_nhds]⟩

/-- Restriction to a smaller filter. -/
theorem XLimit.comp {β : Type*} {l' : Filter β} {a : β → α}
    (h : XLimit u l f) (ha : Tendsto a l' l) : XLimit (fun b => u (a b)) l' f :=
  ⟨h.target, ha.eventually h.mem, h.tendsto.comp ha⟩

/-- A vanishing error leaves an X limit unchanged. -/
theorem XLimit.trans (h : XLimit u l f) (hv : ∀ᶠ a in l, MemX (v a))
    (hd : Tendsto (fun a => xNorm (v a - u a)) l (𝓝 0)) : XLimit v l f := by
  refine ⟨h.target, hv, ?_⟩
  have ht := hd.add h.tendsto
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => xNorm_nonneg _) ?_
  filter_upwards [hv, h.mem] with a ha ha'
  exact xNorm_triangle ha ha' h.target

/-- The distance of two families converging to the same field tends to zero. -/
theorem XLimit.dist (h : XLimit u l f) (h' : XLimit v l f) :
    Tendsto (fun a => xNorm (u a - v a)) l (𝓝 0) := by
  have ht := h.tendsto.add h'.tendsto
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => xNorm_nonneg _) ?_
  filter_upwards [h.mem, h'.mem] with a ha ha'
  simpa only [xNorm_sub_comm f (v a)] using xNorm_triangle ha h.target ha'

/-- Convergence is preserved under variable scalar factors. -/
theorem XLimit.smul {b : α → ℝ} {c : ℝ} (h : XLimit u l f) (hb : Tendsto b l (𝓝 c)) :
    XLimit (fun a => b a • u a) l (c • f) := by
  have ht := (hb.abs.mul h.tendsto).add
    ((hb.sub_const c).abs.mul_const (xNorm f))
  simp only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] at ht
  refine ⟨h.target.smul _, h.mem.mono fun _ ha => ha.smul _, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => xNorm_nonneg _) ?_
  filter_upwards [h.mem] with a ha
  have H := xNorm_triangle (ha.smul (b a)) (h.target.smul (b a)) (h.target.smul c)
  rwa [← smul_sub, ← sub_smul, xNorm_smul _ (ha.sub h.target), xNorm_smul _ h.target] at H

/-- Convergence from the homogeneous seminorm. -/
theorem xLimit_of_gradNorm (hf : MemX f) (h : ∀ᶠ a in l, MemX (u a))
    (hd : Tendsto (fun a => gradNorm (u a - f)) l (𝓝 0)) : XLimit u l f := by
  obtain ⟨C, _, hC⟩ := sobolev_X
  have ht := hd.const_mul C
  rw [mul_zero] at ht
  refine ⟨hf, h, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => xNorm_nonneg _) ?_⟩
  filter_upwards [h] with a ha
  exact hC _ (ha.sub hf)

/-- Dominated convergence for the spatial derivatives. -/
theorem xLimit_of_dominated [l.IsCountablyGenerated] (hf : MemX f) (h : ∀ᶠ a in l, MemX (u a))
    (hb : ∀ i, ∃ G : Vel → ℝ, MemLp G 2 volume ∧
      ∀ᶠ a in l, ∀ x, ‖spatialDerivative i (u a) x‖ ≤ G x)
    (hc : ∀ i x, Tendsto (fun a => spatialDerivative i (u a) x) l
      (𝓝 (spatialDerivative i f x))) : XLimit u l f := by
  apply xLimit_of_gradNorm hf h
  unfold gradNorm
  rw [← Finset.sum_const_zero (s := Finset.univ (α := Fin 3))]
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨G, hG, hG'⟩ := hb i
  refine tendsto_real_eLpNorm_zero (by norm_num) (by norm_num)
    (hG.add (hf.2.2 i).norm) (h.mono fun _ ha => ((ha.sub hf).2.2 i).aestronglyMeasurable) ?_ ?_
  · filter_upwards [h, hG'] with a ha ha'
    refine ae_of_all _ fun x => ?_
    rw [spatialDerivative_sub i ha.differentiable hf.differentiable, Pi.sub_apply, Pi.add_apply,
      Real.norm_eq_abs]
    exact (norm_sub_le _ _).trans ((add_le_add_left (ha' x) _).trans (le_abs_self _))
  · refine ae_of_all _ fun x => ?_
    have ht := (hc i x).sub_const (spatialDerivative i f x)
    rw [sub_self] at ht
    refine ht.congr' ?_
    filter_upwards [h] with a ha
    rw [spatialDerivative_sub i ha.differentiable hf.differentiable, Pi.sub_apply]

end BoltzmannBlowup.Fluid
