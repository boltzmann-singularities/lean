module

public import BoltzmannBlowup.Fluid.LerayEntropy.Unscaled

/-!
# The focal singularities in physical units

In the change of units after `eq:BE`, the two mechanisms of
`th:main` (iv), proved in `sec:conclude`, still give singularities
at the rescaled terminal time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

variable {ε T : ℝ} {F : Gas}

/-- The unscaled density is obtained by composition with the dilation. -/
theorem rho_toUnit (ε : ℝ) (F : Gas) (t : ℝ) (x : Vel) :
    rho (toUnit ε F) t x = rho F (ε^2 * t) (ε • x) := rfl

/-- The unscaled current includes the change in the velocity normalization. -/
theorem current_toUnit (he : 0 < ε) (F : Gas) (t : ℝ) (x : Vel) :
    current 1 (toUnit ε F) t x = ε • current ε F (ε^2 * t) (ε • x) := by
  simp only [current,inv_one,one_smul,smul_smul,mul_inv_cancel₀ he.ne']
  rfl

/-- Both divergent limits of the concentrating branch persist after rescaling. -/
theorem Concentrates.unscaled (hf : Concentrates T F) (he : 0 < ε) :
    Concentrates (T / ε^2) (toUnit ε F) := by
  have hd := pow_pos he 2
  have ht : Tendsto (fun t => ε^2 * t) (𝓝[<] (T / ε^2)) (𝓝[<] T) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hx : Tendsto (fun t => t) (𝓝[<] (T / ε^2)) (𝓝 (T / ε^2)) :=
        tendsto_id.mono_right nhdsWithin_le_nhds
      have h₁ := hx.const_mul (ε^2)
      rwa [show ε^2 * (T / ε^2) = T by field_simp] at h₁
    · filter_upwards [self_mem_nhdsWithin] with t h
      exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hd).mp h)
  constructor
  · simpa only [rho_toUnit,smul_zero,Function.comp_def] using hf.1.comp ht
  · refine ((hf.2.comp ht).const_mul_atBot hd).congr (fun t => ?_)
    simp only [Function.comp_apply,toUnit,smul_zero]
    exact (deriv_comp_mul_left (ε^2) (fun s => F s 0 0) t).symm

/-- Every order of unbounded spatial derivative detected along the axis
remains unbounded on each rescaled neighborhood. -/
theorem AxisUnbounded.unscaled {m : ℕ} (ha : AxisUnbounded m T F)
    (hf : ClassicalSolution ε T F) (he : 0 < ε) :
    AxisUnbounded m (T / ε^2) (toUnit ε F) := by
  intro η hη M
  have hd := pow_pos he 2
  have hk := pow_pos he m
  obtain ⟨t,ht,ht₀,r,hr,hs⟩ := ha (min (η * ε^2) (η * ε)) (by positivity) (M / ε^m)
  have hδ := lt_of_lt_of_le hr (min_le_right _ _)
  have hμ := min_le_left (η * ε^2) (η * ε)
  have h₁ : T / ε^2 - η < t / ε^2 := by
    rw [lt_div_iff₀ hd,sub_mul,div_mul_cancel₀ _ hd.ne']
    linarith only [hμ,ht.1]
  refine ⟨t / ε^2,⟨h₁,div_lt_div_of_pos_right ht.2 hd⟩,div_pos ht₀ hd,r / ε,?_,?_⟩
  · rw [abs_div,abs_of_pos he]
    exact (div_lt_iff₀ he).mpr hδ
  · have hc : ContDiff ℝ m (fun s : ℝ => F t (s • axis 0) 0) :=
      ((hf.smooth t ⟨ht₀.le,ht.2⟩).of_le (by simp)).comp
        (f := fun s : ℝ => (s • axis 0,(0:Vel))) (by fun_prop)
    have h₀ := congrFun (iteratedDeriv_comp_const_mul hc ε) (r / ε)
    simp only [toUnit,mul_div_cancel₀ _ hd.ne',smul_smul]
    rw [h₀,mul_div_cancel₀ _ he.ne',abs_mul,abs_of_pos hk,mul_comm]
    exact (div_lt_iff₀ hk).mp hs

/-- For the bounded-density branch the singularity cannot disappear
under the change of units. -/
theorem BoundedDensity.unscaled {u : Field} (hb : BoundedDensity ε T u F)
    (hf : ClassicalSolution ε T F) (he : 0 < ε) :
    (∃ C : ℝ, ∀ t ∈ Ico 0 (T / ε^2), ∀ x, rho (toUnit ε F) t x ≤ C) ∧
      AxisUnbounded 3 (T / ε^2) (toUnit ε F) := by
  obtain ⟨C,hC⟩ := hb.bound
  refine ⟨⟨C,fun t ht x => hC _ ?_ (ε • x)⟩,hb.third.unscaled hf he⟩
  exact ⟨mul_nonneg (sq_nonneg ε) ht.1,(mul_comm _ _).trans_lt
    ((lt_div_iff₀ (pow_pos he 2)).mp ht.2)⟩

/-- At a sequence of arbitrarily late times the unscaled equation admits
all three scenarios from Theorem 1, with the same terminal times for each. -/
theorem FluidConclusion.unscaled {u w : Field} (h : FluidConclusion T u w) (hT : 0 < T) :
    ∃ U : ℕ → ℝ, (∀ n, 0 < U n) ∧ StrictMono U ∧ Tendsto U atTop atTop ∧
      (∀ b : Bool, ∃ H : ℕ → Gas, ∀ n, Initial (H n) ∧ ClassicalSolution 1 (U n) (H n) ∧
        if b then (∃ C : ℝ, ∀ t ∈ Ico 0 (U n), ∀ x, rho (H n) t x ≤ C) ∧
          AxisUnbounded 3 (U n) (H n) else Concentrates (U n) (H n)) ∧
      ∃ K : ℕ → Gas, ∀ n, Initial (K n) ∧ SmoothThrough 1 (U n) (K n) := by
  obtain ⟨e,he,hm,hl,hf,G,hg,hs⟩ := h
  have ht : Tendsto (fun n => e n ^ 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hl.pow 2,
      .of_forall (fun n => pow_pos (he n) 2)⟩
  refine ⟨fun n => T / e n ^ 2,fun n => div_pos hT (pow_pos (he n) 2),?_,?_,
    fun b => ?_,fun n => toUnit (e n) (G n),fun n =>
      ⟨(hg.initial n).unscaled _,(hs n).unscaled (he n)⟩⟩
  · intro i j hij
    exact div_lt_div_of_pos_left hT (pow_pos (he j) 2)
      (pow_lt_pow_left₀ (hm hij) (he j).le (by decide))
  · simpa only [div_eq_mul_inv,Function.comp_def] using
      (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop hT
  · obtain ⟨P,hp,ha⟩ := hf b
    refine ⟨fun n => toUnit (e n) (P n),fun n => ⟨(hp.initial n).unscaled _,
      (hp.solution n).unscaled (he n),?_⟩⟩
    cases b
    · exact Concentrates.unscaled (ha n).2.2 (he n)
    · exact BoundedDensity.unscaled (ha n).2.2 (hp.solution n) (he n)

end BoltzmannBlowup.Fluid
