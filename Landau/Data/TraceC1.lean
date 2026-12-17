module

public import Landau.Data.FocusTrace

/-!
# Uniform convergence of the physical field and its derivatives

Sections 4.1 and 4.4, Theorem 1 (`theo:main`). We combine the vanishing
of P D at infinity with uniform convergence in the moving coordinates.
The derivative of the shear tends to the identity in operator norm.
The physical transport term is bounded through the same estimates.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau

/-- Vanishing operator norm of the nonidentity part of the phase shear. -/
theorem shearCLM_sub_id_tendsto :
    Tendsto (fun t : ℝ => ‖shearCLM (1 - t) - ContinuousLinearMap.id ℝ Phase‖)
      (𝓝[<] 1) (𝓝 0) := by
  have h₀ : shearCLM 0 = ContinuousLinearMap.id ℝ Phase := by
    apply ContinuousLinearMap.ext
    intro z
    simp
  simpa only [Function.comp_def, h₀, sub_self, norm_zero] using
    (((continuous_shearCLM.tendsto 0).comp remaining_tendsto_zero).sub_const
      (ContinuousLinearMap.id ℝ Phase)).norm

private theorem uniform_comp_shearCLM {G : ℝ → Phase → Phase →L[ℝ] ℝ}
    {F : Phase → Phase →L[ℝ] ℝ} {A : ℝ} (hu : TendstoUniformly G F (𝓝[<] 1))
    (h : ∀ t ∈ Ico (0:ℝ) 1, ∀ q, ‖G t q‖ ≤ A) :
    TendstoUniformly (fun t q => (G t q).comp (shearCLM (1 - t))) F (𝓝[<] 1) := by
  have ht : Tendsto (fun t : ℝ => A * ‖shearCLM (1 - t) - ContinuousLinearMap.id ℝ Phase‖)
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using shearCLM_sub_id_tendsto.const_mul A
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp hu _ (half_pos hδ),
    ht.eventually (gt_mem_nhds (half_pos hδ)), Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)]
    with t h₁ h₂ ht'
  intro q
  refine (dist_triangle _ (G t q) _).trans_lt ((add_lt_add (h₁ q) ?_).trans_eq (add_halves δ))
  rw [dist_comm, dist_eq_norm_sub]
  have he := (G t q).opNorm_comp_le (shearCLM (1 - t) - ContinuousLinearMap.id ℝ Phase)
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id] at he
  exact (he.trans (mul_le_mul_of_nonneg_right (h t ht' q) (norm_nonneg _))).trans_lt h₂

private theorem iterated_one_eq (g : Phase → ℝ) :
    iteratedFDeriv ℝ 1 g =
      (continuousMultilinearCurryFin1 ℝ Phase ℝ).symm ∘ fderiv ℝ g := by
  funext x
  ext m
  simp

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- The moving trace is still bounded by a constant times the full profile. -/
theorem movingTrace_bound (q : Phase) : |movingTrace g q| ≤ C 0 * P q.1 q.2 := by
  refine le_of_tendsto (hg.movingTrace_tendsto.tendsto_at q).abs ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
  simpa only [Bernstein.mixed_zero, Bernstein.wCount_empty, weight, pow_zero, mul_one] using
    hg.norm 0 t ht (n := 0) le_rfl Fin.elim0 q

/-- Positivity persists up to time one. -/
theorem focusTrace_lower (q : Phase) : ε * (P q.1 q.2 / 2) ≤ focusTrace ε g q := by
  refine mul_le_mul_of_nonneg_left (ge_of_tendsto (hg.movingTrace_tendsto.tendsto_at q) ?_)
    hg.pos.le
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t ht
  exact hg.lower t ht q

/-- Strict positivity of the physical trace. -/
theorem focusTrace_pos (q : Phase) : 0 < focusTrace ε g q :=
  (mul_pos hg.pos (half_pos (P_pos _ _))).trans_le (hg.focusTrace_lower q)

/-- The physical endpoint bound in (weighted) absolute value. -/
theorem focusTrace_bound (q : Phase) : |focusTrace ε g q| ≤ ε * C 0 * P q.1 q.2 := by
  rw [focusTrace, abs_mul, abs_of_pos hg.pos, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.movingTrace_bound q) hg.pos.le

/-- The corresponding upper bound before time one. -/
theorem physical_bound {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (q : Phase) :
    |physical ε g t q.1 q.2| ≤ ε * C 0 * P (q.1 + (1 - t) • q.2) q.2 := by
  rw [physical, abs_mul, abs_of_pos hg.pos, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hg.pos.le
  simpa only [Bernstein.mixed_zero, Bernstein.wCount_empty, weight, pow_zero, mul_one] using
    hg.norm 0 t ht (n := 0) le_rfl Fin.elim0 (q.1 + (1 - t) • q.2, q.2)

/-- Fréchet derivative of f in both physical variables. -/
theorem fderiv_physical {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (q : Phase) :
    fderiv ℝ (fun p : Phase => physical ε g t p.1 p.2) q =
      ε • (fderiv ℝ (g t) (shearCLM (1 - t) q)).comp (shearCLM (1 - t)) :=
  ((((hg.smooth t ht).differentiable (by simp) _).hasFDerivAt.comp q
    (shearCLM (1 - t)).hasFDerivAt).const_mul ε).fderiv

/-- Uniform limit of the physical density in phase space. -/
theorem focusTrace_tendsto :
    TendstoUniformly (fun t (q : Phase) => physical ε g t q.1 q.2) (focusTrace ε g) (𝓝[<] 1) := by
  have h (q : Phase) : ‖movingTrace g q‖ ≤ mixedConst C 0 * (P q.1 q.2 * D (bracket q.2)) := by
    rw [Real.norm_eq_abs]
    exact hg.mixedTrace_bound (n := 0) Fin.elim0 (by simp) q
  exact (uniformContinuous_const_smul ε).comp_tendstoUniformly
    (tendstoUniformly_under_shear hg.movingTrace_tendsto hg.movingTrace_c1.continuous
      (mixedConst_pos hg _).le h)

/-- Uniform convergence of the derivative, including the shear's linear part. -/
theorem fderiv_focusTrace_tendsto :
    TendstoUniformly (fun t => fderiv ℝ (fun q : Phase => physical ε g t q.1 q.2))
      (fderiv ℝ (focusTrace ε g)) (𝓝[<] 1) := by
  have hC := mul_pos (by norm_num : (0:ℝ) < 6) (mixedConst_pos hg 1)
  have hu := tendstoUniformly_under_shear hg.fderiv_movingTrace_tendsto
    (hg.movingTrace_c1.continuous_fderiv one_ne_zero) hC.le hg.fderiv_movingTrace_bound
  have h' := uniform_comp_shearCLM hu (A := 6 * mixedConst C 1) fun _ ht q =>
    (hg.fderiv_g_bound ht _).trans (mul_le_of_le_one_right hC.le (P_mul_D_le_one _ _))
  replace h' := (uniformContinuous_const_smul (X := Phase →L[ℝ] ℝ) ε).comp_tendstoUniformly h'
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h' δ hδ,
    Ico_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with t h ht
  intro q
  rw [hg.fderiv_physical ht, hg.fderiv_focusTrace]
  exact h q

/-- All the Cᵦ¹ clauses in Theorem 1, expressed with iterated derivatives. -/
theorem focusTrace_uniform (j : ℕ) (hj : j ≤ 1) :
    (∃ A : ℝ, ∀ q, ‖iteratedFDeriv ℝ j (focusTrace ε g) q‖ ≤ A) ∧
    TendstoUniformly (fun t => iteratedFDeriv ℝ j (fun p : Phase => physical ε g t p.1 p.2))
      (iteratedFDeriv ℝ j (focusTrace ε g)) (𝓝[<] 1) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · constructor
    · refine ⟨ε * C 0, fun q => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact (hg.focusTrace_bound q).trans
        (mul_le_of_le_one_right (mul_pos hg.pos (hg.const_pos _)).le
          ((P_le_B _ _).trans (B_le_one (one_le_bracket _))))
    · simp only [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ Phase ℝ).symm.isometry.uniformContinuous.comp_tendstoUniformly
        hg.focusTrace_tendsto
  · constructor
    · refine ⟨ε * (6 * mixedConst C 1), fun q => ?_⟩
      rw [norm_iteratedFDeriv_one, hg.fderiv_focusTrace, norm_smul, Real.norm_eq_abs,
        abs_of_pos hg.pos]
      exact mul_le_mul_of_nonneg_left ((hg.fderiv_movingTrace_bound q).trans
        (mul_le_of_le_one_right (mul_pos (by norm_num) (mixedConst_pos hg 1)).le
          (P_mul_D_le_one _ _))) hg.pos.le
    · simp only [iterated_one_eq]
      exact (continuousMultilinearCurryFin1 ℝ Phase ℝ).symm.isometry.uniformContinuous.comp_tendstoUniformly
        hg.fderiv_focusTrace_tendsto

/-- The spatial transport term is bounded by a constant times the amplitude,
uniformly up to the focus. -/
theorem transport_le {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (x v : Vel) :
    |fderiv ℝ (fun y => physical ε g t y v) x v| ≤ 6 * mixedConst C 1 * ε := by
  have h : HasFDerivAt (fun y : Vel => (y, v)) (ContinuousLinearMap.inl ℝ Vel Vel) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have hs := ((hg.smooth_physical ht).differentiable (by simp) (x, v)).hasFDerivAt
  change |fderiv ℝ ((fun q : Phase => physical ε g t q.1 q.2) ∘ (fun y => (y, v))) x v| ≤ _
  rw [(hs.comp x h).fderiv, hg.fderiv_physical ht]
  let q := shearCLM (1 - t) (x,v)
  have he : shearCLM (1 - t) (ContinuousLinearMap.inl ℝ Vel Vel v) = (v,0) := by simp
  simp only [ContinuousLinearMap.comp_apply, smul_apply, he, smul_eq_mul,
    abs_mul, abs_of_pos hg.pos, ← Real.norm_eq_abs]
  have h₁ := (fderiv ℝ (g t) q).le_opNorm (v,0)
  have h₂ := mul_le_mul_of_nonneg_right (hg.fderiv_g_bound ht q) (norm_nonneg (v,(0:Vel)))
  have h₃ := mul_le_mul_of_nonneg_left (norm_mul_P_mul_D_le_one q.1 q.2)
    (mul_pos (by norm_num : (0:ℝ) < 6) (mixedConst_pos hg 1)).le
  rw [mul_comm _ ε]
  refine mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans ?_)) hg.pos.le
  rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
  change _ * ‖q.2‖ ≤ _
  linarith only [h₃]

end Controlled
end Landau
