module

public import Landau.Sobolev.Bounded
public import Landau.Data.Trace
public import Landau.Hydro.Scale

/-!
# Continuous Cᵦ² trajectory and Cᵦ¹ extension to the focus

The estimate of §4.1 of Theorem 1 gives more than boundedness of each
derivative through order two. On compact time slabs before focusing,
the common majorant of all these derivatives goes to zero at phase
infinity, even after the time-dependent shear. Compactness thus upgrades
joint continuity to continuity in the uniform norm. The Cᵦ¹ convergence
of §4.4 supplies the endpoint value of a continuous first-jet curve.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace Landau

/-- The top majorant in §4.1 has spatial decay uniform in velocity. -/
theorem norm_mul_P_mul_D_sq_le_one (y v : Vel) :
    ‖y‖ * (P y v * D (bracket v) ^ 2) ≤ 1 := by
  have he : ‖y‖ * Real.exp (1 - bracket y) ≤ 1 := by
    rw [← neg_sub, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (norm_le_bracket _).trans
      ((sub_add_cancel (bracket y) 1).symm.le.trans (Real.add_one_le_exp _))
  have hp := Phi_le_one (D (bracket v) • y)
  have hb := mul_nonneg (B_pos (bracket_pos v)).le (sq_nonneg (D (bracket v)))
  calc
    _ = ‖y‖ * Real.exp (1 - bracket y) *
        (B (bracket v) * D (bracket v) ^ 2 * Phi (D (bracket v) • y)) := by
      unfold P
      ring
    _ ≤ 1 := (mul_le_of_le_one_right (by positivity)
      ((mul_le_of_le_one_right hb hp).trans (B_mul_D_sq_le_one (bracket_pos v)))).trans he

/-- The majorant for derivatives through order two becomes small far from
the origin, uniformly in all shears of size at most one. -/
theorem PD2_vanishes_under_shear {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ s : ℝ, |s| ≤ 1 → ∀ z : Phase, R < ‖z‖ →
      P (z.1 + s • z.2) z.2 * D (bracket z.2) ^ 2 < δ := by
  have hl : Tendsto (fun r => 1 / L r ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_L)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hl.eventually (gt_mem_nhds hδ))
  let R := max (1 / δ) M
  refine ⟨2 * R, fun s hs z hz => ?_⟩
  have hinv := norm_shearCLM_apply_le (-s) (shearCLM s z)
  rw [show shearCLM (-s) (shearCLM s z) = z by simp [neg_smul], abs_neg] at hinv
  have hR : R < ‖shearCLM s z‖ := by
    refine lt_of_mul_lt_mul_left (hz.trans_le (hinv.trans ?_)) (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (norm_nonneg _)
  rw [shearCLM_apply, Prod.norm_def] at hR
  rcases lt_max_iff.mp hR with hy | hv
  · have hy' := (div_lt_iff₀ hδ).mp ((le_max_left _ _).trans_lt hy)
    exact lt_of_mul_lt_mul_left
      ((norm_mul_P_mul_D_sq_le_one _ _).trans_lt hy') (norm_nonneg _)
  · have h := hM (bracket z.2) (((le_max_right _ _).trans hv.le).trans (norm_le_bracket _))
    refine (mul_le_mul_of_nonneg_right (P_le_B _ _) (sq_nonneg _)).trans_lt ?_
    rwa [B_mul_D_sq (bracket_pos _)]

/-- Joint continuity on a slab and uniform decay at phase infinity yield
uniform convergence in phase as time varies within the slab. -/
theorem tendstoUniformly_of_slab_decay {E : Type*} [NormedAddCommGroup E]
    {H : ℝ → Phase → E} {T t : ℝ} {ι : Type*} {l : Filter ι} {τ : ι → ℝ}
    (hc : ContinuousOn (fun p : ℝ × Phase => H p.1 p.2) (Icc 0 T ×ˢ univ))
    (hd : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, ∀ u ∈ Icc (0:ℝ) T, ∀ z : Phase, R < ‖z‖ → ‖H u z‖ < δ)
    (ht : t ∈ Icc (0:ℝ) T) (hτ : Tendsto τ l (𝓝 t))
    (he : ∀ᶠ i in l, τ i ∈ Icc (0:ℝ) T) :
    TendstoUniformly (fun i => H (τ i)) (H t) l := by
  refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
  obtain ⟨R,hR⟩ := hd _ (half_pos hδ)
  have hk := (isCompact_Icc (a := (0:ℝ)) (b := T)).prod (isCompact_closedBall (0:Phase) R)
  have hu := hk.uniformContinuousOn_of_continuous
    (hc.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  filter_upwards [he, Metric.tendsto_nhds.mp hτ ρ hρ] with i hi hi'
  intro z
  rcases le_or_gt ‖z‖ R with hz | hz
  · have hz' : z ∈ Metric.closedBall (0:Phase) R := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    refine h (t,z) ⟨ht,hz'⟩ (τ i,z) ⟨hi,hz'⟩ ?_
    rw [Prod.dist_eq, dist_self, dist_comm]
    exact max_lt hi' hρ
  · exact (dist_le_norm_add_norm _ _).trans_lt
      ((add_lt_add (hR _ ht z hz) (hR _ hi z hz)).trans_eq (add_halves δ))

namespace Controlled

variable {ε : ℝ} {C : ℕ → ℝ} {g : ℝ → Phase → ℝ} (hg : Controlled ε C g)
include hg

/-- Time continuity in the uniform norm through order two at every
pre-focusing time, including one-sided continuity at the initial time. -/
theorem physical_uniform {ι : Type*} {l : Filter ι} {τ : ι → ℝ} {t : ℝ}
    (ht : t ∈ Ico (0:ℝ) 1) (hτ : Tendsto τ l (𝓝 t)) (hτ₀ : ∀ᶠ i in l, 0 ≤ τ i)
    (j : ℕ) (hj : j ≤ 2) :
    TendstoUniformly
      (fun i => iteratedFDeriv ℝ j (fun z : Phase => physical ε g (τ i) z.1 z.2))
      (iteratedFDeriv ℝ j (fun z : Phase => physical ε g t z.1 z.2)) l := by
  obtain ⟨T,htT,hT1⟩ := exists_between ht.2
  have hT : T ∈ Ico (0:ℝ) 1 := ⟨ht.1.trans htT.le, hT1⟩
  have he : ∀ᶠ i in l, τ i ∈ Icc (0:ℝ) T := by
    filter_upwards [hτ₀, hτ.eventually (gt_mem_nhds htT)] with i hi hi'
    exact ⟨hi,hi'.le⟩
  refine tendstoUniformly_of_slab_decay
    (H := fun r => iteratedFDeriv ℝ j (fun z : Phase => physical ε g r z.1 z.2))
    (hg.joint_physical hT j) ?_ ⟨ht.1,htT.le⟩ hτ he
  obtain ⟨A,hA,h⟩ := hg.physical_derivative_bound hT 2
  intro δ hδ
  have ha : 0 < A + 1 := by positivity
  obtain ⟨R,hR⟩ := PD2_vanishes_under_shear (div_pos hδ ha)
  refine ⟨R, fun u hu z hz => (h u hu j hj z).trans_lt ?_⟩
  have hs : |1 - u| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hu.2.trans hT1.le))]
    exact sub_le_self _ hu.1
  have hq := (lt_div_iff₀ ha).mp (hR (1-u) hs z hz)
  rw [mul_comm] at hq
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (P_pos _ _).le (sq_nonneg _))).trans_lt hq

/-- The physical solution is a continuous Cᵦ² trajectory on [0,1). -/
theorem continuous_bounded :
    ∃ J : Ico (0:ℝ) 1 → CbJet 2, Continuous J ∧
      ∀ t : Ico (0:ℝ) 1, RealisesJet (fun z : Phase => physical ε g t z.1 z.2) (J t) := by
  choose J hJ using fun t : Ico (0:ℝ) 1 => hg.phaseRegularity.bounded le_rfl t.2
  refine ⟨J, continuous_iff_continuousAt.mpr fun t => ?_, hJ⟩
  exact ((hJ t).tendsto_iff (G := fun r : Ico (0:ℝ) 1 =>
    fun z : Phase => physical ε g r z.1 z.2) (.of_forall hJ)).mpr
      (hg.physical_uniform t.2 continuous_subtype_val.continuousAt (.of_forall fun r => r.2.1))

/-- A continuous Cᵦ¹ extension to [0,1], with endpoint exactly the trace
constructed by integrating the improved first derivative bound in §4.4. -/
theorem continuous_extension :
    ∃ J : Icc (0:ℝ) 1 → CbJet 1, Continuous J ∧
      (∀ t : Icc (0:ℝ) 1, (t : ℝ) < 1 →
        RealisesJet (fun z : Phase => physical ε g t z.1 z.2) (J t)) ∧
      RealisesJet (focusTrace ε g) (J ⟨1,zero_le_one,le_rfl⟩) := by
  let F (r : Icc (0:ℝ) 1) : Phase → ℝ :=
    if (r:ℝ) < 1 then fun z : Phase => physical ε g r z.1 z.2 else focusTrace ε g
  have hx (r : Icc (0:ℝ) 1) : ∃ u : CbJet 1, RealisesJet (F r) u := by
    unfold F
    split
    · next hr => exact hg.phaseRegularity.bounded (by decide) ⟨r.2.1,hr⟩
    · exact hg.trace.bounded
  choose J hJ using hx
  refine ⟨J, continuous_iff_continuousAt.mpr fun t => ?_, fun t ht => ?_, ?_⟩
  · refine ((hJ t).tendsto_iff (G := F) (.of_forall hJ)).mpr fun j hj => ?_
    have hτ : Tendsto (fun r : Icc (0:ℝ) 1 => (r:ℝ)) (𝓝 t) (𝓝 (t:ℝ)) :=
      continuous_subtype_val.continuousAt
    refine Metric.tendstoUniformly_iff.mpr fun δ hδ => ?_
    rcases t.2.2.lt_or_eq with ht | ht
    · have hu := hg.physical_uniform ⟨t.2.1,ht⟩ hτ
        (.of_forall fun r => r.2.1) j (hj.trans (by decide))
      filter_upwards [hτ.eventually (gt_mem_nhds ht),
        Metric.tendstoUniformly_iff.mp hu δ hδ] with r hr h
      simpa only [F, ite_eq_left ht, ite_eq_left hr] using h
    · have hu := (hg.focusTrace_uniform j hj).2
      have he := eventually_nhdsWithin_iff.mp (Metric.tendstoUniformly_iff.mp hu δ hδ)
      rw [ht] at hτ
      filter_upwards [hτ.eventually he] with r hr
      by_cases hr' : (r:ℝ) < 1
      · simpa only [F, ite_eq_right (not_lt.mpr ht.ge), ite_eq_left hr'] using hr hr'
      · simp only [F, ite_eq_right (not_lt.mpr ht.ge), ite_eq_right hr', dist_self, hδ, implies_true]
  · simpa only [F, ite_eq_left ht] using hJ t
  · simpa only [F, ite_eq_right (lt_irrefl (1:ℝ))] using hJ ⟨1,zero_le_one,le_rfl⟩

end Controlled
end Landau
