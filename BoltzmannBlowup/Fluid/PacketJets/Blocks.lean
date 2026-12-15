module

public import BoltzmannBlowup.Fluid.PacketJets.Local

/-!
# Mixed derivatives from the two blocks of parameters

For (3.2), `eq:liftdecay`, express the affine parameter space in Euclidean
coordinates. Every frequency is detected either by varying the joint
linear map alone or by varying only translations. The local Fourier
bound then gives `block_bound` with a fixed loss in derivative order
and with linear dependence on the common bound.
-/

@[expose] public section
noncomputable section

open Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.PacketJets

private abbrev Coordinates := EuclideanSpace ℝ (Fin (Module.finrank ℝ Param))

private theorem coordinate_direction (ξ : Coordinates) :
    ∃ v : Coordinates, ‖v‖ ≤ 1 ∧ ⟪ξ,v⟫ = ‖ξ‖ := by
  by_cases hξ : ξ = 0
  · exact ⟨0,by simp,by simp [hξ]⟩
  have hn := norm_ne_zero_iff.mpr hξ
  refine ⟨‖ξ‖⁻¹ • ξ,?_,?_⟩
  · rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hn]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hn]

private theorem either_direction (e : Coordinates ≃L[ℝ] Param) {D : ℝ}
    (hD : 1 ≤ D) (he : ∀ x, ‖e x‖ ≤ D * ‖x‖) (ξ : Coordinates) :
    ∃ w : Coordinates, ‖w‖ ≤ 1 + ‖e.symm.toContinuousLinearMap‖ * D ∧
      ‖ξ‖ ≤ 2 * |⟪ξ,w⟫| ∧ ‖e w‖ ≤ D ∧ ((e w).1 = 0 ∨ (e w).2 = 0) := by
  obtain ⟨v,hv,hξ⟩ := coordinate_direction ξ
  have hv' := (he v).trans (mul_le_of_le_one_right (zero_le_one.trans hD) hv)
  let u := e.symm ((e v).1,0)
  let w := e.symm (0,(e v).2)
  have hu : e u = ((e v).1,0) := e.apply_symm_apply _
  have hw : e w = (0,(e v).2) := e.apply_symm_apply _
  have h₁ : ‖e u‖ ≤ D := by
    rw [hu,Prod.norm_def]
    exact max_le ((norm_fst_le (e v)).trans hv') (by simpa using zero_le_one.trans hD)
  have h₂ : ‖e w‖ ≤ D := by
    rw [hw,Prod.norm_def]
    exact max_le (by simpa using zero_le_one.trans hD) ((norm_snd_le (e v)).trans hv')
  have hi (x : Coordinates) (hx : ‖e x‖ ≤ D) :
      ‖x‖ ≤ 1 + ‖e.symm.toContinuousLinearMap‖ * D := by
    have h := (e.symm.toContinuousLinearMap.le_opNorm (e x)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    simpa using h.trans (le_add_of_nonneg_left zero_le_one)
  by_cases h : ‖ξ‖ ≤ 2 * |⟪ξ,u⟫|
  · exact ⟨u,hi u h₁,h,h₁,.inr (by rw [hu])⟩
  refine ⟨w,hi w h₂,?_,h₂,.inl (by rw [hw])⟩
  have ha : u + w = v := by
    apply e.injective
    apply Prod.ext <;> simp [hu,hw]
  rw [← ha,inner_add_right] at hξ
  linarith only [hξ,h,le_abs_self ⟪ξ,w⟫,le_abs_self ⟪ξ,u⟫]

/-- Bounds on both blocks separately on a neighbourhood control all
mixed derivatives at the origin. Only finitely many orders are used. -/
theorem block_bound (m : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ f : Param → ℝ, ContDiff ℝ ∞ f → ∀ B : ℝ, 0 ≤ B →
      (∀ q : Param, ‖q‖ ≤ 1/2 → ∀ M : LinearPart, ‖M‖ ≤ D →
        Through (fun t : ℝ => f (q + t • ((M,0) : Param))) 0
          (m+(Module.finrank ℝ Param+1)) B) →
      (∀ q : Param, ‖q‖ ≤ 1/2 → ∀ a : Phase, ‖a‖ ≤ D →
        Through (fun t : ℝ => f (q + t • ((0,a) : Param))) 0
          (m+(Module.finrank ℝ Param+1)) B) →
      ‖iteratedFDeriv ℝ m f 0‖ ≤ C * B := by
  obtain ⟨e⟩ : Nonempty (Coordinates ≃L[ℝ] Param) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq finrank_euclideanSpace_fin
  let D := 1 + ‖e.toContinuousLinearMap‖
  have hD : 1 ≤ D := le_add_of_nonneg_right (norm_nonneg e.toContinuousLinearMap)
  have hp : 0 < D := zero_lt_one.trans_le hD
  have he (x : Coordinates) : ‖e x‖ ≤ D * ‖x‖ :=
    (e.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  let R := (1/2) / D
  have hR : 0 < R := by unfold R; positivity
  have hM : 1 ≤ 1 + ‖e.symm.toContinuousLinearMap‖ * D := le_add_of_nonneg_right (by positivity)
  obtain ⟨C,hC,hc⟩ := local_bound Coordinates hR hM m
  refine ⟨D,hD,C*(1+‖e.symm.toContinuousLinearMap‖^m),by positivity,fun f hf B hB h₁ h₂ => ?_⟩
  let g := f ∘ e
  have hg : ContDiff ℝ ∞ g := hf.comp e.contDiff
  have hb : ‖iteratedFDeriv ℝ m g 0‖ ≤ C * B := by
    refine hc g hg B hB fun ξ => ?_
    obtain ⟨w,hw,hξ,hw',h⟩ := either_direction e hD he ξ
    refine ⟨w,hw,hξ,fun x hx => ?_⟩
    have hx' : ‖e x‖ ≤ 1/2 := (he x).trans (by
      rw [mul_comm]
      exact (le_div_iff₀ hp).mp hx)
    have hl : line g x w = fun t : ℝ => f (e x + t • e w) := by
      funext t
      simp [line,g]
    rw [hl,show Module.finrank ℝ Coordinates = Module.finrank ℝ Param from
      finrank_euclideanSpace_fin]
    rcases h with h|h
    · rw [show e w = (0,(e w).2) from Prod.ext h rfl]
      exact h₂ _ hx' _ ((norm_snd_le _).trans hw')
    · rw [show e w = ((e w).1,0) from Prod.ext rfl h]
      exact h₁ _ hx' _ ((norm_fst_le _).trans hw')
  have hl := Pulse.jet_linear hg e.symm.toContinuousLinearMap 0 m
  have hu : (fun q => g (e.symm.toContinuousLinearMap q)) = f := by
    funext q
    simp [g]
  rw [hu,map_zero] at hl
  rw [mul_right_comm C]
  exact hl.trans (mul_le_mul hb (le_add_of_nonneg_left zero_le_one) (by positivity)
    (mul_nonneg hC.le hB))

end BoltzmannBlowup.Fluid.PacketJets
