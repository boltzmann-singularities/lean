module

public import BoltzmannBlowup.Fluid.Global.Family
public import BoltzmannBlowup.Fluid.LerayEntropy.Root

/-!
# Strictly positive and arbitrarily small initial entropy

The abstract and part (i) of Theorem 1 (`th:main`). The entropy tends
to zero in every family. The divergent peak moment excludes equality
with the reference gas on the two singular branches, including when
the limiting velocity is zero. The global continuations of Remark 4
retain the small bound for all later times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {ε : ℕ → ℝ} {T : ℝ} {u : Field} {F G : ℕ → Gas}

/-- The unscaled initial entropy vanishes along the preparing sequence. -/
theorem PreparedFamily.entropy_tendsto (h : PreparedFamily ε T u F)
    (hp : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => entropy (F n 0)) atTop (𝓝 0) := by
  have hl := (hε.pow 2).mul h.entropy_limit
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] at hl
  refine hl.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [← mul_assoc,mul_inv_cancel₀ (pow_pos (hp n) 2).ne',one_mul]

/-- A smooth positive datum with the divergent peak moment from §1
has strictly positive entropy whenever that entropy is finite. -/
theorem Heavy.entropy_pos {H : Gas} (h : Heavy H) (hi : Initial H)
    (he : Integrable (fun z : Phase => entropyTerm z.2 (H 0 z.1 z.2))
      (volume.prod volume)) : 0 < entropy (H 0) := by
  have hn : (0 : Phase → ℝ) ≤ᵐ[volume.prod volume]
      fun z => entropyTerm z.2 (H 0 z.1 z.2) :=
    .of_forall fun z => Renormalized.entropy_nonneg z.2 (hi.positive _ _).le
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro hz
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hn he).mp hz.symm
  have ha : Function.uncurry (H 0) =ᵐ[volume.prod volume] fun z : Phase => M z.2 := by
    filter_upwards [hzero] with z h₀
    have hp := (hi.positive z.1 z.2).le
    have hu := (LerayEntropy.sqrt_entropy _ hp).trans_eq h₀
    have hv : Real.sqrt (H 0 z.1 z.2) = sqrtM z.2 := sub_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm hu (sq_nonneg _)))
    exact (Real.sqrt_inj hp (M_pos z.2).le).mp hv
  have heq := Measure.eq_of_ae_eq ha hi.smooth.continuous (continuous_M.comp continuous_snd)
  have hc (x v : Vel) : H 0 x v = M v := congrFun heq (x,v)
  simp [Heavy,peakMoment,hc] at h

/-- The entropy and the scaled cumulative production stay uniformly
small for the entire renormalised evolution. -/
theorem GlobalFamily.uniform_entropy (h : GlobalFamily ε T u F G) (hT : 0 < T)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ t ≥ (0:ℝ), 0 ≤ Fluid.entropy (G n t) ∧
      Fluid.entropy (G n t) + (ε n ^ 2)⁻¹ * (∫ s in Icc 0 t, Moments.dissipation (G n s)) < δ := by
  have hs := h.prepared.entropy_tendsto h.positive h.small
  filter_upwards [hs.eventually_lt_const hδ] with n hn
  intro t ht
  have hm := h.global_solution n t ht
  have hy : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  refine ⟨hm.entropy_slice hy,(hm.entropy_law.inequality _ hy).trans_lt ?_⟩
  rw [h.initial hT]
  exact hn

end BoltzmannBlowup.Fluid
