module

public import BoltzmannBlowup.Fluid.Mild.Contraction

/-!
# The fixed point for the perturbation

Section 5, `eq:datum` and `eq:control`. We solve for L around the regular
background, using a cutoff in the collision source and a weighted
contraction. Smallness of the data makes the cutoff inactive at the
fixed point, as shown in `KernelBounds.iterate`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Fluid.Gain

namespace BoltzmannBlowup.Fluid.Mild

variable {ε T U A B C δ : ℝ} {F G H L : Gas} {bounded : Bool}

/-- Continuity of a free pulse in all variables. -/
theorem free_joint (h : Pulse.Bounds ε T δ bounded H) (S : Set ℝ) :
    Joint S H := by
  have hc := (h.smooth 0).continuous.comp
    (show Continuous (fun p : ℝ × Phase => (freeX ε (-p.1) p.2.1 p.2.2,p.2.2)) by
      unfold freeX
      fun_prop)
  exact hc.continuousOn.congr (fun p _ => h.free _ _ _)

/-- The free pulse is constant on a characteristic. -/
theorem free_line (h : Pulse.Bounds ε T δ bounded H) (t : ℝ) (y v : Vel) :
    H t (freeX ε t y v) v = H 0 y v := by
  rw [h.free, freeX_add, neg_add_cancel, freeX_zero]

/-- Multiplication of a jointly continuous gas by a scalar. -/
theorem Joint.const_mul {S : Set ℝ} (h : Joint S F) (a : ℝ) :
    Joint S (fun t x v => a * F t x v) := ContinuousOn.const_mul h a

/-- Transported integrals are unchanged by truncation inside the weighted ball. -/
theorem Weighted.clip_response (hf : Weighted ε T U B F) {t : ℝ}
    (ht : t ∈ Icc 0 U) (x v : Vel) :
    transportIntegral ε (modified ε (clip ε T B F)) t x v =
      transportIntegral ε (modified ε F) t x v := by
  unfold transportIntegral
  refine setIntegral_congr_fun measurableSet_Icc (fun s hs => ?_)
  have hc := hf.clip_eq (Icc_subset_Icc le_rfl ht.2 hs)
  have hm : Mild.magnitude (clip ε T B F) s = Mild.magnitude F s := by
    ext y z
    simp only [Mild.magnitude, hc]
  simp only [modified, collision, rho, hm, hc]

/-- One regularised transport iteration for the perturbation. -/
private def step (ε T B : ℝ) (G H L : Gas) : Gas :=
  (fun t x v => Real.exp (T / ε ^ 2) * H t x v) +
    (transportIntegral ε (modified ε (clip ε T B (G + L))) -
      transportIntegral ε (modified ε G))

private theorem step_joint (h : KernelBounds ε T U C) (hε : 0 < ε)
    (hB : 0 ≤ B) (hg : Weighted ε T U B G) (hh : Pulse.Bounds ε T δ bounded H)
    (hl : Joint (Icc 0 U) L) : Joint (Icc 0 U) (step ε T B G H L) :=
  ((free_joint hh _).const_mul _).add
    (((h.modified_source hε hB (clip_weighted hB (hg.joint.add hl))).integral_joint ε).sub
      ((h.modified_source hε hB hg).integral_joint ε))

private theorem step_zero (hδ : 0 ≤ δ) (hg : Weighted ε T U B G)
    (hh : Pulse.Bounds ε T δ bounded H) {K : ℝ} (hK : 0 ≤ K) :
    Control U (iterationWeight ε T K) (step ε T B G H 0) (Real.exp (T / ε ^ 2) * δ) := by
  intro t ht x v
  rw [step, add_zero]
  simp only [Pi.add_apply, Pi.sub_apply, hg.clip_response ht, sub_self, add_zero,
    abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hh.nonneg _ _ _), iterationWeight]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hh.value t x v).trans
    (mul_le_mul_of_nonneg_left ((narrow_le_envelope _ _ _ _ _).trans ?_) hδ))
    (Real.exp_pos _).le
  exact le_mul_of_one_le_left (Gain.envelope_pos _ _ _ _ _).le (clock_one (by positivity) _ _)

private theorem step_contract (h : KernelBounds ε T U C) (hε : 0 < ε)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (hg : Weighted ε T U B G)
    (hf : Joint (Icc 0 U) F) (hl : Joint (Icc 0 U) L) {D : ℝ} (hD : 0 ≤ D)
    (hd : Control U (iterationWeight ε T ((ε ^ 2)⁻¹ * (4 * B * C))) (F - L) D) :
    Control U (iterationWeight ε T ((ε ^ 2)⁻¹ * (4 * B * C)))
      (step ε T B G H F - step ε T B G H L) (D / 2) := by
  have he : step ε T B G H F - step ε T B G H L =
      transportIntegral ε (modified ε (clip ε T B (G + F))) -
        transportIntegral ε (modified ε (clip ε T B (G + L))) := by
    unfold step
    abel
  rw [he]
  refine h.response hε hT hB (clip_weighted hB (hg.joint.add hf))
    (clip_weighted hB (hg.joint.add hl)) hD ?_
  intro t ht x v
  refine (clip_lipschitz _ _ _ _ _ _ _ _).trans ?_
  simp only [Pi.add_apply, add_sub_add_left_eq_sub]
  exact hd t ht x v

/-- The amplification constant for the initial norm, independent of the
pulse and the particular regular background within the prescribed bound. -/
def amplification (ε T U B C : ℝ) : ℝ :=
  2 * Real.exp (T / ε ^ 2) * clock T (2 * ((ε ^ 2)⁻¹ * (4 * B * C) * 1)) U

/-- The amplification factor is strictly positive. -/
theorem amplification_pos (ε T U B C : ℝ) : 0 < amplification ε T U B C :=
  mul_pos (mul_pos zero_lt_two (Real.exp_pos _)) (clock_pos _ _ _)

/-- Fixed point in the transported weight with quantitative smallness.
The value F = G + L may still have either sign at this stage. -/
theorem KernelBounds.iterate (h : KernelBounds ε T U C) (hε : 0 < ε)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hA : 0 ≤ A) (hg : Weighted ε T U A G)
    (hδ : 0 ≤ δ) (hs : δ ≤ (amplification ε T U (A + 1) C)⁻¹)
    (hh : Pulse.Bounds ε T δ bounded H) :
    ∃ L : Gas, Weighted ε T U (amplification ε T U (A + 1) C * δ) L ∧
      Weighted ε T U (A + 1) (G + L) ∧
      ∀ t ∈ Icc 0 U, ∀ x v, L t x v = Real.exp (T / ε ^ 2) * H t x v +
        (transportIntegral ε (modified ε (G + L)) t x v -
          transportIntegral ε (modified ε G) t x v) := by
  have hC := h.pos
  let K := (ε ^ 2)⁻¹ * (4 * (A + 1) * C)
  have hK : 0 ≤ K := by unfold K; positivity
  have hB : 0 ≤ A + 1 := by positivity
  have hg' := hg.enlarge (le_add_of_nonneg_right zero_le_one)
  obtain ⟨L,hl,he,hb⟩ := joint_fixed_point (U := U)
    (mul_nonneg (Real.exp_pos (T / ε ^ 2)).le hδ)
    (fun _ _ _ _ => mul_nonneg (clock_pos _ _ _).le (Gain.envelope_pos _ _ _ _ _).le)
    (iterationWeight_joint hU ε T K) (step ε T (A + 1) G H)
    (fun _ => step_joint h hε hB hg' hh) (step_zero hδ hg' hh hK)
    (fun _ _ hf hg _ hD hd => step_contract h hε hT hB hg' hf hg hD hd)
  have hw : Weighted ε T U (amplification ε T U (A + 1) C * δ) L := by
    refine ⟨hl,fun t ht x v => (hb t ht x v).trans ?_⟩
    have hr := clock_mono (show 0 ≤ 2 * (K * 1) by positivity) T ht.2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr
      (Gain.envelope_pos _ _ _ _ _).le) (by positivity)).trans_eq ?_
    unfold amplification K
    ring
  have hc : amplification ε T U (A + 1) C * δ ≤ 1 := by
    have hp := amplification_pos ε T U (A + 1) C
    exact (mul_le_mul_of_nonneg_left hs hp.le).trans_eq (mul_inv_cancel₀ hp.ne')
  have hf := (hg.add hw).enlarge (add_le_add_right hc A)
  refine ⟨L,hw,hf,fun t ht x v => ?_⟩
  simpa only [step, Pi.add_apply, Pi.sub_apply, hf.clip_response ht] using (he t ht x v).symm

end BoltzmannBlowup.Fluid.Mild
