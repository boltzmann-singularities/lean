module

public import BoltzmannBlowup.Fluid.BalanceLimit.Entropy

/-!
# Uniform entropy comparison for the tests

The weak mass law in Remark 4 (`sec:conclude`) involves transport
derivatives growing linearly in velocity. A scaled Young inequality
absorbs an arbitrarily small multiple of entropy while leaving an
integrable Gaussian tail, uniformly in the cap.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

open Renormalized (normalized tail)

variable {ε η : ℝ} {p q : ℝ → Phase → ℝ} {Γ γ : ℝ → ℝ}

/-- Common property of a test and its transport derivative, also for
a test depending only on time and position. -/
structure Admissible (p : ℝ → Phase → ℝ) : Prop where
  /-- Joint continuity. -/
  cont : Continuous (Function.uncurry p)
  /-- At most linear velocity growth on compact spatial support. -/
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∃ K : Set Vel, IsCompact K ∧ ∀ t z,
    |p t z| ≤ C * bracket z.2 ∧ (z.1 ∉ K → p t z = 0)

/-- A test and its derivative are both admissible. -/
theorem admissible (h : Renormalized.Probe ε p q) : Admissible p ∧ Admissible q := by
  obtain ⟨C,hC,K,hK,hb⟩ := h.bound
  exact ⟨⟨h.continuous,C,hC,K,hK,fun t z =>
    ⟨(hb t z).1.trans (le_mul_of_one_le_right hC (Moments.bracket_one _)),
      fun hz => ((hb t z).2.2 hz).1⟩⟩,
    ⟨h.derivative_cont,C,hC,K,hK,fun t z =>
      ⟨(hb t z).2.1,fun hz => ((hb t z).2.2 hz).2⟩⟩⟩

private theorem velocity_young (v : Vel) {b : ℝ} (hb : 0 ≤ b) (hη : 0 < η) :
    b * bracket v ≤ η * entropyTerm v b + η * Real.exp (η⁻¹ ^ 2) * tail v := by
  have he : bracket v * η⁻¹ ≤ η⁻¹ ^ 2 + bracket v ^ (2:ℝ) / 4 := by
    rw [Real.rpow_two]
    nlinarith only [sq_nonneg (η⁻¹ - bracket v / 2)]
  have h := mul_le_mul_of_nonneg_left (Renormalized.young v hb (bracket v * η⁻¹)) hη.le
  have hq := Real.exp_le_exp.mpr he
  rw [Real.exp_add] at hq
  have hv := M_pos v
  calc
    _ = η * (b * (bracket v * η⁻¹)) := by field_simp
    _ ≤ _ := h.trans (by
      unfold tail
      linarith only [mul_le_mul_of_nonneg_left hq (mul_pos hη hv).le,mul_pos hη hv])

private theorem velocity_majorant {C : ℝ} (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ v b, 0 ≤ b →
      C * ((b + M v) * bracket v) ≤ D * tail v + η * entropyTerm v b := by
  let r := η / (C+1)
  have hr : 0 < r := by unfold r; positivity
  refine ⟨2*C*r*Real.exp (r⁻¹ ^ 2),by positivity,fun v b hb => ?_⟩
  have h₁ := velocity_young v hb hr
  have h₂ := velocity_young v (M_pos v).le hr
  rw [Moments.entropyTerm_M,mul_zero,zero_add] at h₂
  have hc : C*r ≤ η := by
    rw [show C*r = η * (C/(C+1)) by unfold r; ring]
    exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).mpr
      (le_add_of_nonneg_right zero_le_one))
  have hd := mul_le_mul_of_nonneg_right hc (Renormalized.entropy_nonneg v hb)
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hC,hd]

/-- Fixed Gaussian majorant for arbitrary normalised transport terms,
up to a small multiple of the entropy. -/
theorem Admissible.majorant (hp : Admissible p) (hn : Renormalized.Bounded Γ γ)
    (hη : 0 < η) :
    ∃ H : Phase → ℝ, Integrable H (volume.prod volume) ∧ ∀ (F : Gas) t z,
      0 ≤ F t z.1 z.2 →
      |normalized Γ F t z * p t z| ≤ H z + η * density F t z := by
  obtain ⟨B,hB,K,hK,hb⟩ := hp.bound
  obtain ⟨C,hC,hc⟩ := hn.growth
  obtain ⟨D,hD,hd⟩ := velocity_majorant (mul_nonneg hC hB) hη
  have hi : Integrable (K.indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff hK.measurableSet).mpr (continuousOn_const.integrableOn_compact hK)
  refine ⟨fun z => D * (K.indicator (fun _ => (1:ℝ)) z.1 * tail z.2),
    (hi.mul_prod Renormalized.tail_integrable).const_mul D, fun F t z hz => ?_⟩
  dsimp only
  by_cases h : z.1 ∈ K
  · rw [indicator_of_mem h, one_mul, abs_mul]
    have hN := hc z.2 (F t z.1 z.2) hz
    refine (mul_le_mul hN (hb t z).1 (abs_nonneg _) ((abs_nonneg _).trans hN)).trans ?_
    rw [mul_mul_mul_comm]
    exact hd z.2 _ hz
  · rw [indicator_of_notMem h,(hb t z).2 h,mul_zero,abs_zero,zero_mul,mul_zero,zero_add]
    exact mul_nonneg hη.le (Renormalized.entropy_nonneg _ hz)

end BoltzmannBlowup.Fluid.Global.Passage
