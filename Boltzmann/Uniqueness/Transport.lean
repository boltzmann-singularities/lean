module

public import Boltzmann.Uniqueness.Source
public import Boltzmann.Angular.Spread
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Transport of a signed difference in §6

The sign chosen at a contact is kept fixed along its backward
characteristic. The noncutoff argument compares derivatives there.
For the cutoff law, an integrable majorant for the derivative
controls the increment even when the interval crosses time one.

Section 6 (`sec:consequences`). See `Uniqueness.LineBound` and `Uniqueness.signed_increment`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set MeasureTheory Filter Topology

variable {a b T t γ p q η K ε M ι : ℝ} {μ : Measure ℝ} {N : Bool}
    {d : Vel → Vel → ℝ} {f g : Gas} {y v : Vel}

/-- A variable upper bound for increments in the presence of the single
exceptional time. Integrability of the derivative itself is unnecessary. -/
theorem sub_le_integral_across_one {h h' F : ℝ → ℝ} (hab : a ≤ b)
    (hc : ContinuousOn h (Icc a b))
    (hd : ∀ u ∈ Ioo a b, u ≠ 1 → HasDerivAt h (h' u) u)
    (hi : IntegrableOn F (Icc a b)) (hb : ∀ u ∈ Ioo a b, u ≠ 1 → h' u ≤ F u) :
    h b - h a ≤ ∫ u in a..b, F u := by
  have step (l r : ℝ) (hl : a ≤ l) (hr : r ≤ b) (hlr : l ≤ r)
      (ho : ∀ u ∈ Ioo l r, u ≠ 1) : h r - h l ≤ ∫ u in l..r, F u :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := h') hlr
      (hc.mono (Icc_subset_Icc hl hr))
      (fun u hu => (hd u (Ioo_subset_Ioo hl hr hu) (ho u hu)).hasDerivWithinAt)
      (hi.mono_set (Icc_subset_Icc hl hr))
      (fun u hu => hb u (Ioo_subset_Ioo hl hr hu) (ho u hu))
  by_cases h1 : (1 : ℝ) ∈ Ioo a b
  · have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le h1.1.le).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl h1.2.le))
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le h1.2.le).mpr
      (hi.mono_set (Icc_subset_Icc h1.1.le le_rfl))
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
    linarith only [step a 1 le_rfl h1.2.le h1.1.le (fun _ hu => hu.2.ne),
      step 1 b h1.1.le le_rfl h1.2.le (fun _ hu => hu.1.ne')]
  · exact step a b le_rfl le_rfl hab fun u hu => by rintro rfl; exact h1 hu

/-- Interior characteristic derivative in coordinates based at time zero. -/
theorem line_derivative (ht : t ∈ Ioo (0 : ℝ) T)
    (hf : ClassicalAt γ μ f T t (y + t • v) v) :
    HasDerivAt (fun u => f u (y + u • v) v) (source γ μ f t (y + t • v) v) t := by
  apply (hf.transport.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq
  exact Eventually.of_forall fun u => by dsimp only; rw [add_assoc, ← add_smul, add_sub_cancel]

/-- Evolution of the difference multiplied by a fixed real sign. -/
theorem signed_derivative (hT : T ≤ 2) (hf : Solves γ μ d f)
    (hg : Competitor p γ μ N d T g) (ht : t ∈ Ioo (0 : ℝ) T)
    (ht' : t ≠ 1) (ι : ℝ) (y v : Vel) :
    HasDerivAt (fun u => ι * (g - f) u (y + u • v) v)
      (ι * (source γ μ g t (y + t • v) v - source γ μ f t (y + t • v) v)) t := by
  have ht₂ : t ∈ Ioo (0 : ℝ) 2 := ⟨ht.1, ht.2.trans_le hT⟩
  exact ((line_derivative ht (hg.classical t ht ht' _ _)).sub
    (line_derivative ht₂ (hf.classical t (Ioo_subset_Icc_self ht₂) ht' _ _))).const_mul ι

/-- The derivative of the unsquared comparison barrier along a free line. -/
theorem barrier_derivative (ht : t ≠ 1) (q η M K ε : ℝ) (y v : Vel) :
    HasDerivAt (fun u => barrier q η M K ε u (y + u • v) v)
      (K * ε * deriv (fun u => phi η u (y + u • v) v) t *
        barrier q η M K ε t (y + t • v) v) t := by
  have hp := (hasDerivAt_phi ht η y v).differentiableAt.hasDerivAt
  have hb := ((hp.const_mul (K * ε)).exp).const_mul (M * ε * W q 0 y v)
  simp only [barrier, W_on_characteristic]
  convert! hb using 1
  ring

/-- At a contact the transport derivative of the signed difference is at
least the transport derivative of the barrier. -/
theorem Contact.derivative_le
    (hc : Contact (g - f) q η K ε T M t (y + t • v) v ι)
    (hT : T ≤ 2) (hf : Solves γ μ d f) (hg : Competitor p γ μ N d T g) :
    K * ε * deriv (fun u => phi η u (y + u • v) v) t *
      barrier q η M K ε t (y + t • v) v ≤
      ι * (source γ μ g t (y + t • v) v - source γ μ f t (y + t • v) v) := by
  have hd := signed_derivative hT hf hg hc.interior hc.ordinary ι y v
  have hb := barrier_derivative hc.ordinary q η M K ε y v
  apply sub_nonpos.mp
  apply deriv_nonpos_at_left_min hc.interior.1 le_rfl (hb.sub hd).hasDerivWithinAt
  intro u hu
  simp only [Pi.sub_apply, show ι * (g t (y + t • v) v - f t (y + t • v) v) =
    barrier q η M K ε t (y + t • v) v from hc.eq, sub_self]
  apply sub_nonneg.mpr
  apply (le_abs_self _).trans
  rw [abs_mul, hc.unit, one_mul]
  exact hc.bound u (Ioo_subset_Icc_self hu) _ _

/-- Uniform bound on time integrals along free characteristics, the input
from the cutoff case of the geometry lemma. -/
def LineBound (F : Gas) (B : ℝ) : Prop :=
  ∀ y v, IntegrableOn (fun u => F u (y + u • v) v) (Icc (0 : ℝ) 2) ∧
    (∫ u in Icc (0 : ℝ) 2, F u (y + u • v) v) ≤ B

/-- An integrable weight controls the signed increment on every initial
interval, even if the source at time one is not used. -/
theorem signed_increment {F : Gas} {B D : ℝ} (hT : T ≤ 2) (hf : Solves γ μ d f)
    (hg : Competitor p γ μ N d T g) (ht : t ∈ Icc (0 : ℝ) T)
    (hF : LineBound F B) (hn : ∀ u, 0 ≤ F u (y + u • v) v) (hD : 0 ≤ D)
    (hle : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 →
      ι * (source γ μ g u (y + u • v) v - source γ μ f u (y + u • v) v) ≤
        D * F u (y + u • v) v) :
    ι * (g - f) t (y + t • v) v ≤ D * B := by
  let H := fun u => ι * (g - f) u (y + u • v) v
  let S := fun u => ι * (source γ μ g u (y + u • v) v - source γ μ f u (y + u • v) v)
  let P := fun u => F u (y + u • v) v
  have hT' := ht.2.trans hT
  have hcont : OnSlab (g - f) 0 t := ContinuousOn.sub
    ((show OnSlab g 0 T from hg.continuous).mono le_rfl ht.2)
    ((show OnSlab f 0 2 from hf.continuous).mono le_rfl hT')
  have hc : ContinuousOn H (Icc 0 t) := continuousOn_const.mul
    (ContinuousOn.comp hcont (f := fun u => (u, y + u • v, v)) (by fun_prop)
      (fun _ hu => ⟨hu, mem_univ _⟩))
  have hd : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 → HasDerivAt H (S u) u :=
    fun u hu hne => signed_derivative hT hf hg ⟨hu.1, hu.2.trans_le ht.2⟩ hne _ _ _
  obtain ⟨hi, hB⟩ := hF y v
  have hi' : IntegrableOn (fun u => D * P u) (Icc (0 : ℝ) t) :=
    (hi.mono_set (Icc_subset_Icc le_rfl hT')).const_mul D
  have hub := sub_le_integral_across_one ht.1 hc hd hi' hle
  have h0 : H 0 = 0 := by simp [H, hg.initial, hf.initial]
  rw [h0, sub_zero, intervalIntegral.integral_of_le ht.1, integral_const_mul] at hub
  have hsub : Ioc (0 : ℝ) t ⊆ Icc 0 2 := Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hT')
  exact hub.trans (mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall hsub)).trans hB) hD)

end Boltzmann.Uniqueness
