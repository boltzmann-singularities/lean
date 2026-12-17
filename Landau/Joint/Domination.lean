module

public import Landau.Joint.Translation
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Tactic.FieldSimp

/-!
# Uniform domination of differentiated integrands

We integrate the kernel against a density bounded by a polynomial times
P. The relative-speed weight is absorbed by the moment estimate. The
result is a polynomial in q times a fixed integrable function of u,
both before and after time differentiation of (2.1) (`eq:g`).
-/

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology

namespace Landau.Joint

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L : Vel → E →L[ℝ] F} {f : Space → E}

/-- Integrate at the current remaining time. -/
def average (L : Vel → E →L[ℝ] F) (f : Space → E) (z : Space) : F :=
  ∫ u, integrand L f z u

namespace Kernel

/-- The constant and the polynomial order are uniform on the whole
pre-focusing time slab, even for unbounded phase points. -/
theorem majorant (hL : Kernel L) (hf : Growth initial f)
    {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) :
    ∃ j : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Space, z.1 ∈ Icc 0 T → ∀ u : Vel,
      ‖integrand L f z u‖ ≤ A * (1 + ‖z.2‖) ^ j * tail u := by
  obtain ⟨k, C, hC, hc⟩ := hf T hT
  obtain ⟨l, B, hB, hb⟩ := hL.bound
  obtain ⟨A, hA, ha⟩ := moment_shift (l + k + 4) (sub_pos.mpr hT.2)
  refine ⟨k + (l + k + 4), B * C * A, by positivity, fun z hz u => ?_⟩
  have hs : 1 - z.1 ∈ Icc (1 - T) 1 :=
    ⟨sub_le_sub_left hz.2 _, sub_le_self _ hz.1⟩
  have hs' : 1 - z.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨(sub_nonneg.mpr hT.2.le).trans hs.1, hs.2⟩
  have h₁ : ‖f (translate u z)‖ ≤
      C * ((1 + ‖z.2‖) * (1 + ‖u‖)) ^ k * initial (shift (1 - z.1) z.2 u) :=
    (hc (translate u z) hz).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (shift_growth hs' z.2 u) k) hC) (P_pos _ _).le)
  calc
    _ ≤ B * (1 + ‖u‖) ^ l * ‖u‖⁻¹ *
        (C * ((1 + ‖z.2‖) * (1 + ‖u‖)) ^ k * initial (shift (1 - z.1) z.2 u)) :=
      ((L u).le_opNorm _).trans (mul_le_mul (hb u) h₁ (norm_nonneg _) (by positivity))
    _ = B * C * (1 + ‖z.2‖) ^ k *
        ((1 + ‖u‖) ^ (l + k + 4) * initial (shift (1 - z.1) z.2 u)) * tail u := by
      unfold tail
      rw [mul_pow, pow_add, pow_add]
      field_simp
    _ ≤ B * C * (1 + ‖z.2‖) ^ k * (A * (1 + ‖z.2‖) ^ (l + k + 4)) * tail u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha _ hs z.2 u)
        (by positivity)) (tail_nonneg u)
    _ = _ := by rw [pow_add _ k]; ring

/-- The integrand is integrable at every point of the domain. -/
theorem integrable (hL : Kernel L) (hc : ContinuousOn f domain) (hf : Growth initial f)
    {z : Space} (hz : z ∈ domain) : Integrable (integrand L f z) := by
  obtain ⟨j, A, _, ha⟩ := hL.majorant hf hz.1
  exact (integrable_tail.const_mul (A * (1 + ‖z.2‖) ^ j)).mono'
    (hL.meas_integrand hc hz) (.of_forall (ha z ⟨hz.1.1, le_rfl⟩))

/-- Integration removes the weight P but leaves polynomial growth. -/
theorem growth (hL : Kernel L) (hf : Growth initial f) : Growth 1 (average L f) := by
  intro T hT
  obtain ⟨j, A, hA, ha⟩ := hL.majorant hf hT
  have ht : 0 ≤ ∫ u, tail u := integral_nonneg tail_nonneg
  refine ⟨j, A * ∫ u, tail u, mul_nonneg hA ht, fun z hz => ?_⟩
  refine (norm_integral_le_of_norm_le
    (integrable_tail.const_mul (A * (1 + ‖z.2‖) ^ j)) (.of_forall (ha z hz))).trans_eq ?_
  rw [integral_const_mul, Pi.one_apply, mul_one, mul_right_comm]

/-- A local majorant valid up to the initial face. -/
theorem local_majorant (hL : Kernel L) (hf : Growth initial f)
    {z : Space} (hz : z ∈ domain) :
    ∃ M : Vel → ℝ, Integrable M ∧ ∀ᶠ y in 𝓝[domain] z, ∀ u, ‖integrand L f y u‖ ≤ M u := by
  obtain ⟨T, hzT, hT⟩ := exists_between hz.1.2
  obtain ⟨j, A, hA, ha⟩ := hL.majorant hf ⟨hz.1.1.trans hzT.le, hT⟩
  refine ⟨_, integrable_tail.const_mul (A * (1 + (‖z.2‖ + 1)) ^ j), ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (continuous_fst.continuousWithinAt (x := z) (s := domain)).eventually (gt_mem_nhds hzT),
    (continuous_snd.norm.continuousWithinAt (x := z) (s := domain)).eventually
      (gt_mem_nhds (lt_add_one ‖z.2‖))] with y hy hyt hyq
  intro u
  refine (ha y ⟨hy.1.1, le_of_lt hyt⟩ u).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (le_of_lt hyq) 1) _) hA)
    (tail_nonneg u)

/-- Dominated convergence gives joint continuity on the whole domain. -/
theorem continuousOn (hL : Kernel L) (hc : ContinuousOn f domain) (hf : Growth initial f) :
    ContinuousOn (average L f) domain := by
  intro z hz
  obtain ⟨M, hM, hm⟩ := hL.local_majorant hf hz
  exact tendsto_integral_filter_of_dominated_convergence (F := integrand L f)
    (f := integrand L f z) (l := 𝓝[domain] z) M
    (by filter_upwards [self_mem_nhdsWithin] with _ hy using hL.meas_integrand hc hy)
    (hm.mono (fun _ h => .of_forall h)) hM
    (.of_forall (fun u => continuousOn_integrand L hc u z hz))

end Kernel
end Landau.Joint
