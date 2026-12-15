module

public import BoltzmannBlowup.Fluid.Current.VelocityTests

/-!
# Agreement of the global Leray limit with the prepared fluid velocity

Remark 4 after `sec:conclude`. On every time interval ending
strictly before the focus, the weak L² limit of the linear momentum
has already been identified by local L¹ convergence. Theorem
`GlobalFamily.identification_subseq` applies this to any subsequence
with a pair of weak limits. Theorem `GlobalFamily.identification`
states the result for the whole sequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid

open Averaging LerayEntropy

/-- A weak L² limit is uniquely determined by an L¹ limit on a finite box. -/
theorem LerayEntropy.Weak.ae_of_l1 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : ℕ → X → ℝ} {g h : X → ℝ}
    (hw : Weak μ f g) (hh : Integrable h μ)
    (ht : Tendsto (fun n => ∫ x, |f n x - h x| ∂μ) atTop (𝓝 0)) : g =ᵐ[μ] h := by
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
    (hw.limit.integrable (by norm_num)) hh (fun s hs _ => ?_)
  have hl := (hw.restrict hs).test (fun _ => (1 : ℝ)) (memLp_const 1)
  simp_rw [mul_one] at hl
  refine tendsto_nhds_unique hl (tendsto_iff_norm_sub_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  have hi := (hw.seq n).integrable (by norm_num)
  rw [← integral_sub hi.integrableOn hh.integrableOn]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (hi.sub hh).abs (.of_forall fun _ => abs_nonneg _)

variable {e : ℕ → ℝ} {F G : ℕ → Gas} {u : Field} {T S : ℝ}
    {σ : ℕ → ℕ} {h : Gas} {q : Rate}

/-- Identification of a limiting velocity component on a fixed
space-time box by the local comparison in part (ii). -/
theorem GlobalFamily.identification_box (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (hσ : Tendsto σ atTop atTop)
    (hc : Convergence (e ∘ σ) (G ∘ σ) h q) (hS : S ∈ Ioo 0 T) (R : ℝ) (j : Fin 3) :
    fieldComponent (velocity h) j =ᵐ[box S R] fieldComponent u j := by
  have hs : MeasurableSet ((univ : Set ℝ) ×ˢ Metric.closedBall (0 : Vel) R) :=
    MeasurableSet.univ.prod measurableSet_closedBall
  have hw := (hc.velocity_weak hS.1.le j).restrict hs
  rw [LerayAveraging.slab, ← Measure.prod_restrict, Measure.restrict_univ] at hw
  have hi : Integrable (fieldComponent u j) (box S R) := by
    obtain ⟨p, hp⟩ := hu
    rw [box_eq]
    exact (((hp S hS).velocity j).continuous []).mono
      (prod_mono_right (subset_univ _)) |>.integrableOn_compact (region_compact S R)
  exact hw.ae_of_l1 hi ((hF.velocity_box hT hu hS R j).comp hσ)

/-- Identification of the complete vector field on an earlier slab. -/
theorem GlobalFamily.identification_slab (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (hσ : Tendsto σ atTop atTop)
    (hc : Convergence (e ∘ σ) (G ∘ σ) h q) (hS : S ∈ Ioo 0 T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 S), velocity h t =ᵐ[volume] u t := by
  have hh (n : ℕ) (j : Fin 3) : ∀ᵐ t ∂volume.restrict (Icc 0 S),
      ∀ᵐ x ∂BV n, velocity h t x j = u t x j :=
    Measure.ae_ae_of_ae_prod (hF.identification_box hT hu hσ hc hS n j)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hh n))] with t ht
  have hv (n : ℕ) (j : Fin 3) := (ae_restrict_iff' measurableSet_closedBall).mp (ht n j)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hv n))] with x hx
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  exact PiLp.ext fun j => hx n j (by simpa [Metric.mem_closedBall] using hn)

/-- Every weakly convergent subsequence of a global extension has the
original fluid velocity before the prescribed focus. -/
theorem GlobalFamily.identification_subseq (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (hσ : Tendsto σ atTop atTop)
    (hc : Convergence (e ∘ σ) (G ∘ σ) h q) :
    ∀ᵐ t ∂volume.restrict (Ico 0 T), velocity h t =ᵐ[volume] u t := by
  have hv (n : ℕ) := (ae_restrict_iff' measurableSet_Icc).mp
    (hF.identification_slab hT hu hσ hc
      (show Parabolic.S T n ∈ Ioo 0 T from ⟨Parabolic.S_pos hT n, Parabolic.S_lt hT n⟩))
  apply (ae_restrict_iff' measurableSet_Ico).mpr
  filter_upwards [ae_all_iff.mpr hv] with t ht ht'
  obtain ⟨n, hn⟩ := ((Parabolic.S_limit T).eventually_const_lt ht'.2).exists
  exact ht n ⟨ht'.1, hn.le⟩

/-- Agreement with the Navier–Stokes solution on the entire pre-focusing
time interval, in the sense of almost everywhere representatives. -/
theorem GlobalFamily.identification (hF : GlobalFamily e T u F G)
    (hT : 0 < T) (hu : NS T u) (hc : Convergence e G h q) :
    ∀ᵐ t ∂volume.restrict (Ico 0 T), velocity h t =ᵐ[volume] u t :=
  hF.identification_subseq hT hu (σ := id) tendsto_id hc

end BoltzmannBlowup.Fluid
