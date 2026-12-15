module

public import BoltzmannBlowup.Fluid.LerayEntropy.Simultaneous
public import BoltzmannBlowup.Fluid.LerayMicro.Current

/-!
# Global continuation with a strong local limit of physical currents

Remark 4 of `sec:conclude`. The two alternatives can share a
subsequence. The physical currents of the global continuations
converge on bounded space-time sets, including times after the
singularity. Each weakly continuous velocity agrees everywhere
with the original fluid velocity before the prescribed singularity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace BoltzmannBlowup.Fluid

open LerayEntropy

open Averaging LerayAveraging Parabolic

/-- Local strong L¹ convergence of the actual currents of the gas.
The definition covers the entire positive time axis. -/
def CurrentLimit (e : ℕ → ℝ) (G : ℕ → Gas) (v : Field) : Prop :=
  ∀ U > (0:ℝ), ∀ R > (0:ℝ),
    (∀ n, Integrable (Function.uncurry (current (e n) (G n))) (box U R)) ∧
    Integrable (Function.uncurry v) (box U R) ∧
    Tendsto (fun n => ∫ z, ‖current (e n) (G n) z.1 z.2 - v z.1 z.2‖ ∂box U R)
      atTop (𝓝 0)

/-- A global family with a Leray velocity on a given subsequence, including
the two microscopic weak limits and the local limit of currents. -/
structure LerayLimit (e : ℕ → ℝ) (G : ℕ → Gas) (T : ℝ) (u : Field)
    (σ : ℕ → ℕ) (h : Gas) (q : Rate) (v : Field) (A : MatrixField) : Prop where
  /-- The indices form a subsequence. -/
  increasing : StrictMono σ
  /-- The square-root and collision fluctuations converge weakly in L². -/
  microscopic : Convergence (e ∘ σ) (G ∘ σ) h q
  /-- A weakly continuous Leray solution extending the prescribed fluid velocity. -/
  fluid : LerayRepresentative (velocity h) v A u T
  /-- The physical currents have this same limit on all compact sets. -/
  currents : CurrentLimit (e ∘ σ) (G ∘ σ) v

variable {T : ℝ} {e : ℕ → ℝ} {F G : ℕ → Gas} {σ : ℕ → ℕ} {u v w : Field}
    {h : Gas} {q : Rate} {A : MatrixField}

/-- Strong convergence of physical currents to the chosen representative. -/
theorem GlobalFamily.current_limit (ha : GlobalFamily e T u F G) (hT : 0 < T)
    (hσ : StrictMono σ) (hc : Convergence (e ∘ σ) (G ∘ σ) h q)
    (hr : LerayRepresentative (velocity h) v A u T) :
    CurrentLimit (e ∘ σ) (G ∘ σ) v := by
  intro U hU R hR
  obtain ⟨_,_,hf⟩ := ha.family hT
  obtain ⟨hi,hj,ht⟩ := hc.current_strong (hf.subseq hσ) hU hR
  have hs : Function.uncurry v =ᵐ[slab U] Function.uncurry (velocity h) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hr.flow.meas hc.velocity_meas)).mpr
    exact ae_restrict_of_ae_restrict_of_subset Icc_subset_Ici_self hr.slice
  have hb : box U R ≤ slab U := Measure.prod_mono le_rfl Measure.restrict_le_self
  have he : Function.uncurry v =ᵐ[box U R] Function.uncurry (velocity h) := ae_mono hb hs
  refine ⟨hi,hj.congr he.symm,ht.congr fun n => ?_⟩
  refine integral_congr_ae ?_
  filter_upwards [he] with z hz
  change v z.1 z.2 = velocity h z.1 z.2 at hz
  rw [hz]

/-- Every convergent subsequence of the square-root variables has a Leray limit. -/
theorem GlobalFamily.limit (ha : GlobalFamily e T u F G) (hT : 0 < T) (hu : NS T u)
    (hσ : StrictMono σ) (hc : Convergence (e ∘ σ) (G ∘ σ) h q) :
    ∃ v A, LerayLimit e G T u σ h q v A := by
  obtain ⟨v,A,hr⟩ := ha.leray_subseq hT hu hσ hc
  exact ⟨v,A,hσ,hc,hr,ha.current_limit hT hσ hc hr⟩

/-- Remark 4 for the two alternatives of Theorem 1. Both the decreasing
Knudsen numbers and the indices producing global fluid limits are common. -/
theorem global_leray (hT : 0 < T) (hu : NS T u) (hw : Profile T w) :
    ∃ e : ℕ → ℝ, Diagonal e T u w ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ b : Bool, ∃ F G h q v A,
        GlobalFamily e T u F G ∧ LerayLimit e G T u σ h q v A ∧
        ∀ n, Matches (e n) T w (F n) ∧ Continued (e n) T (F n) ∧
          if b then BoundedDensity (e n) T w (F n) else Concentrates T (F n) := by
  obtain ⟨e,hd⟩ := exists_diagonal hT hu hw
  obtain ⟨σ,hσ,hb⟩ := hd.leray hT hu
  refine ⟨e,hd,σ,hσ,fun b => ?_⟩
  obtain ⟨F,G,h,q,v,A,ha,hf,hc,hr⟩ := hb b
  exact ⟨F,G,h,q,v,A,ha,⟨hσ,hc,hr,ha.current_limit hT hσ hc hr⟩,
    fun n => ⟨(hf n).matching,(hf n).continued,(hf n).behaviour⟩⟩
end BoltzmannBlowup.Fluid
