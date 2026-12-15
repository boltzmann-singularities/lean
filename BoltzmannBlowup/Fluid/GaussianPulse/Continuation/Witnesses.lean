module

public import BoltzmannBlowup.Fluid.GaussianPulse.Continuation.Extension
public import BoltzmannBlowup.Fluid.LerayEntropy.Leray

/-!
# The three global families on one subsequence

In Remark 4 of `sec:conclude`, first extract the two singular limits,
then the limit from the zero-amplitude comparison. The theorem
`ChosenFamilies.limits` preserves all three original families.
In particular `GlobalWitnesses.singular_data` identifies the pulses of
the global gases themselves in (5.1), `eq:datum`.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace BoltzmannBlowup.Fluid.GaussianPulse

open Parabolic Pulse
open BoltzmannBlowup.Fluid.Regular

/-- A joint choice of all gases, their actual initial data, the global
extensions and the subsequence carrying the three Leray limits. -/
structure GlobalWitnesses (e : ℕ → ℝ) (T : ℝ) (u w : Field) (σ : ℕ → ℕ)
    (ψ : Vel → ℝ) (P : Packets) (R : ℕ → ℝ → Gas) (F G : Bool → ℕ → Gas)
    (L : ℕ → Gas) : Prop extends ChosenFamilies e T u w ψ P R F where
  /-- The initial time lies before the focusing time. -/
  time_pos : 0 < T
  /-- The common indices form a subsequence. -/
  increasing : StrictMono σ
  /-- The prescribed singular evolutions extend past the focus. -/
  singular : ∀ b, GlobalFamily e T u (F b) (G b)
  /-- The comparison family uses exactly the zero-amplitude member. -/
  regular : GlobalFamily e T u (fun n => R n 0) L
  /-- Global fluid limits of the two singular continuations. -/
  singular_limit : ∀ b, ∃ h q v A, LerayLimit e (G b) T u σ h q v A
  /-- Global fluid limit of the comparison on the same indices. -/
  regular_limit : ∃ h q v A, LerayLimit e L T u σ h q v A

variable {e : ℕ → ℝ} {T : ℝ} {u w : Field} {σ : ℕ → ℕ} {ψ : Vel → ℝ}
    {P : Packets} {R : ℕ → ℝ → Gas} {F G : Bool → ℕ → Gas} {L : ℕ → Gas}

/-- Extract a single subsequence from the three extensions of the given
families. The fluid representatives of the singular branches are retained
when the comparison family requires a further extraction. -/
theorem ChosenFamilies.limits (h : ChosenFamilies e T u w ψ P R F) (hT : 0 < T)
    (hu : NS T u) (hg : ∀ b, GlobalFamily e T u (F b) (G b))
    (hl : GlobalFamily e T u (fun n => R n 0) L) :
    ∃ σ, GlobalWitnesses e T u w σ ψ P R F G L := by
  obtain ⟨σ,hσ,hc⟩ := common_leray_subsequence hT hu hg
  obtain ⟨_,_,hf⟩ := hl.family hT
  obtain ⟨τ,hτ,k,q,hk⟩ := (hf.subseq hσ).compact
  have hστ := hσ.comp hτ
  obtain ⟨v,A,hv⟩ := hl.limit hT hu hστ hk
  refine ⟨σ ∘ τ,h,hT,hστ,hg,hl,fun b => ?_,k,q,v,A,hv⟩
  obtain ⟨f,p,y,B,hf,hr⟩ := hc b
  have hs := hf.subseq hτ
  exact ⟨f,p,y,B,hστ,hs,hr,(hg b).current_limit hT hστ hs hr⟩

/-- All solutions are fixed before extending them and extracting the
global limits. -/
theorem ChosenFamilies.global_witnesses (h : ChosenFamilies e T u w ψ P R F)
    (hs : Selection e T u w) (hT : 0 < T) (hu : NS T u) :
    ∃ σ G L, GlobalWitnesses e T u w σ ψ P R F G L := by
  obtain ⟨G,L,hg,hl⟩ := h.extend hs hT hu
  obtain ⟨σ,hσ⟩ := h.limits hT hu hg hl
  exact ⟨σ,G,L,hσ⟩

namespace GlobalWitnesses

variable (h : GlobalWitnesses e T u w σ ψ P R F G L)

include h

/-- The two copies of the same initial preparation, one for the original
singular solution and one for its global continuation. -/
theorem singular_data (b : Bool) (n : ℕ) :
    ∃ a δ N, SelectedDatum (e n) T u ψ P n (R n) b (F b n) a δ N ∧
      SelectedDatum (e n) T u ψ P n (R n) b (G b n) a δ N := by
  obtain ⟨a,δ,N,hp⟩ := h.datum b n
  exact ⟨a,δ,N,hp,hp.transfer h.time_pos ((h.singular b).agreement n)⟩

/-- The global comparison family begins from the exact Maxwellian with
zero thermal amplitude. -/
theorem regular_initial (n : ℕ) :
    L n 0 = Thermal.initial (e n) (rescaled u n 0) ψ 0 :=
  (h.regular.initial h.time_pos n).trans (h.background_initial n 0 (zero_parameter (e n)))

/-- The amplitudes and tolerances vanish and the lower cutoffs tend to
infinity for these specific global solutions. -/
theorem parameters_limit (b : Bool) :
    ∃ (a δ : ℕ → ℝ) (N : ℕ → ℕ), Tendsto a atTop (𝓝 0) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto N atTop atTop ∧
      ∀ n, SelectedDatum (e n) T u ψ P n (R n) b (G b n) (a n) (δ n) (N n) := by
  choose a δ N _ hd using h.singular_data b
  have hs : Tendsto (fun n => Real.sqrt (e n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      ((show Continuous Real.sqrt by fun_prop).tendsto 0).comp h.regular.small
  have hn := hs.neg
  rw [neg_zero] at hn
  exact ⟨a,δ,N,tendsto_of_tendsto_of_tendsto_of_le_of_le hn hs
      (fun n => (hd n).parameter.1) (fun n => (hd n).parameter.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds accuracy_limit
      (fun n => (hd n).tolerance.1.le) (fun n => (hd n).tolerance.2.le),
    tendsto_atTop_mono (fun n => (hd n).cutoff) tendsto_id,hd⟩

end GlobalWitnesses

end BoltzmannBlowup.Fluid.GaussianPulse
