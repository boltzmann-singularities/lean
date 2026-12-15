module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Graph

/-!
# Weak derivatives in the graph completion

For the H² space in §2 (`sec:regular`, `eq:approx`), `Represents.weak`
identifies the graph entries as actual weak spatial derivatives on phase
space. Consequently the zeroth component determines every other component
by `Represents.unique`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- A smooth, compactly supported phase-space test. -/
structure Probe (φ : Phase → ℝ) : Prop where
  /-- Joint smoothness in space and velocity. -/
  smooth : ContDiff ℝ ∞ φ
  /-- Compact support on phase space. -/
  compact : HasCompactSupport φ

variable {φ f g : Phase → ℝ} {U V : Data}

/-- Each spatial slice of a phase-space test is a spatial test. -/
theorem Probe.spatial (h : Probe φ) (v : Vel) : Test (fun x => φ (x,v)) := by
  refine ⟨h.smooth.comp (contDiff_id.prodMk contDiff_const),?_⟩
  refine HasCompactSupport.of_support_subset_isCompact
    (h.compact.isCompact.image continuous_fst) (fun x hx => ?_)
  exact ⟨(x,v),subset_closure (show (x,v) ∈ Function.support φ from hx),rfl⟩

/-- Phase test functions are square integrable. -/
theorem Probe.mem (h : Probe φ) : MemLp φ 2 phaseVolume :=
  h.smooth.continuous.memLp_of_hasCompactSupport h.compact

/-- The spatial derivative of a phase test is again a phase test. -/
theorem Probe.coord (h : Probe φ) (i : Idx) : Probe (slot [i] φ) := by
  have he : slot [i] φ = fun z => fderiv ℝ φ z (axis i,0) := by
    funext z
    have hc := ((h.smooth.differentiable (by simp) z).hasFDerivAt).comp
      (f := fun y => (y,z.2)) z.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
    change fderiv ℝ (φ ∘ fun y => (y,z.2)) z.1 (axis i) = _
    rw [hc.fderiv]
    rfl
  rw [he]
  exact ⟨(h.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    h.compact.fderiv_apply ℝ _⟩

private theorem ibp (hf : Core f) (hp : Probe φ) (i : Idx) :
    (∫ z, f z * slot [i] φ z ∂phaseVolume) =
      -(∫ z, slot [i] f z * φ z ∂phaseVolume) := by
  have hi : Integrable (fun z => f z * slot [i] φ z) phaseVolume :=
    hf.mem.integrable_mul (hp.coord i).mem
  have hj : Integrable (fun z => slot [i] f z * φ z) phaseVolume :=
    (hf.derivative [i]).mem.integrable_mul hp.mem
  rw [integral_prod_symm _ hi,integral_prod_symm _ hj,← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  exact (hp.spatial v).ibp ((hf.spatial v).smooth.differentiable (by simp))
    i ((hf.spatial v).coord i).smooth.continuous

private theorem test_limit {F : ℕ → Phase → ℝ} {hF : ∀ n, Core (F n)}
    (ht : Tendsto (fun n => graph (hF n)) atTop (𝓝 U))
    (hp : Probe φ) (j : Index) :
    Tendsto (fun n => ∫ z, slot j.val (F n) z * φ z ∂phaseVolume) atTop
      (𝓝 (∫ z, U j z * φ z ∂phaseVolume)) := by
  have hm := hp.mem
  have hc := (tendsto_component ht j).inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := hm.toLp φ))
  have he : (Lp.memLp (U j)).toLp _ = U j := by simp
  have hh := LerayEntropy.pairing (Lp.memLp (U j)) hm
  rw [he] at hh
  rw [hh] at hc
  exact hc.congr' (Eventually.of_forall fun n =>
    LerayEntropy.pairing ((hF n).derivative j.val).mem hm)

/-- Integration by parts for each derivative in the H² graph closure. -/
theorem Represents.weak (h : Represents f U) {i : Idx} {l : List Idx}
    (hl : l ∈ words 2) (hi : i :: l ∈ words 2) (hp : Probe φ) :
    (∫ z, U ⟨l,hl⟩ z * slot [i] φ z ∂phaseVolume) =
      -(∫ z, U ⟨i :: l,hi⟩ z * φ z ∂phaseVolume) := by
  obtain ⟨F,hF,ht⟩ := h.approximable
  exact tendsto_nhds_unique (test_limit ht (hp.coord i) ⟨l,hl⟩)
    ((test_limit ht hp ⟨i :: l,hi⟩).neg.congr' (Eventually.of_forall fun n =>
      (ibp ((hF n).derivative l) hp i).symm))

/-- Uniqueness of the weak derivatives, and hence of the graph data, for any
fixed equivalence class in phase L². -/
theorem Represents.unique (hf : Represents f U) (hg : Represents g V)
    (he : f =ᵐ[phaseVolume] g) : U = V := by
  refine PiLp.ext fun ⟨l,hl⟩ => ?_
  induction l with
  | nil => exact Lp.ext (hf.base_eq.trans (he.trans hg.base_eq.symm))
  | cons i l ih =>
    have hk : l ∈ words 2 := by
      rw [mem_words,List.length_cons] at hl
      exact mem_words.mpr (by omega)
    apply Lp.ext
    apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num))
      ((Lp.memLp _).locallyIntegrable (by norm_num))
    intro ψ hs hc
    have hp : Probe ψ := ⟨hs,hc⟩
    simp_rw [smul_eq_mul,mul_comm (ψ _)]
    apply neg_injective
    rw [← hf.weak hk hl hp,← hg.weak hk hl hp,ih hk]

end BoltzmannBlowup.Fluid.H2
