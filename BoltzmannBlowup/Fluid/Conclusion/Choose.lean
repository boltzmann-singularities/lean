module

public import BoltzmannBlowup.Fluid.Conclusion.Parameter
public import BoltzmannBlowup.Fluid.Conclusion.Small
public import BoltzmannBlowup.Fluid.Mild.Existence
public import BoltzmannBlowup.Fluid.Moments.Initial
public import BoltzmannBlowup.Fluid.Conclusion.Incoming

/-!
# Choosing the pulse at a fixed Knudsen number

All constants for the regular flow and short-interval estimates have
already been fixed when the pulse is constructed. The intermediate
value argument in §6 after `eq:diff` is therefore uniform over the
preparation interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Mild BoltzmannBlowup.Fluid.Regular

variable {ε T U S d B c δ : ℝ} {u w : Field} {G : ℝ → Gas} {H : Gas}

private theorem choose_gas (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hG : Background ε T U d u G) (hB : 0 < B) (hδ : 0 ≤ δ)
    (hsmall : δ * (∫ v, differenceTail B v) ≤ densityMargin ε T G) (b : Bool)
    (h : ∀ a ∈ parameters ε, ∃ F : Gas, Perturbation ε T U B c δ b (G a) H F) :
    ∃ a ∈ parameters ε, ∃ F : Gas, Perturbation ε T U B c δ b (G a) H F ∧
      (b = false → a = 0) ∧ (b = true → rho F T 0 = 1) := by
  cases b with
  | false =>
    obtain ⟨F,hf⟩ := h _ (zero_parameter ε)
    exact ⟨0,zero_parameter ε,F,hf,fun _ => rfl,by simp⟩
  | true =>
    choose! F hf using h
    obtain ⟨a,ha,he⟩ := select_parameter hε hT hU hU' hG hB hδ hsmall hf
    exact ⟨a,ha,F a,hf a ha,by simp,fun _ => he⟩

private theorem choose_size {V W m : ℝ} (hm : 0 < m) (hε : 0 < ε) (hV : 0 < V) (hW : 0 < W)
    (B D : ℝ) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ V ∧ δ ≤ W ∧ δ ≤ 1 ∧ D*δ ≤ ε^4/3 ∧
      δ * (∫ v, differenceTail B v) ≤ m := by
  have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ := h.const_mul D
  have h₂ := h.mul_const (∫ v, differenceTail B v)
  rw [mul_zero] at h₁
  rw [zero_mul] at h₂
  have he : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ ≤ V ∧ δ ≤ W ∧ δ ≤ 1 ∧ D*δ ≤ ε^4/3 ∧
      δ * (∫ v, differenceTail B v) ≤ m := by
    filter_upwards [self_mem_nhdsWithin,h.eventually_lt_const hV,h.eventually_lt_const hW,
      h.eventually_lt_const zero_lt_one,h₁.eventually_lt_const (show 0 < ε^4/3 by positivity),
      h₂.eventually_lt_const hm] with δ hδ hv hw hl hs ht
    exact ⟨hδ,hv.le,hw.le,hl.le,hs.le,ht.le⟩
  exact he.exists


/-- Uniform perturbation estimates for any collection of incoming
pulses with arbitrarily small norm and divergent peak moment. -/
theorem uniform_perturbation_of (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hS : S ∈ Ico 0 T) (hG : Background ε T U d u G) (b : Bool)
    {P : ℝ → Gas → Prop}
    (hpulse : ∀ δ > (0:ℝ), ∃ H : Gas, P δ H ∧ Pulse.Bounds ε T δ b H ∧ peakMoment (H 0) = ⊤) :
    ∃ (B c δ : ℝ) (H : Gas), 0 < B ∧ 0 < c ∧ 0 < δ ∧ P δ H ∧
      δ * (∫ v, differenceTail B v) ≤ ε^2 ∧
      δ * (∫ v, differenceTail B v) ≤ densityMargin ε T G ∧
      (∀ {K : Gas}, Pulse.Bounds ε T δ b K →
        ∀ a ∈ parameters ε, ∃ F, Perturbation ε T U B c δ b (G a) K F) ∧
      (∀ a ∈ parameters ε, ∃ F, Perturbation ε T U B c δ b (G a) H F) ∧
      ∀ a ∈ parameters ε, ∀ F, Perturbation ε T U B c δ b (G a) H F →
        Small ε S (G a) F ∧ Heavy F ∧
        (b = true → ∀ t ∈ Icc 0 U, ∀ x, |rho F t x - rho (G a) t x| ≤ ε^2) := by
  obtain ⟨B,c,V,hB,hc,hV,hv⟩ := perturb hε hT hU hU' hG.toRegularFamily
  obtain ⟨W,hW,hw'⟩ := Moments.gap_tolerance (show 0 < ε^4/3 by positivity) hT.le hU hG.toRegularFamily
  obtain ⟨D,_,hd⟩ := perturb_short hε hT hU hU' hG.toRegularFamily hB hS.1 hS.2
  obtain ⟨δ,hδ,h₁,h₂,h₃,h₄,h₅⟩ := choose_size
    (lt_min (densityMargin_pos hG) (show 0 < ε^2 by positivity)) hε hV hW B D
  obtain ⟨H,hP,hH,hpeak⟩ := hpulse δ hδ
  obtain ⟨h₆,h₇⟩ := le_min_iff.mp h₅
  refine ⟨B,c,δ,H,hB,hc,hδ,hP,h₇,h₆,hv hδ.le h₁,hv hδ.le h₁ hH,?_⟩
  intro a ha F hF
  obtain ⟨hp,he⟩ := hw' ha hδ h₂ hH hF.initial
  have hh : Heavy F := by
    refine heavy_of_pulse hpeak (hH.nonneg 0) fun x v => ?_
    rw [hF.initial]
    exact (le_mul_of_one_le_left (hH.nonneg 0 x v)
      (Real.one_le_exp (div_nonneg hT.le (sq_nonneg _)))).trans
        (le_add_of_nonneg_left (hG.positive _ ha 0 ⟨le_rfl,hT.le.trans hU⟩ x v).le)
  refine ⟨⟨hp,he,?_⟩,hh,?_⟩
  swap
  · rintro rfl t ht x
    exact (bounded_density_difference hG.toRegularFamily hB.le hδ.le ha hF ht x).trans h₇
  intro t ht x
  have ht' : t ∈ Icc 0 U := ⟨ht.1,ht.2.trans (hS.2.le.trans hU)⟩
  have hg : Joint (Icc 0 U) (G a) := (hG.smooth _ ha).continuousOn
  exact small_local (hd hδ.le h₃ hH _ ha hF) h₄ ht x
    ((hF.toSolution.weighted.joint.measurable ht' x).sub (hg.measurable ht' x))

/-- Choose the size and the pulse before the density parameter. All the
perturbations satisfy the three-term fourth order bound, and in the bounded
branch the density variation is at most ε² on the full regular interval. -/
theorem uniform_perturbation (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hS : S ∈ Ico 0 T) (hG : Background ε T U d u G) (hw : Profile T w) (b : Bool) :
    ∃ (B c δ : ℝ) (H : Gas), 0 < B ∧ 0 < c ∧ 0 < δ ∧ Incoming ε T w b δ H ∧
      δ * (∫ v, differenceTail B v) ≤ densityMargin ε T G ∧
      (∀ a ∈ parameters ε, ∃ F, Perturbation ε T U B c δ b (G a) H F) ∧
      ∀ a ∈ parameters ε, ∀ F, Perturbation ε T U B c δ b (G a) H F →
        Small ε S (G a) F ∧ Heavy F ∧
        (b = true → ∀ t ∈ Icc 0 U, ∀ x, |rho F t x - rho (G a) t x| ≤ ε^2) := by
  obtain ⟨B,c,δ,H,hB,hc,hδ,hH,_,h₆,_,hv,hs⟩ := uniform_perturbation_of hε hT hU hU' hS hG b
      (P := fun δ H => Incoming ε T w b δ H) (fun _ hδ => by
        obtain ⟨H,hh⟩ := exists_incoming hε hT hw b hδ
        exact ⟨H,hh,hh.toBounds,hh.peak⟩)
  exact ⟨B,c,δ,H,hB,hc,hδ,hH,h₆,hv,hs⟩

/-- Choose a single perturbation from such a collection, retaining
the upper bound on the size needed for the small-Knudsen comparison.
The same constants work for all finite upper cuts with this bound. -/
theorem choose_perturbation_of (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hS : S ∈ Ico 0 T) (hG : Background ε T U d u G) (b : Bool)
    {P : ℝ → Gas → Prop}
    (hpulse : ∀ δ > (0:ℝ), ∃ H : Gas, P δ H ∧ Pulse.Bounds ε T δ b H ∧ peakMoment (H 0) = ⊤) :
    ∃ (B c δ a : ℝ) (H F : Gas), 0 < B ∧ 0 < c ∧ 0 < δ ∧ a ∈ parameters ε ∧
      P δ H ∧ δ * (∫ v, differenceTail B v) ≤ ε^2 ∧
      (∀ {K : Gas}, Pulse.Bounds ε T δ b K → ∃ f, Perturbation ε T U B c δ b (G a) K f) ∧
      Perturbation ε T U B c δ b (G a) H F ∧
      Small ε S (G a) F ∧ Heavy F ∧ (b = false → a = 0) ∧ (b = true → rho F T 0 = 1) := by
  obtain ⟨B,c,δ,H,hB,hc,hδ,hH,hm,hs,hall,hv,hw'⟩ :=
    uniform_perturbation_of hε hT hU hU' hS hG b hpulse
  obtain ⟨a,ha,F,hF,h₁,h₀⟩ := choose_gas hε hT hU hU' hG hB hδ.le hs b hv
  obtain ⟨hf,hh,_⟩ := hw' a ha F hF
  exact ⟨B,c,δ,a,H,F,hB,hc,hδ,ha,hH,hm,fun hk => hall hk a ha,hF,hf,hh,h₁,h₀⟩

/-- On either branch there is one perturbation with all the required
bounds, including the normalisation when the density stays bounded. -/
theorem choose_perturbation (hε : 0 < ε) (hT : 0 < T) (hU : T ≤ U) (hU' : U ≤ T+1)
    (hS : S ∈ Ico 0 T) (hG : Background ε T U d u G) (hw : Profile T w) (b : Bool) :
    ∃ (B c δ a : ℝ) (H F : Gas), 0 < B ∧ 0 < c ∧ 0 < δ ∧ a ∈ parameters ε ∧
      Incoming ε T w b δ H ∧ Perturbation ε T U B c δ b (G a) H F ∧
      Small ε S (G a) F ∧ Heavy F ∧ (b = false → a = 0) ∧ (b = true → rho F T 0 = 1) := by
  obtain ⟨B,c,δ,H,hB,hc,hδ,hH,hs,hv,hw'⟩ :=
    uniform_perturbation hε hT hU hU' hS hG hw b
  obtain ⟨a,ha,F,hF,h₁,h₀⟩ := choose_gas hε hT hU hU' hG hB hδ.le hs b hv
  obtain ⟨hf,hh,_⟩ := hw' a ha F hF
  exact ⟨B,c,δ,a,H,F,hB,hc,hδ,ha,hH,hF,hf,hh,h₁,h₀⟩

end BoltzmannBlowup.Fluid
