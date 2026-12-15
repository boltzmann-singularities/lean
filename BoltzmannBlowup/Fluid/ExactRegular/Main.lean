module

public import BoltzmannBlowup.Fluid.ExactRegular.Classical
public import BoltzmannBlowup.Fluid.ExactRegular.Moments
public import BoltzmannBlowup.Fluid.ExactRegular.Solution

/-!
# Exact evolution with the transported heat profile

For `sec:regular`, the comparison with the corrected thermal expansion
provides the velocity energy bound on every existence interval. The
shared continuation theorem therefore yields a regular family over the
whole requested slab. The result `exact_evolution` has the rate printed
in `eq:approx`, uniformly for all preparation parameters.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Thermal

open BoltzmannBlowup.Fluid.Regular
open Energy

variable {ε S B C V D : ℝ} {U : Field} {p θ : ℝ → Vel → ℝ} {d : Gas}

/-- The thermal comparison supplies the a priori bound used to remove the truncation
simultaneously for all preparation parameters. -/
theorem Corrected.uniform (hr : Corrected ε S B V U θ)
    (hε : 0 < ε) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hu : HydroSolution S U p) (hh : Heat S U θ) (hp : PositiveData ε d)
    (hi : ∀ a ∈ parameters ε, SmallInitial (D * ε^2) (d a) (leading U θ a 0))
    (hc : Comparison S B C) (hs : comparisonFactor C D V * ε^2 ≤ 1/2) :
    UniformControl ε S C d := by
  intro T hT K hK q t ht x
  have hf := hp.core.fluctuation_regular hε hK hT.1 q
  have h₀ := fluctuation_initial hε (q.mild.initial hT.1)
  have hb := (hr.compare hε hV hD hu hh hp q.parameter (hi _ q.parameter) hc hs
    hT hf h₀ ht x).1
  exact ⟨hb.int,hb.le⟩

/-- Uniform velocity-integral closeness to equilibrium on a closed time slab.
The same constant works at every spatial point and preparation parameter. -/
def Near (ε S C : ℝ) (G : ℝ → Gas) : Prop :=
  ∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x,
    Integrable (fun v => |G a t x v - M v|) ∧ (∫ v, |G a t x v - M v|) ≤ C * ε

/-- Enlarge the uniform constant without changing the family. -/
theorem Near.mono {G : ℝ → Gas} {K : ℝ} (h : Near ε S C G) (hε : 0 ≤ ε) (hc : C ≤ K) :
    Near ε S K G := by
  intro a ha t ht x
  obtain ⟨hi,hu⟩ := h a ha t ht x
  exact ⟨hi,hu.trans (mul_le_mul_of_nonneg_right hc hε)⟩

/-- The fluctuation bound in velocity gives a linear rate in the physical
velocity-integrated distance from equilibrium. -/
theorem physical_near (hε : 0 < ε) {H : Material} {t : ℝ} {x : Vel}
    (hg : SquareBound volume (fluctuation ε H t x) C) :
    Integrable (fun v => |physical ε H t x v - M v|) ∧
      (∫ v, |physical ε H t x v - M v|) ≤ (1+C) * ε := by
  have he (v : Vel) : |physical ε H t x v - M v| =
      ε * ‖sqrtM v * fluctuation ε H t x v‖ := by
    rw [physical_expand hε,add_sub_cancel_left,mul_assoc,abs_mul ε,
      abs_of_pos hε,Real.norm_eq_abs]
  simp_rw [he]
  refine ⟨(unit_sqrtM.mul hg).norm.const_mul _,?_⟩
  rw [integral_const_mul,mul_comm (1+C)]
  exact mul_le_mul_of_nonneg_left (unit_sqrtM.integral_norm_mul hg) hε.le

/-- Classical evolution with both the moment estimates of `eq:approx`
and the velocity-integrated error for the same physical solution. -/
theorem exact_evolution_near (hS : 0 < S) (hB : 0 ≤ B) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hu : HydroSolution S U p) (hh : Heat S U θ) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ d, PositiveData ε d →
    (∀ a ∈ parameters ε, SmallInitial (D * ε^2) (d a) (leading U θ a 0)) →
    Corrected ε S B V U θ → ∃ G, RegularGas ε S G ∧
    (∀ a ∈ parameters ε, ∀ x v, G a 0 x v = M v + ε * sqrtM v * d a x v) ∧
    (∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x,
      ‖current ε (G a) t x - U t x‖ + ε⁻¹ * |rho (G a) t x - 1 + ε * (a * θ t x)| ≤ C * ε) ∧
    Near ε S C G := by
  obtain ⟨C,hC,hc⟩ := comparison S B hS.le hB
  obtain ⟨K,hK,hk⟩ := thermal_moment_bound (leadingFactor_pos hC hD hV)
  refine ⟨K+(1+C),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,comparison_small C D V] with ε he hs d hp hi hr
  have hε : 0 < ε := he
  obtain ⟨L,H,he⟩ := hp.core.evolution hε hC.le (hr.uniform hε hV hD hu hh hp hi hc hs)
  have hb (a : ℝ) (ha : a ∈ parameters ε) (t : ℝ) (ht : t ∈ Icc 0 S) (x : Vel) :=
    hr.compare hε hV hD hu hh hp ha (hi a ha) hc hs ⟨hS.le,le_rfl⟩
      (hp.core.fluctuation_regular hε he.nonneg hS.le (he.sample a ha))
      (he.initial hε hS.le a ha) ht x
  refine ⟨_,hp.regularGas he hε hS,he.physical_initial hε hS.le,?_,?_⟩
  · intro a ha t ht x
    obtain ⟨hg,hd⟩ := hb a ha t ht x
    have hn := hk (u := U t x) (θ := a * θ t x) hε ((he.mild a ha).fluctuation_cont ht x)
      hg hd (physical_expand hε (H a) t x)
    exact hn.trans (mul_le_mul_of_nonneg_right (by linarith) hε.le)
  · intro a ha t ht x
    obtain ⟨hi,hu⟩ := physical_near hε (hb a ha t ht x).1
    exact ⟨hi,hu.trans (mul_le_mul_of_nonneg_right (by linarith) hε.le)⟩

/-- Classical existence on the whole slab and the uniform order ε estimate
for the current and scaled density error in `eq:approx`. -/
theorem exact_evolution (hS : 0 < S) (hB : 0 ≤ B) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hu : HydroSolution S U p) (hh : Heat S U θ) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ d, PositiveData ε d →
    (∀ a ∈ parameters ε, SmallInitial (D * ε^2) (d a) (leading U θ a 0)) →
    Corrected ε S B V U θ → ∃ G, RegularGas ε S G ∧
    (∀ a ∈ parameters ε, ∀ x v, G a 0 x v = M v + ε * sqrtM v * d a x v) ∧
    (∀ a ∈ parameters ε, ∀ t ∈ Icc 0 S, ∀ x,
      ‖current ε (G a) t x - U t x‖ + ε⁻¹ * |rho (G a) t x - 1 + ε * (a * θ t x)| ≤ C * ε) := by
  obtain ⟨C,hC,hc⟩ := exact_evolution_near hS hB hV hD hu hh
  refine ⟨C,hC,?_⟩
  filter_upwards [hc] with ε he d hp hi hr
  obtain ⟨G,hg,h₀,hm,_⟩ := he d hp hi hr
  exact ⟨G,hg,h₀,hm⟩

end BoltzmannBlowup.Fluid.Thermal
