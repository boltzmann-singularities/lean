module

public import Boltzmann.Construction.Sample
public import Boltzmann.Limit.Slab

/-!
# Continuity and bilinearity for the fixed regularisation

For the local integral equation in the proof of Proposition 3 (`prop:uniform`),
no uniform continuity assumption on the initial data in a weighted supremum norm
is needed. On bounded velocity sets a single integrable majorant suffices for
joint continuity. Additivity in both arguments follows on the same product
measure.

Main declarations
* `Fixed.integrable_slice`
* `Fixed.continuousOn`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set Filter
open scoped Topology

variable {p γ K t s T : ℝ} {μ : Measure ℝ} {a : ℝ → ℝ} {f g h : Gas}

/-- A continuous weighted slice is continuous in velocity for fixed position. -/
theorem KernelSlice.velocity (hf : KernelSlice p t f) (x : Vel) : Continuous (f t x) :=
  hf.continuous.comp (continuous_const.prodMk continuous_id)

namespace Fixed

/-- The sample integrand as a function of time and phase. -/
def profile (a : ℝ → ℝ) (f g : Gas) (z : ℝ × Vel × Vel) (u : Sample) : ℝ :=
  term a (f z.1 z.2.1) (g z.1 z.2.1) z.2.2 u

/-- Continuity in the nonsampled variables. -/
theorem continuousOn_profile (hf : WeightedSlab p s T f) (hg : WeightedSlab p s T g)
    (a : ℝ → ℝ) (u : Sample) :
    ContinuousOn (fun z => profile a f g z u) (Icc s T ×ˢ univ) := by
  have h (w : Vel) : ContinuousOn
      (fun z : ℝ × Vel × Vel => (z.1, z.2.1, z.2.2 + w)) (Icc s T ×ˢ univ) := by
    fun_prop
  exact (hf.continuous.comp (h u.1) (fun _ hz => ⟨hz.1, mem_univ _⟩)).mul
    ((continuousOn_const.mul (hg.continuous.comp (h (offset u))
      (fun _ hz => ⟨hz.1, mem_univ _⟩))).sub (continuousOn_const.mul hg.continuous))

variable [IsFiniteMeasure μ]

/-- Every continuous weighted pair at fixed time gives a genuine integrable
function on the sample space. -/
theorem integrable_slice (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 0)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (ha : RadialControl a γ K)
    (hf : KernelSlice p t f) (hg : KernelSlice p t g) (x v : Vel) :
    Integrable (term a (f t x) (g t x) v) (sampleLaw μ) := by
  obtain ⟨C, hC, hbf⟩ := hf.bound
  obtain ⟨D, hD, hbg⟩ := hg.bound
  exact integrable_term hp hl hu hμ ha (tail_of_slice (by linarith) hC hbf x)
    (tail_of_slice (by linarith) hD hbg x) (hf.velocity x).measurable (hg.velocity x).measurable v

/-- Additivity in the first argument, in difference form. -/
theorem sub_left (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 0)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (ha : RadialControl a γ K)
    (hf : KernelSlice p t f) (hg : KernelSlice p t g) (hh : KernelSlice p t h) (x v : Vel) :
    carleman a μ (f t x - g t x) (h t x) v =
      carleman a μ (f t x) (h t x) v - carleman a μ (g t x) (h t x) v := by
  have h₁ := integrable_slice hp hl hu hμ ha hf hh x v
  have h₂ := integrable_slice hp hl hu hμ ha hg hh x v
  have he : term a (f t x - g t x) (h t x) v =
      term a (f t x) (h t x) v - term a (g t x) (h t x) v := by
    funext u
    simp only [term, Pi.sub_apply, sub_mul]
  have hi : Integrable (term a (f t x - g t x) (h t x) v) (sampleLaw μ) :=
    he.symm ▸ h₁.sub h₂
  rw [← integral_term (hh.velocity x) hi, ← integral_term (hh.velocity x) h₁,
    ← integral_term (hh.velocity x) h₂, he]
  exact integral_sub h₁ h₂

/-- Additivity in the second argument, in difference form. -/
theorem sub_right (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 0)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (ha : RadialControl a γ K)
    (hf : KernelSlice p t f) (hg : KernelSlice p t g) (hh : KernelSlice p t h) (x v : Vel) :
    carleman a μ (f t x) (g t x - h t x) v =
      carleman a μ (f t x) (g t x) v - carleman a μ (f t x) (h t x) v := by
  have h₁ := integrable_slice hp hl hu hμ ha hf hg x v
  have h₂ := integrable_slice hp hl hu hμ ha hf hh x v
  have he : term a (f t x) (g t x - h t x) v =
      term a (f t x) (g t x) v - term a (f t x) (h t x) v := by
    funext u
    simp only [term, Pi.sub_apply]
    ring
  have hi : Integrable (term a (f t x) (g t x - h t x) v) (sampleLaw μ) :=
    he.symm ▸ h₁.sub h₂
  rw [← integral_term ((hg.velocity x).sub (hh.velocity x)) hi, ← integral_term (hg.velocity x) h₁,
    ← integral_term (hh.velocity x) h₂, he]
  exact integral_sub h₁ h₂

/-- Joint continuity of the cutoff operator on an arbitrary closed subslab. -/
theorem continuousOn (hp : 3 < p) (hl : -3 < γ) (hu : γ ≤ 0)
    (hμ : ∀ᵐ ρ ∂μ, ρ ∈ Ioc (0 : ℝ) 1) (ha : RadialControl a γ K)
    (hf : WeightedSlab p s T f) (hg : WeightedSlab p s T g) :
    ContinuousOn (fun z : ℝ × Vel × Vel =>
      carleman a μ (f z.1 z.2.1) (g z.1 z.2.1) z.2.2) (Icc s T ×ˢ univ) := by
  obtain ⟨C, hC, hbf⟩ := hf.bound
  obtain ⟨D, hD, hbg⟩ := hg.bound
  have hi (z : ℝ × Vel × Vel) (hz : z ∈ Icc s T ×ˢ (univ : Set (Vel × Vel))) :
      Integrable (profile a f g z) (sampleLaw μ) :=
    integrable_slice hp hl hu hμ ha (hf.slice hz.1) (hg.slice hz.1) _ _
  have hI : ContinuousOn (fun z => ∫ u, profile a f g z u ∂sampleLaw μ) (Icc s T ×ˢ univ) := by
    intro z hz
    let R := ‖z.2.2‖ + 1
    have hev : ∀ᶠ w : ℝ × Vel × Vel in 𝓝 z, ‖w.2.2‖ ≤ R :=
      (continuous_snd.snd.norm.continuousAt.eventually
        (gt_mem_nhds (show ‖z.2.2‖ < R by unfold R; linarith))).mono fun _ h => le_of_lt h
    refine continuousWithinAt_of_dominated (F := profile a f g) ?_ ?_
      ((integrable_majorant hp hl hu μ).const_mul (3*K*C*D*(1+R)^p)) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hi w hw).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with w hw hR
      filter_upwards [ae_angle hμ] with u hu
      exact term_le (by linarith) ha (tail_of_slice (by linarith) hC (hbf _ hw.1) w.2.1)
        (tail_of_slice (by linarith) hD (hbg _ hw.1) w.2.1) hR hu
    · exact Eventually.of_forall fun u => continuousOn_profile hf hg a u z hz
  exact hI.congr fun z hz => (integral_term ((hg.slice hz.1).velocity z.2.1) (hi z hz)).symm

end Fixed
end Boltzmann
