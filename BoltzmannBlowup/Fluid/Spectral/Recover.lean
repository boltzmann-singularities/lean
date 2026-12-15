module

public import BoltzmannBlowup.Fluid.Spectral.Invariant
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Recovery of a measurable collision invariant by convolution

For Remark 4 after `sec:conclude`, it suffices to have the collision
identity almost everywhere in the velocity pair at one fixed
scattering direction. Average the identity under common velocity
translations. Each resulting continuous function is an exact
invariant, and the finite-dimensional space of polynomials remains
closed under pointwise limits on a set of full measure.
The main declarations are `Fixed.smooth`, `modes_closed` and `Fixed.modes`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open ContinuousLinearMap (lsmul lsmul_apply)
open scoped Convolution

namespace BoltzmannBlowup.Fluid.Spectral

/-- Invariance almost everywhere for a single fixed scattering direction. -/
def Fixed (σ : Vel) (g : Vel → ℝ) : Prop :=
  ∀ᵐ q : Vel × Vel ∂volume.prod volume,
    g (postV q.1 q.2 σ) + g (postW q.1 q.2 σ) = g q.1 + g q.2

namespace Fixed

variable {σ : Vel} {g : Vel → ℝ}

/-- Once continuity is available, one common outgoing direction compares
any two pairs with the same momentum and relative speed. -/
theorem invariant (hg : Fixed σ g) (hc : Continuous g) : Invariant g := by
  have hp : Continuous (fun q : Vel × Vel =>
      g (postV q.1 q.2 σ) + g (postW q.1 q.2 σ)) := by
    unfold postV postW
    fun_prop
  have hq : Continuous (fun q : Vel × Vel => g q.1 + g q.2) := by fun_prop
  have he := (hp.ae_eq_iff_eq (volume.prod volume) hq).mp hg
  intro v w x y hs hr
  have h₁ := congrFun he (v,w)
  have h₂ := congrFun he (x,y)
  simp only [postV,postW,hs,hr] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Translating both incoming velocities preserves the fixed-direction law. -/
theorem translate (hg : Fixed σ g) (y : Vel) : Fixed σ (fun v => g (v - y)) := by
  have hp := measurePreserving_sub_right (volume : Measure Vel) y
  filter_upwards [(hp.prod hp).quasiMeasurePreserving.ae hg] with q hq
  have hv (a b : Vel) : postV (a - y) (b - y) σ = postV a b σ - y := by
    rw [postV,postV,sub_sub_sub_cancel_right]
    module
  have hw (a b : Vel) : postW (a - y) (b - y) σ = postW a b σ - y := by
    rw [postW,postW,sub_sub_sub_cancel_right]
    module
  simpa only [Prod.map_fst,Prod.map_snd,hv,hw] using hq

/-- Convolution against any normalised smooth bump preserves the law. -/
theorem smooth (hg : Fixed σ g) (hm : Measurable g) (hi : LocallyIntegrable g volume)
    (b : ContDiffBump (0 : Vel)) :
    Fixed σ (b.normed volume ⋆[lsmul ℝ ℝ, volume] g) := by
  let relation (y : Vel) (q : Vel × Vel) :=
    g (postV q.1 q.2 σ - y) + g (postW q.1 q.2 σ - y) = g (q.1 - y) + g (q.2 - y)
  have hr : MeasurableSet {z : Vel × (Vel × Vel) | relation z.1 z.2} := by
    unfold relation postV postW
    exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have ht : ∀ᵐ y, ∀ᵐ q ∂volume.prod volume, relation y q :=
    ae_of_all _ fun y => hg.translate y
  have hs : ∀ᵐ q ∂volume.prod volume, ∀ᵐ y, relation y q :=
    (Measure.ae_ae_comm (p := relation) hr).mp ht
  have hj (v : Vel) : Integrable (fun y => b.normed volume y * g (v-y)) :=
    b.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) b.continuous_normed hi v
  filter_upwards [hs] with q hq
  simp only [convolution_def,lsmul_apply,smul_eq_mul]
  rw [← integral_add (hj _) (hj _),← integral_add (hj _) (hj _)]
  refine integral_congr_ae (hq.mono fun y hy => ?_)
  exact (mul_add _ _ _).symm.trans ((congrArg (b.normed volume y * ·) hy).trans (mul_add _ _ _))

end Fixed

/-- Restriction of a polynomial combination of the five modes to a given set. -/
private def linearMode (s : Set Vel) : (Fin 5 → ℝ) →ₗ[ℝ] (s → ℝ) where
  toFun c v := ∑ i, c i * mode i v
  map_add' c d := by ext v; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a c := by ext v; simp [Finset.mul_sum,mul_assoc]

/-- An almost everywhere pointwise limit of polynomial combinations is
itself almost everywhere one fixed polynomial combination. -/
theorem modes_closed {g : Vel → ℝ} {u : ℕ → Vel → ℝ}
    (hu : ∀ n, ∃ c : Fin 5 → ℝ, ∀ v, u n v = ∑ i, c i * mode i v)
    (ht : ∀ᵐ v, Tendsto (fun n => u n v) atTop (𝓝 (g v))) :
    ∃ c : Fin 5 → ℝ, ∀ᵐ v, g v = ∑ i, c i * mode i v := by
  let s := {v | Tendsto (fun n => u n v) atTop (𝓝 (g v))}
  let P := linearMode s
  have hc := P.range.isClosed_of_finiteDimensional
  have hp : Tendsto (fun n (v : s) => u n v) atTop (𝓝 fun v : s => g v) :=
    tendsto_pi_nhds.mpr fun v => v.property
  have hm : (fun v : s => g v) ∈ P.range := by
    refine hc.mem_of_tendsto hp (.of_forall fun n => ?_)
    obtain ⟨c,hc'⟩ := hu n
    exact ⟨c, funext fun v => (hc' v).symm⟩
  obtain ⟨c,hc'⟩ := hm
  exact ⟨c,ht.mono fun v hv => (congrFun hc' (⟨v,hv⟩ : s)).symm⟩

/-- Measurable locally integrable invariants are classical polynomials
outside a velocity null set. -/
theorem Fixed.modes {σ : Vel} {g : Vel → ℝ} (hg : Fixed σ g) (hm : Measurable g)
    (hi : LocallyIntegrable g volume) :
    ∃ c : Fin 5 → ℝ, ∀ᵐ v, g v = ∑ i, c i * mode i v := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let b (n : ℕ) : ContDiffBump (0 : Vel) :=
    ⟨r n / 2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  have ht : Tendsto (fun n => (b n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : ∀ᶠ n in atTop, (b n).rOut ≤ 2 * (b n).rIn :=
    .of_forall fun n => by change r n ≤ 2 * (r n / 2); linarith
  refine modes_closed ?_
    (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable ht hs hi)
  intro n
  have hc := ((b n).hasCompactSupport_normed (μ := volume)).continuous_convolution_left (lsmul ℝ ℝ)
    (b n).continuous_normed hi
  exact ((hg.smooth hm hi (b n)).invariant hc).modes hc

end BoltzmannBlowup.Fluid.Spectral
