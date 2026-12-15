module

public import BoltzmannBlowup.Fluid.LerayEntropy.Future

/-!
# Weak convergence of pointwise L² contractions

For the approximation of velocities in Remark 4 of `sec:conclude`,
the smoothing is pointwise convergent almost everywhere and contracts
the global L² norm. Applying Fatou to the squared norm after addition
of a test and of its negative gives the weak limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.LerayEntropy

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {g φ : X → ℝ}

private theorem integral_add_square (hg : MemLp g 2 μ) (hp : MemLp φ 2 μ) :
    (∫ x, (g x + φ x)^2 ∂μ) = (∫ x, g x ^ 2 ∂μ) + (∫ x, φ x ^ 2 ∂μ) +
      2 * ∫ x, g x * φ x ∂μ := by
  have hi : Integrable (fun x => g x ^ 2 + φ x ^ 2) μ :=
    hg.integrable_sq.add hp.integrable_sq
  have hj : Integrable (fun x => g x * φ x) μ := hg.integrable_mul hp
  simp_rw [show ∀ x, (g x + φ x)^2 = g x ^ 2 + φ x ^ 2 + 2*(g x*φ x)
    from fun _ => by ring]
  rw [integral_add hi (hj.const_mul 2), integral_add hg.integrable_sq hp.integrable_sq,
    integral_const_mul]

private theorem test_lower (hg : MemLp g 2 μ) (hf : ∀ n, MemLp (f n) 2 μ)
    (hB : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ ∫ x, g x ^ 2 ∂μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hp : MemLp φ 2 μ) :
    Renormalized.Lower (∫ x, g x * φ x ∂μ) (fun n => ∫ x, f n x * φ x ∂μ) := by
  have hi (n) : Integrable (fun x => (f n x + φ x) ^ 2) μ :=
    ((hf n).add hp).integrable_sq
  have hb (n) : (∫ x, (f n x + φ x) ^ 2 ∂μ) ≤
      2 * ((∫ x, g x ^ 2 ∂μ) + ∫ x, φ x ^ 2 ∂μ) := by
    have hj : Integrable (fun x => f n x ^ 2 + φ x ^ 2) μ :=
      (hf n).integrable_sq.add hp.integrable_sq
    have hl := integral_mono (hi n) (hj.const_mul 2)
      (fun x => by dsimp; nlinarith only [sq_nonneg (f n x - φ x)])
    rw [integral_const_mul,integral_add (hf n).integrable_sq hp.integrable_sq] at hl
    linarith only [hl,hB n]
  let hm := (hg.add hp).aestronglyMeasurable
  let u := hm.mk (g + φ)
  have hu : g + φ =ᵐ[μ] u := hm.ae_eq_mk
  have hL := (Renormalized.fatou hi (fun _ => ae_of_all _ fun _ => sq_nonneg _)
    hb (hm.measurable_mk.pow_const 2) (ae_of_all _ fun _ => sq_nonneg _) (by
      filter_upwards [hu,ht] with x hx hx'
      unfold u at hx
      rw [← hx]
      exact (ENNReal.tendsto_ofReal ((hx'.add_const (φ x)).pow 2)).liminf_eq.ge)).2.1
  have he : (∫ x, (g x + φ x)^2 ∂μ) = ∫ x, u x ^ 2 ∂μ :=
    integral_congr_ae (hu.mono fun _ hx => congrArg (· ^ 2) hx)
  change Renormalized.Lower (∫ x, u x ^ 2 ∂μ) _ at hL
  rw [← he,integral_add_square hg hp] at hL
  intro r hr
  filter_upwards [hL ((∫ x, g x ^ 2 ∂μ) + (∫ x, φ x ^ 2 ∂μ) + 2*r)
    (by linarith only [hr])] with n hn
  rw [integral_add_square (hf n) hp] at hn
  linarith only [hn,hB n]

/-- Almost everywhere convergence and contraction against the limit imply weak
convergence on any measure space. -/
theorem weak_of_contraction (hg : MemLp g 2 μ) (hf : ∀ n, MemLp (f n) 2 μ)
    (hB : ∀ n, (∫ x, f n x ^ 2 ∂μ) ≤ ∫ x, g x ^ 2 ∂μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Weak μ f g := by
  refine ⟨hf,hg,fun ψ hψ => tendsto_order.2 ⟨test_lower hg hf hB ht hψ,?_⟩⟩
  intro r hr
  have hl := test_lower hg hf hB ht hψ.neg
  have he (u : X → ℝ) : (∫ x, u x * (-ψ) x ∂μ) = -(∫ x, u x * ψ x ∂μ) := by
    simp only [Pi.neg_apply,mul_neg,integral_neg]
  simp_rw [he] at hl
  exact (hl _ (neg_lt_neg hr)).mono fun _ hn => neg_lt_neg_iff.mp hn

end BoltzmannBlowup.Fluid.LerayEntropy
