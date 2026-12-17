module

public import Boltzmann.Construction.Cross
public import Boltzmann.Construction.CrossMoments
public import Boltzmann.Construction.SegmentDissipation

/-!
# Absorbing the segment remainder under the regularised measure

Section 4, `eq:cross`. A Glaeser bound in the partner velocity and a
segment bound in the target velocity control the cross product. The
rescaling estimate is used with the same dissipation as the principal
inequality, including its sharp restriction in the jump variable.

Equation (4.8) (`eq:cross`). See `glaeser_weight` and `Compression.absorb`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Geometry Fixed Set

variable {p γ s t M d K δ B C F D ζ J : ℝ} {A : AngularLaw s true} {n : ℕ}
  {f g : Vel → ℝ} {x v : Vel} {ι : Type*} [Fintype ι] {G : ι → Vel → ℝ}

/-- Weighting both slots and the partner envelope by the same radial
factor preserves the precise Glaeser inequality. -/
theorem glaeser_weight {w a f g M : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hw : 0 ≤ w)
    (hg : |g| ≤ M * w) (hs : g ^ 2 ≤ M * w * f) :
    0 ≤ f * a ∧ 0 ≤ a * w ∧ |a * g| ≤ M * (a * w) ∧
      (a * g) ^ 2 ≤ M * (a * w) * (f * a) := by
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg ha, mul_left_comm M a]
    exact mul_le_mul_of_nonneg_left hg ha
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg a)).trans_eq (by ring)

/-- The cross estimate before substitution of the small moment bound.
The segment coefficient C enters only through the rescaled dissipation. -/
theorem Compression.absorb (h : Compression A d K) (hp : Parameters p γ s true)
    (hn : 0 < n) (hδ : δ ≤ 1/16) (hζ : 0 < ζ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hC : 0 < C)
    (hf : Tail p F f) (hm : Measurable f) (h₀ : ∀ z, 0 ≤ f z)
    (hG : ∀ i, Continuous (G i)) (hD : ∀ w, ‖pack G w‖ ≤ D)
    (hg : Measurable g) (h₁ : ∀ z, |g z| ≤ M * W p t x z)
    (h₂ : ∀ z, g z ^ 2 ≤ M * W p t x z * f z)
    {R : Sample → ℝ} (hR : Measurable R)
    (hr : ∀ u : Sample, ‖offset u‖ ≤ L x v / 16 →
      |R u| ≤ B * (‖offset u‖ / L x v) ^ 2 + (‖offset u‖ / L x v) *
        ∫ a in Ioc (0 : ℝ) 1, C * ‖pack G (v + a • offset u) - pack G v‖)
    (hJ : IntegralBound (fun u => radialApprox γ n ‖u.1‖ * W p t x (v+u.1) *
      (‖offset u‖ / L x v) ^ 2) J
      ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v))) :
    IntegralBound (fun u => B * |radialApprox γ n ‖u.1‖ * g (v+u.1)| * |R u|)
      (ζ * dissipation γ (A.μn n) n f G x v + (1 + C^2*K / ζ) * M * J * B ^ 2)
      ((sampleLaw (A.μn n)).restrict (crossSamples δ d x v)) := by
  let df := fun (a : ℝ) (u : Sample) => C * ‖pack G (v + a • offset u) - pack G v‖
  let q := fun u : Sample => ‖offset u‖ / L x v
  let ν := (sampleLaw (A.μn n)).restrict (crossSamples δ d x v)
  have hid (a : ℝ) (ha : a ∈ Ioc (0 : ℝ) 1) :=
    h.integral (x := x) (v := v) (C := C) hp hn hδ ha hf hm h₀ hG hD

  have hK := h.pos
  have hL := L_pos x v
  have ho := measurable_offset
  have ha : Measurable (radialApprox γ n) := measurable_radialWord γ n 0
  have hdf : Measurable (Function.uncurry df) := by
    have hh := (continuous_pack hG).measurable
    unfold Function.uncurry df
    fun_prop
  have : SFinite ν := by unfold ν sampleLaw; infer_instance
  have H := cross_taylor_absorption (μ := ν) (d := df) (q := q)
    (J := J) (D := dissipation γ (A.μn n) n f G x v)
    (f := fun u => f (v + u.1) * radialApprox γ n ‖u.1‖)
    (w := fun u => radialApprox γ n ‖u.1‖ * W p t x (v+u.1))
    (g := fun u => radialApprox γ n ‖u.1‖ * g (v+u.1))
    (K := C^2*K) (by positivity) hζ hM hB
    (Filter.Eventually.of_forall fun u => glaeser_weight
      (radialApprox_nonneg γ (Nat.cast_pos.mpr hn) (norm_nonneg u.1)) (h₀ _)
      (W_pos _ _ _ _).le (h₁ _) (h₂ _))
    (by fun_prop) (by unfold q; fun_prop) hdf hR.aestronglyMeasurable
  have hhR : ∀ᵐ u ∂ν, |R u| ≤ B * q u ^ 2 + |q u| *
      ∫ a in Ioc (0 : ℝ) 1, |df a u| := by
    filter_upwards [ae_restrict_mem (measurableSet_crossSamples δ d x v),
      ae_restrict_of_ae (ae_offset (A.ae_mem_n n))] with u hu ho'
    have hu' := smallSamples_subset hδ x v hu.1
    have he : ‖offset u‖ ≤ L x v / 16 := by rw [ho']; linarith [hu'.2]
    have hh (a : ℝ) : 0 ≤ df a u := mul_nonneg hC.le (norm_nonneg _)
    simp only [abs_of_nonneg (show 0 ≤ q u from div_nonneg (norm_nonneg _) hL.le),
      abs_of_nonneg (hh _)]
    exact hr u he
  obtain ⟨hi,hb⟩ := H hhR hJ.integrable hJ.le (fun a ha => (hid a ha).integrable)
    (fun a ha => (hid a ha).le)
  exact ⟨hi,hb⟩

end Boltzmann
