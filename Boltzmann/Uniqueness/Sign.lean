module

public import Boltzmann.Uniqueness.Profiles
public import Boltzmann.Collision.Carleman
public import Boltzmann.Angular.Integral

/-!
# The comparison inequality in scattering variables

In §6 positivity is used at a contact, where the two loss terms
agree exactly. We compare four absolutely integrable expressions
before removing the hard angular truncation. The proof also handles
the cutoff case by choosing the signed difference itself as B.

Section 6 (`sec:consequences`). See `Uniqueness.scattering_comparison` and
`Uniqueness.collision_comparison`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open MeasureTheory Set Filter Topology

/-- Signed difference of two velocity profiles. -/
def signed (ι : ℝ) (g f : Vel → ℝ) : Vel → ℝ := fun z => ι * (g z - f z)

variable {γ s p q t ι A B C D : ℝ} {N : Bool} {μ : Measure ℝ}
    {f g H : Vel → ℝ} {v x : Vel} {a : ℝ → ℝ}

private theorem pointwise_comparison (ha : ∀ r, 0 ≤ r → 0 ≤ a r)
    (hg : ∀ z, 0 ≤ g z) (he : signed ι g f v = H v) (hle : ∀ z, signed ι g f z ≤ H z)
    (p : CollisionPoint) :
    ι * ((gainIn a g g v - lossIn a g g v) p - (gainIn a f f v - lossIn a f f v) p) ≤
      (gainIn a g H v - lossIn a g H v) p +
        (gainIn a (signed ι g f) f v - lossIn a (signed ι g f) f v) p := by
  let d := before v p
  have hgain : ι * (gainIn a g g v p - gainIn a f f v p) ≤
      gainIn a g H v p + gainIn a (signed ι g f) f v p := by
    calc
      _ = gainIn a g (signed ι g f) v p + gainIn a (signed ι g f) f v p := by
        simp only [gainIn, gainTest, signed]
        ring
      _ ≤ _ := add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle d.2.2.1) (hg d.2.2.2))
          (ha d.1 (norm_nonneg _))) le_rfl
  have hloss : ι * (lossIn a g g v p - lossIn a f f v p) =
      lossIn a g H v p + lossIn a (signed ι g f) f v p := by
    simp only [lossIn, ← he, signed]
    ring
  simp only [Pi.sub_apply]
  linarith only [hgain, hloss]

/-- Finite angular comparison with the two signed mixed terms. -/
theorem scattering_comparison [SFinite μ] (ha : Measurable a) (hr : ∀ r, 0 ≤ r → 0 ≤ a r)
    (hf : Measurable f) (hg : Measurable g) (hH : Measurable H) (hn : ∀ z, 0 ≤ g z)
    (he : signed ι g f v = H v) (hle : ∀ z, signed ι g f z ≤ H z)
    (hgg : FiniteScattering a μ g g v) (hff : FiniteScattering a μ f f v)
    (hgH : FiniteScattering a μ g H v) (hhf : FiniteScattering a μ (signed ι g f) f v) :
    ι * (scatteringIntegral a μ g g v - scatteringIntegral a μ f f v) ≤
      scatteringIntegral a μ g H v + scatteringIntegral a μ (signed ι g f) f v := by
  have hh : Measurable (signed ι g f) := measurable_const.mul (hg.sub hf)
  have hint {u z : Vel → ℝ} (hu : Measurable u) (hz : Measurable z)
      (h : FiniteScattering a μ u z v) :
      Integrable (gainIn a u z v - lossIn a u z v) (angularVolume v μ) :=
    (h.integrable_parts ha hu hz).1.sub (h.integrable_parts ha hu hz).2
  rw [scatteringIntegral_eq_integral ha hg hg hgg, scatteringIntegral_eq_integral ha hf hf hff,
    scatteringIntegral_eq_integral ha hg hH hgH, scatteringIntegral_eq_integral ha hh hf hhf,
    ← integral_sub (hint hg hg hgg) (hint hf hf hff), ← integral_const_mul,
    ← integral_add (hint hg hH hgH) (hint hh hf hhf)]
  exact integral_mono (((hint hg hg hgg).sub (hint hf hf hff)).const_mul ι)
    ((hint hg hH hgH).add (hint hh hf hhf)) (pointwise_comparison hr hn he hle)

/-- All truncations have a common upper bound, so the comparison
survives passage to the original angular law. -/
theorem collision_comparison {L : AngularLaw s N} {Qf Qg : ℝ}
    (hp : Parameters q γ s N)
    (hf : Profile q t x A f) (hg : Profile q t x B g)
    (hH : Profile q t x C H) (hh : Profile q t x D (signed ι g f))
    (hn : ∀ z, 0 ≤ g z) (he : signed ι g f v = H v) (hle : ∀ z, signed ι g f z ≤ H z)
    (hgc : HasCollision γ L.μ g v Qg) (hfc : HasCollision γ L.μ f v Qf)
    {c₁ c₂ : ℝ}
    (h₁ : ∀ b : ℝ, 0 < b → |carleman (fun r => r ^ γ) (L.μ.restrict (Icc b 1)) g H v| ≤ c₁)
    (h₂ : ∀ b : ℝ, 0 < b →
      |carleman (fun r => r ^ γ) (L.μ.restrict (Icc b 1)) (signed ι g f) f v| ≤ c₂) :
    ι * (Qg - Qf) ≤ c₁ + c₂ := by
  apply le_of_tendsto ((hgc.2.sub hfc.2).const_mul ι)
  filter_upwards [eventually_mem_nhdsWithin] with b hb
  have : IsFiniteMeasure (L.μ.restrict (Icc b 1)) :=
    isFiniteMeasure_restrict.mpr (L.finite_outer_closed hb).ne
  have hgH := hg.finite (μ := L.μ.restrict (Icc b 1)) hH hp v
  have hhf := hh.finite (μ := L.μ.restrict (Icc b 1)) hf hp v
  have ha : Measurable (fun r : ℝ => r ^ γ) := by fun_prop
  refine (scattering_comparison ha (fun _ hr => Real.rpow_nonneg hr _) hf.continuous.measurable
    hg.continuous.measurable hH.continuous.measurable hn he hle
    (hgc.1 b hb) (hfc.1 b hb) hgH hhf).trans ?_
  rw [scatteringIntegral_eq_carleman ha hg.continuous.measurable hH.continuous.measurable hgH,
    scatteringIntegral_eq_carleman ha hh.continuous.measurable hf.continuous.measurable hhf]
  exact add_le_add ((le_abs_self _).trans (h₁ b hb)) ((le_abs_self _).trans (h₂ b hb))

end Boltzmann.Uniqueness
