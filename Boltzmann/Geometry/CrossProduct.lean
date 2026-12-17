module

public import Boltzmann.Geometry.CrossAbsorb
public import Boltzmann.Construction.CrossSplit
public import Boltzmann.Limit.CrossOrder

/-!
# The dissipative cross estimate for ordered transport fields

Section 4, Proposition 3, `eq:cross`. In order m−1 in the second entry of
the collision operator, use the first derivatives of this word as components
of the top-order vector. The dissipation coefficient is prescribed before
choosing the jump cutoff, the amplitude, or the vector.

Equation (4.8) (`eq:cross`). See `crossProduct_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open MeasureTheory Geometry Fixed Set
open scoped ContDiff

/-- The absolute cross product of a low first entry and a word of order
m−1 is absorbed by an arbitrary positive fraction of the dissipation plus
a cost that shrinks with a positive power of the jump cutoff. -/
theorem crossProduct_bound {p γ s : ℝ} (hp : Parameters p γ s true)
    {A : AngularLaw s true} {d K : ℝ} (hc : Compression A d K)
    {L ζ : ℝ} (hL : 0 < L) (hζ : 0 < ζ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ R : ℝ, 0 < R ∧
    ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/16 →
    ∀ {ι : Type*} [Fintype ι] {G : ι → Vel → ℝ} {n : ℕ} {M ε t : ℝ} {f : Gas} {x v : Vel}
      {m : ℕ} {I J : List TransportField}, I.length ≤ 1 → J.length + 1 = m →
      0 < n → 0 < M → 0 < ε → t ∈ Icc (0:ℝ) 2 → t ≠ 1 →
      ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) → (∀ y w, 0 ≤ f t y w) →
      SliceThrough p t (L * ε) 2 f →
      (∀ i, Continuous (G i)) → (∀ w, ‖pack G w‖ ≤ M * ε * W p t x w) →
      (∀ I : List TransportField, I.length = m → ∃ i, G i = word I f t x) →
      IntegralBound (crossProduct γ n (C * M * ε * W p t x v) (word I f t x) (word J f t x) v)
        (ζ * dissipation γ (A.μn n) n (f t x) G x v +
         R * δ ^ crossPower p γ s * M^2 * ε^3 * E (eta p γ s) t x v * W p t x v ^ 2)
        ((Fixed.sampleLaw (A.μn n)).restrict (crossSamples δ d x v)) := by
  have hp₀ : 0 ≤ p := by linarith [hp.p_gt]
  obtain ⟨S,hS,hs⟩ := word_segment hp₀
  obtain ⟨H,hH,hh⟩ := field_glaeser hp₀
  obtain ⟨P,hP,hp'⟩ := cross_moment hp A
  let C := max 1 S
  have hK := hc.pos
  have hC : 0 < C := hS.trans_le (le_max_right _ _)
  refine ⟨C, le_max_left _ _, (1 + S^2*K/ζ) * H * L * P * C^2, by positivity, ?_⟩
  intro δ hδ hδ' ι _ G n M ε t f x v m I J hI hJ hn hM hε ht ht' hf h₀ hlow hG hb hi
  have hbase : SliceBound p t (L * ε) f := hlow [] (by simp)
  have ht₀ := tail_of_slice hp₀ (mul_pos hL hε).le hbase x
  have hD (w : Vel) : ‖pack G w‖ ≤ M * ε :=
    (hb w).trans (mul_le_of_le_one_right (by positivity) (W_le_one hp₀ t x w))
  have hw := W_pos p t x v
  have hm (I : List TransportField) : Measurable (word I f t x) :=
    ((word_contDiff hf I).continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hg := hh (mul_pos hL hε) ht hf h₀ hlow I hI x
  have hmoment := hp' hδ d n hn t ht ht' x v

  have hr (u : Sample) (hu : ‖offset u‖ ≤ Geometry.L x v / 16) :
      |jumpRemainder (word J f t x) v u| ≤ C * M * ε * W p t x v *
        (‖offset u‖ / Geometry.L x v)^2 + (‖offset u‖ / Geometry.L x v) *
          ∫ a in Ioc (0:ℝ) 1, S * ‖pack G (v + a • offset u) - pack G v‖ := by
    apply (hs hJ (mul_pos hM hε) ht hf hG hb hi hu).trans
    refine add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ hw.le) (sq_nonneg _)) le_rfl
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hM.le) hε.le
  have hhf : Measurable (f t x) := hm []
  have hu := hc.absorb hp hn hδ' hζ (by positivity : 0 ≤ H * (L * ε))
    (by positivity : 0 ≤ C * M * ε * W p t x v) hS ht₀ hhf (h₀ x) hG hD (hm I)
    (fun z => (hg z).1) (fun z => (hg z).2) (measurable_jumpRemainder (hm J) v) hr hmoment
  exact hu.trans (le_of_eq (by ring))

end Boltzmann
