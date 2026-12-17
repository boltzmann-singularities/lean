module

public import Boltzmann.Limit.LowerOrder
public import Boltzmann.Limit.FieldSegment
public import Boltzmann.Limit.FieldGlaeser

/-!
# Top-order increments in the commutator remainder

At order N−1 on the second factor, all its first derivatives under
the commuting fields already occur in the chosen vector. Thus the
Taylor estimate for `eq:cross` uses the same dissipation as the
principal term.

Equation (4.8) (`eq:cross`). See `word_segment` and `KernelExpr.Absorbed.remainder_bound`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Geometry
open scoped ContDiff

universe u

variable {p γ s L : ℝ} {A : AngularLaw s true} {m : ℕ}
variable {ι : Type*} {G : ι → Vel → ℝ} {t : ℝ} {f : Gas} {x : Vel}

/-- Each first field on a word of length m−1 is one component of the
top-order vector, with the same index at the two velocities. -/
theorem field_increment_of_words [Fintype ι]
    (hi : ∀ I : List TransportField, I.length = m → ∃ i, G i = word I f t x)
    {J : List TransportField} (hJ : J.length + 1 = m) (Z : TransportField) (w v : Vel) :
    |Z.act (word J f) t x w - Z.act (word J f) t x v| ≤ ‖pack G w - pack G v‖ := by
  obtain ⟨i, he⟩ := hi (Z :: J) hJ
  have h := PiLp.norm_apply_le (pack G w - pack G v) i
  simpa only [PiLp.sub_apply, pack_apply, he, word_cons, Real.norm_eq_abs] using h

/-- The segment estimate for an actual word of length m−1. The pointwise
first derivatives are read from the same vector as the increments. -/
theorem word_segment (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {G : ι → Vel → ℝ} {M t : ℝ}
      {f : Gas} {x v q : Vel} {m : ℕ} {J : List TransportField}, J.length + 1 = m →
      0 < M → t ∈ Icc (0:ℝ) 2 →
      ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) →
      (∀ i, Continuous (G i)) → (∀ w, ‖pack G w‖ ≤ M * W p t x w) →
      (∀ I : List TransportField, I.length = m → ∃ i, G i = word I f t x) →
      ‖q‖ ≤ Geometry.L x v / 16 →
      |word J f t x (v+q) - word J f t x v - fderiv ℝ (word J f t x) v q| ≤
        C * M * W p t x v * (‖q‖ / Geometry.L x v)^2 +
        (‖q‖ / Geometry.L x v) * ∫ a in Ioc (0:ℝ) 1, C * ‖pack G (v + a • q) - pack G v‖ := by
  obtain ⟨C, hC, h⟩ := field_segment hp
  refine ⟨C, hC, ?_⟩
  intro ι _ G M t f x v q m J hJ hM ht hf hg hg' hi hq
  refine h hM ht (word_contDiff hf J) hg ?_ (fun Z w => field_increment_of_words hi hJ Z w v) hq
  intro Z w
  obtain ⟨i, he⟩ := hi (Z :: J) hJ
  simpa only [he, word_cons] using (abs_le_pack G w i).trans (hg' w)

/-- The two scalar estimates for orders N−2 and N−1 imply absorption
for every finite remainder, with all coefficients and multiplicities. -/
theorem KernelExpr.Absorbed.remainder_bound (hp : Parameters p γ s true)
    (hL : 0 < L)
    (cross : ∀ j I J, j + I.length ≤ 1 → J.length + 1 = m →
      KernelExpr.Absorbed.{u} p γ A m L (KernelExpr.term j I J))
    (K : List TransportField) (hK : K ≠ []) (hKm : K.length ≤ m) :
    KernelExpr.Absorbed.{u} p γ A m L (KernelExpr.remainder 0 K) := by
  refine KernelExpr.remainder_induction (P := KernelExpr.Absorbed.{u} p γ A m L) hK hKm ?_ ?_ ?_ ?_
  · exact fun j I J _ hI hJ => lower hp A hL j I J hI hJ
  · exact fun j I J hI _ hJ => cross j I J hI hJ
  · exact fun _ _ h₁ h₂ => h₁.add h₂
  · exact fun c _ h => h.smul c

end Boltzmann
