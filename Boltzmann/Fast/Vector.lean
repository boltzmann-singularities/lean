module

public import Boltzmann.Construction.Dissipation
public import Boltzmann.Construction.Bilinear

/-!
# Dimension-independent leading term estimate

In §4 (`eq:bilin`) the terms with all differentiations in the first
slot have a common scalar angular factor. Projecting onto the vector of
collision values gives one scalar bilinear estimate. In particular the
bound for the sum in `eq:bootstrap` does not grow with the number of
words.

Equation (4.4) (`eq:bilin`). See `carleman_pack_sq` and `regularQ_vector`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open MeasureTheory Set Geometry
open scoped ContDiff RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- Pairing two lists of real velocity profiles. -/
theorem pack_inner (G F : ι → Vel → ℝ) (v w : Vel) :
    ⟪pack G v, pack F w⟫ = ∑ i, G i v * F i w := by
  simp [PiLp.inner_apply, pack, mul_comm]

/-- A dimension-independent bound when testing a term against the
vector containing all top-order commuted derivatives. -/
theorem pack_pair_le (G F : ι → Vel → ℝ) (v : Vel) :
    (∑ i, 2 * G i v * F i v) ≤ 2 * ‖pack G v‖ * ‖pack F v‖ := by
  simp only [mul_assoc, ← Finset.mul_sum, ← pack_inner]
  exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by norm_num)

/-- The squared vector norm as a scalar first-slot pairing. The identity
is stated for the total Bochner integral. A nonintegrable component has
zero coefficient in this pairing. -/
theorem carleman_pack_sq (a : ℝ → ℝ) (μ : Measure ℝ) (g : ι → Vel → ℝ)
    (h : Vel → ℝ) (v : Vel) :
    let Q := fun i => carleman a μ (g i) h
    ‖pack Q v‖ ^ 2 = carleman a μ (fun z => ∑ i, Q i v * g i z) h v := by
  intro Q
  let D := fun z => ∫ ρ, angularDifference a h v z ρ ∂μ
  have he (i : ι) : Q i v = ∫ z, g i z * D z := rfl
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun z => Q i v * (g i z * D z)) := by
    by_cases h : Integrable (fun z => g i z * D z)
    · exact h.const_mul _
    rw [he, integral_undef h]
    simp
  rw [← real_inner_self_eq_norm_sq, pack_inner]
  change _ = ∫ z, (∑ i, Q i v * g i z) * D z
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, ← he]

variable {p γ s : ℝ} {N : Bool}

/-- Vector form of the regularised bilinear estimate for the first
slot. The constant is chosen before the finite index set. -/
theorem regularQ_vector (hp : Parameters p γ s N) (A : AngularLaw s N) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} [Fintype ι] {μ : Measure ℝ}, μ ≤ A.μ →
      ∀ {n : ℝ}, 0 < n → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 2 → (k p γ s = 0 → t ≠ 1) →
      ∀ {Cg Ch : ℝ} {g : ι → Gas} {h : Gas}, 0 ≤ Cg → 0 ≤ Ch →
      (∀ x w, ‖pack (fun i => g i t x) w‖ ≤ Cg * W p t x w) →
      ContDiff ℝ ∞ (fun z : Vel × Vel => h t z.1 z.2) →
      (∀ I : List TransportField, I.length ≤ (if N then 2 else 0) →
        SliceBound p t Ch (word I h)) → ∀ x v,
      ‖pack (fun i => regularQ γ μ n j (g i) h t x) v‖ ≤
        C * Cg * Ch * collisionWeight p γ s A t x v * W p t x v := by
  obtain ⟨C, hC, hc⟩ := regularQ_bilinear hp A j
  refine ⟨C, hC, ?_⟩
  intro κ _ μ hμ n hn t ht ht' Cg Ch g h hg hh hb hs hZ x v
  let Q := fun i => regularQ γ μ n j (g i) h t x
  let G : Gas := fun u y w => ∑ i, Q i v * g i u y w
  have hG : SliceBound p t (‖pack Q v‖ * Cg) G := by
    intro y w
    rw [mul_assoc]
    have hi := abs_real_inner_le_norm (pack Q v) (pack (fun i => g i t y) w)
    rw [pack_inner] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (hb _ _) (norm_nonneg _))
  have hq : ‖pack Q v‖ ^ 2 = regularQ γ μ n j G h t x v :=
    carleman_pack_sq _ _ (fun i => g i t x) _ _
  have hE := zero_lt_one.trans_le (one_le_collisionWeight p γ s A t x v)
  have hW := W_pos p t x v
  rcases (norm_nonneg (pack Q v)).eq_or_lt with hz | hz
  · rw [← show ‖pack Q v‖ = ‖pack (fun i => regularQ γ μ n j (g i) h t x) v‖ from rfl, ← hz]
    positivity
  apply (mul_le_mul_iff_right₀ hz).mp
  change ‖pack Q v‖ * ‖pack Q v‖ ≤ _
  rw [← sq, hq]
  exact ((le_abs_self _).trans (hc hμ hn ht ht' (by positivity) hh hG hs hZ x v)).trans_eq
    (by ring)

end Boltzmann
