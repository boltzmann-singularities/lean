module

public import Boltzmann.Fast.Leading

/-!
# Summing all commutator remainders in the barrier estimate

For the noncutoff case of §4 (`eq:cross`, `eq:bootstrap`), each
commuted component is assigned a fraction of the dissipation. Summing
leaves a cost of the form R / M plus a universal constant. Only R
depends on the order and the preceding comparison constants.

Equation (4.8) (`eq:cross`). See `Noncutoff.Absorbed` and `Noncutoff.absorb`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Noncutoff

open Set Geometry
open scoped ContDiff

/-- Individual lower-order estimate resulting from the small-jump split. -/
def Remainder (p γ s : ℝ) (A : AngularLaw s true) : Prop :=
  ∀ {m : ℕ}, 2 ≤ m → ∀ {L ζ : ℝ}, 0 < L → 0 < ζ →
    ∀ K : List TransportField, K ≠ [] → K.length ≤ m →
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] {G : ι → Vel → ℝ}
      {n : ℕ} {M ε t : ℝ} {f : Gas} {x v : Vel} {b : ℝ},
      0 < n → 0 < M → 0 < ε → t ∈ Icc (0 : ℝ) 2 → t ≠ 1 →
      ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) → (∀ y w, 0 ≤ f t y w) →
      SliceThrough p t (L * ε) (max 2 (m-1)) f → SliceThrough p t (M * ε) m f →
      (∀ i, Continuous (G i)) → (∀ w, ‖pack G w‖ ≤ M * ε * W p t x w) →
      (∀ I : List TransportField, I.length = m → ∃ i, G i = word I f t x) →
      |b| ≤ M * ε * W p t x v →
      |2 * b * (KernelExpr.remainder 0 K).eval (regularQ γ (A.μn n) n) f f t x v| ≤
        ζ * dissipation γ (A.μn n) n (f t x) G x v +
        (C + ζ * M) * M * ε ^ 3 * E (eta p γ s) t x v * W p t x v ^ 2

variable {m n : ℕ} {t p γ s M K ε L : ℝ} {A : AngularLaw s true} {f : Gas}

/-- The barrier controls each word through the current order. -/
theorem Compared.through (h : Compared p γ s M K ε t m f) (hη : eta p γ s < 1)
    (ht : t ∈ Icc (0 : ℝ) 2) (hM : 0 < M) (hK : 0 < K) (hε : 0 < ε)
    (hκ : K * ε ≤ 1) : SliceThrough p t (M * Real.exp 9 * ε) m f := by
  intro I hI x v
  let i : Block m := ⟨I,(mem_wordsLE I m).mpr hI⟩
  exact ((abs_le_pack (entries m f t x) v i).trans (h x v)).trans
    (barrier_bounds hη hM.le hε.le hK.le hκ ht p x v).2

/-- Number-dependent split of the dissipation, always strictly positive. -/
def share (m : ℕ) : ℝ := 1 / ((Fintype.card (Block m) : ℝ) + 1)

/-- Each commutator can use a positive fraction of the main dissipation. -/
theorem share_pos (m : ℕ) : 0 < share m := by unfold share; positivity

/-- The selected fractions sum to at most the entire dissipation. -/
theorem sum_share (m : ℕ) : ∑ _i : Block m, share m ≤ 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, share, ← mul_div_assoc, mul_one]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private theorem absorb_sum {D M ε E W B : ℝ} (hD : 0 ≤ D) (hM : 0 < M)
    (hε : 0 < ε) (hE : 0 ≤ E) (hW : 0 ≤ W) (hB : M * ε * W ≤ B)
    (C R : Block m → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hR : ∀ i, R i ≤ share m * D + (C i + share m * (M * Real.exp 9)) *
      (M * Real.exp 9) * ε ^ 3 * E * W ^ 2) :
    ∑ i, R i ≤ D + ((∑ i, C i) * Real.exp 9 / M + Real.exp 9 ^ 2) * ε * E * B ^ 2 := by
  have hS := sum_share m
  have hA : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => hC i
  refine (Finset.sum_le_sum fun i _ => hR i).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
  refine add_le_add (mul_le_of_le_one_left hD hS) ?_
  calc
    _ ≤ ((∑ i, C i) + M * Real.exp 9) * (M * Real.exp 9) * ε ^ 3 * E * W ^ 2 := by
      gcongr (_ + ?_) * _ * _ * _ * _
      exact mul_le_of_le_one_left (by positivity) hS
    _ = ((∑ i, C i) * Real.exp 9 / M + Real.exp 9 ^ 2) * ε * E * (M * ε * W) ^ 2 := by
      field_simp
    _ ≤ _ := by gcongr

/-- The sum of all tested remainders, with the order-dependent loss R
divided by the as yet unchosen barrier multiplier M. -/
def Absorbed (p γ s : ℝ) (A : AngularLaw s true) (m : ℕ) (L R : ℝ) : Prop :=
  ∀ {n : ℕ} {t M K ε : ℝ} {f : Gas}, 0 < n → t ∈ Icc (0 : ℝ) 2 → t ≠ 1 →
    0 < M → 0 < K → 0 < ε → K * ε ≤ 1 →
    ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) → (∀ y w, 0 ≤ f t y w) →
    SliceThrough p t (L * ε) (max 2 (m-1)) f → Compared p γ s M K ε t m f → ∀ x v,
    let G := entries m f t x
    let B := barrier p (eta p γ s) M K ε t x v
    (∑ i, 2 * G i v * rest γ A n i.val f t x v) ≤
      dissipation γ (A.μn n) n (f t x) G x v +
      (R / M + Real.exp 9 ^ 2) * ε * E (eta p γ s) t x v * B ^ 2

/-- Choosing the dissipative shares before the commutator estimates
keeps the entire sum at or below the dissipation of the principal term. -/
theorem absorb (hp : Parameters p γ s true) (hr : Remainder p γ s A)
    (hm : 2 ≤ m) (hL : 0 < L) :
    ∃ R : ℝ, 0 ≤ R ∧ Absorbed p γ s A m L R := by
  choose! C hC hc using fun (i : Block m) (hi : i.val ≠ []) =>
    hr hm hL (share_pos m) i.val hi ((mem_wordsLE _ _).mp i.property)
  let D : Block m → ℝ := fun i => |C i|
  have hD (i) : 0 ≤ D i := abs_nonneg _
  have hsum : 0 ≤ ∑ i, D i := Finset.sum_nonneg fun i _ => hD i
  refine ⟨(∑ i, D i) * Real.exp 9, by positivity, ?_⟩
  intro n t M K ε f hn ht ht' hM hK hε hκ hf h₀ hb hG x v G B
  have hJ := dissipation_nonneg hn (h₀ x) γ (A.μn n) G x v
  have hE := zero_le_one.trans (one_le_E (eta p γ s) t x v)
  have hW := W_pos p t x v
  have hB := (barrier_bounds hp.eta_lt_one hM.le hε.le hK.le hκ ht p x v).1
  have hM' : 0 < M * Real.exp 9 := by positivity
  have ht'₁ := hG.through hp.eta_lt_one ht hM hK hε hκ
  have hG' (w : Vel) : ‖pack G w‖ ≤ M * Real.exp 9 * ε * W p t x w :=
    (hG x w).trans (barrier_bounds hp.eta_lt_one hM.le hε.le hK.le hκ ht p x w).2
  have ht'₂ (I : List TransportField) (hI : I.length = m) :
      ∃ i, G i = word I f t x := ⟨⟨I,(mem_wordsLE _ _).mpr hI.le⟩,rfl⟩
  refine absorb_sum hJ hM hε hE hW.le hB D
    (fun i => 2 * G i v * rest γ A n i.val f t x v) hD ?_
  intro i
  by_cases hi : i.val = []
  · have hS := share_pos m
    have hd := hD i
    rw [rest, ite_eq_left hi, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply, mul_zero]
    positivity
  have hu := hc i hi (G := G) (v := v) (b := G i v) hn hM' hε ht ht' hf h₀ hb ht'₁
    (continuous_entries hf x) hG' ht'₂ ((abs_le_pack G v i).trans (hG' v))
  rw [rest, ite_eq_right hi]
  refine ((le_abs_self _).trans hu).trans ?_
  rw [show D i = C i from abs_of_pos (hC i hi)]

end Boltzmann.Noncutoff
