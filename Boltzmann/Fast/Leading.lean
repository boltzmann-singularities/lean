module

public import Boltzmann.Geometry.Principal
public import Boltzmann.Angular.WordBarrier

/-!
# Combining the two leading terms at every order

Section 4, `eq:bootstrap`. We use the vector containing *all* words of
length at most m, at the base step and at higher orders. This simplifies
the induction and still gives a uniform constant. The principal term
acts on the full vector. In the reversed term we zero the component of
the empty word, because the order-zero equation occurs only once.

Equation (4.9) (`eq:bootstrap`). See `Noncutoff.Leading` and `Noncutoff.leading`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Noncutoff

open MeasureTheory Set Geometry KernelExpr
open scoped ContDiff

/-- The second leading term in the noncutoff commuted equation, from
the vector version of the bilinear estimate. -/
def Reversed (p γ s : ℝ) (A : AngularLaw s true) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} [Fintype ι] {n : ℕ}, 0 < n →
    ∀ {t M K ε Cf : ℝ} {x v : Vel} {f : Gas} {G : ι → Vel → ℝ},
    t ∈ Icc (0 : ℝ) 2 → t ≠ 1 → 0 < M → 0 < K → 0 < ε → K * ε ≤ 1 → 0 ≤ Cf →
    ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) → SliceThrough p t Cf 2 f →
    (∀ i, Continuous (G i)) →
    (∀ w, ‖pack G w‖ ≤ barrier p (eta p γ s) M K ε t x w) →
    let B := barrier p (eta p γ s) M K ε t x v
    (∑ i, 2 * G i v * carleman (radialApprox γ n) (A.μn n) (G i) (f t x) v) ≤
    C * Cf * E (eta p γ s) t x v * B ^ 2

/-- The coefficient multiplying the collision in reverse order. -/
def active (I : List TransportField) (g : Vel → ℝ) : Vel → ℝ :=
  if I = [] then 0 else g

/-- Remainder of the source after the leading terms, zero at order zero. -/
def rest (γ : ℝ) {s : ℝ} (A : AngularLaw s true) (n : ℕ) (I : List TransportField)
    (f : Gas) : Gas :=
  if I = [] then 0 else (remainder 0 I).eval (regularQ γ (A.μn n) n) f f

/-- All words needed in the comparison at order m. -/
abbrev Block (m : ℕ) := ↥(wordsLE m)

/-- Vector of the actual commuted values on a velocity slice. -/
def entries (m : ℕ) (f : Gas) (t : ℝ) (x : Vel) (i : Block m) : Vel → ℝ :=
  word i.val f t x

variable {m n : ℕ} {t p γ s M K ε L T : ℝ} {A : AngularLaw s true} {U : WordConstants}
    {x v : Vel} {f : Gas}

/-- Full comparison hypothesis for the current order. -/
def Compared (p γ s M K ε t : ℝ) (m : ℕ) (f : Gas) : Prop :=
  ∀ x v, ‖pack (entries m f t x) v‖ ≤ barrier p (eta p γ s) M K ε t x v

/-- Continuity of each component of a commuted vector. -/
theorem continuous_entries (hf : ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2))
    (x : Vel) (i : Block m) : Continuous (entries m f t x i) :=
  (word_contDiff hf i.val).continuous.comp (continuous_const.prodMk continuous_id)

/-- Omitting the order-zero component only decreases the norm. -/
theorem norm_active (G : Block m → Vel → ℝ) (v : Vel) :
    ‖pack (fun i => active i.val (G i)) v‖ ≤ ‖pack G v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [EuclideanSpace.norm_sq_eq, pack_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [active]
  split
  · simpa using sq_nonneg (G i v)
  · exact le_rfl

/-- Exact splitting of a tested component, including the empty word. -/
theorem split_test (γ : ℝ) (A : AngularLaw s true) (n : ℕ) (I : List TransportField)
    (f : Gas) (t : ℝ) (x v : Vel) :
    let g := word I f t x
    let Q := carleman (radialApprox γ n) (A.μn n)
    2 * g v * commutedSource γ A n I f t x v =
      2 * g v * Q (f t x) g v +
      2 * active I g v * Q (active I g) (f t x) v +
      2 * g v * rest γ A n I f t x v := by
  by_cases hI : I = []
  · simp [commutedSource, expand, eval, hI, active, rest, regularQ_zero]
  · simp only [commutedSource, expand, eval, hI, ↓reduceIte, active, rest, word_nil,
      Pi.add_apply, regularQ_zero]
    ring

/-- The leading contributions have constants independent of the order.
The remaining tested sum is left unchanged for the absorption argument. -/
def Leading (p γ s : ℝ) (A : AngularLaw s true) (C D : ℝ) (n : ℕ) : Prop :=
  ∀ {m : ℕ} {t M K ε Cf : ℝ} {f : Gas}, t ∈ Icc (0 : ℝ) 2 → t ≠ 1 →
    0 < M → 0 < K → 0 < ε → K * ε ≤ 1 → 0 ≤ Cf →
    ContDiff ℝ ∞ (fun z : Vel × Vel => f t z.1 z.2) → (∀ y w, 0 ≤ f t y w) →
    SliceThrough p t Cf 2 f → Compared p γ s M K ε t m f → ∀ x v,
    let G := entries m f t x
    let B := barrier p (eta p γ s) M K ε t x v
    (∑ i, 2 * G i v * commutedSource γ A n i.val f t x v) +
      dissipation γ (A.μn n) n (f t x) G x v ≤
    C * Cf * E (eta p γ s) t x v * B ^ 2 + D * Cf * (B ^ 2 - ‖pack G v‖ ^ 2) +
      (∑ i, 2 * G i v * rest γ A n i.val f t x v)

private theorem leading_sum {P R C D X Y B J F G : ℝ}
    (hP : P + J ≤ C * F * Y * B ^ 2 + G) (hR : R ≤ D * F * Y * B ^ 2) :
    P + R + X + J ≤ (C + D) * F * Y * B ^ 2 + G + X := by
  linarith only [hP, hR]

/-- Joint estimate for the two directions of the leading collision. -/
theorem leading (hp : Parameters p γ s true) (A : AngularLaw s true)
    (hr : Reversed p γ s A) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∃ D : ℝ, 0 ≤ D ∧ Leading p γ s A C D n := by
  obtain ⟨C,hC,hc⟩ := noncutoff_principal hp A
  obtain ⟨R,hR,hr⟩ := hr
  refine ⟨C + R, add_pos hC hR, fun n hn => ?_⟩
  obtain ⟨D,hD,hd⟩ := hc n hn
  refine ⟨D, hD, ?_⟩
  intro m t M K ε Cf f ht ht' hM hK hε hκ hCf hf h₀ hb hG x v G B
  have hcont (i : Block m) : Continuous (G i) := continuous_entries hf x i
  have hsub (i : Block m) : Continuous (active i.val (G i)) := by
    rw [active]
    split
    · exact continuous_const
    · exact hcont i
  have hF : Continuous (f t x) := hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hn' (w : Vel) : f t x w ≤ Cf * W p t x w :=
    (le_abs_self _).trans (hb [] (Nat.zero_le _) x w)
  have h₁ := hd (ι := Block m) (f := f t x) (G := G) (x := x) (v := v) ht ht' hM hK hε hκ hCf hF (h₀ x) hn' hcont (hG x)
  have h₂ := hr (ι := Block m) hn (x := x) (v := v) (f := f)
    (G := fun i => active i.val (G i)) ht ht' hM hK hε hκ hCf hf hb hsub
    (fun w => (norm_active G w).trans (hG x w))
  let Q := carleman (radialApprox γ n) (A.μn n)
  have he (i : Block m) : 2 * G i v * commutedSource γ A n i.val f t x v =
      2 * G i v * Q (f t x) (G i) v +
      2 * active i.val (G i) v * Q (active i.val (G i)) (f t x) v +
      2 * G i v * rest γ A n i.val f t x v :=
    split_test γ A n i.val f t x v
  simp only [he, Finset.sum_add_distrib]
  exact leading_sum h₁ h₂

end Boltzmann.Noncutoff
