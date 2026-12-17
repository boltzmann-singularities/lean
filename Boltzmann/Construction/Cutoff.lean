module

public import Boltzmann.Construction.Advance
public import Boltzmann.Construction.Orders

/-!
# Uniform propagation in the cutoff case

Cutoff part of Proposition 3 (`prop:uniform`). First close order zero by an
integral bootstrap. Every higher order has only two highest-order terms, with the
same coefficient, while the commutator remainder uses strictly lower orders. The
smallness threshold therefore does not shrink with order.

Main declarations
* `Cutoff.order_step`
* `Cutoff.uniform`
-/

@[expose] public section
noncomputable section
namespace Boltzmann
namespace Cutoff

open MeasureTheory Set Uniqueness KernelExpr

variable {p γ s ε ε₀ T t B C D M : ℝ} {A : AngularLaw s false}
variable {n : ℕ} {U : WordConstants} {f : Gas}

/-- One constant for the two leading bilinear terms at all phase orders. -/
def Leading (p γ s : ℝ) (A : AngularLaw s false) (C : ℝ) : Prop :=
  ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas} {U : WordConstants}, Development p γ s A U ε n T f →
  ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) T → t ≠ 1 →
  ∀ (I J : List TransportField) {B D : ℝ}, 0 ≤ B → 0 ≤ D →
    SliceBound p t B (word I f) → SliceBound p t D (word J f) →
    SourceBound p (collisionWeight p γ s A) t (C * B * D)
      (regularQ γ (A.μn n) n 0 (word I f) (word J f))

/-- In the cutoff case the second argument needs no extra derivatives. -/
theorem exists_leading (hp : Parameters p γ s false) (A : AngularLaw s false) :
    ∃ C : ℝ, 0 < C ∧ Leading p γ s A C := by
  obtain ⟨C,hC,h⟩ := regularQ_bilinear hp A 0
  refine ⟨C,hC,?_⟩
  intro ε n T f U hf t ht ht' I J B D hB hD hb hd
  apply h (A.μn_le n) (Nat.cast_pos.mpr hf.index) ⟨ht.1,ht.2.trans hf.endpoint.2⟩
    (fun _ => ht') hB hD hb (word_contDiff (hf.smooth.smooth _ ht) J)
  intro L hL
  have he : L = [] := by simpa using hL
  exact he.symm ▸ hd

/-- Order zero closes by a strict improvement from 4Mε to 2Mε. -/
theorem order_zero (hb : LineBound (collisionWeight p γ s A) B)
    (hC : 0 < C) (hc : Leading p γ s A C) (hM : 0 < M) (hU : U [] ≤ M)
    (h : Development p γ s A U ε n T f) (hsmall : 16 * C * M * B * ε ≤ 1) :
    ∀ t ∈ Icc (0 : ℝ) T, SliceBound p t (2 * M * ε) f := by
  have hε := h.amplitude
  let D := 4 * M * ε
  have hD : 0 < D := by unfold D; positivity
  have he : 2 * M * ε = D/2 := by unfold D; ring
  rw [he]
  have h₀ := mul_le_mul_of_nonneg_right hU hε.le
  apply h.bootstrap [] hD ((h.initial []).mono (by linarith [mul_pos hM hε]))
  intro t ht hstep
  have hs : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 →
      SourceBound p (collisionWeight p γ s A) u (C*D*D) (commutedSource γ A n [] f) := by
    intro u hu hu'
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1.le,hu.2.le.trans ht.2⟩
    exact hc h huT hu' [] [] hD.le hD.le
      (hstep u (Ioo_subset_Icc_self hu)) (hstep u (Ioo_subset_Icc_self hu))
  apply (h.advance [] ht hb (by positivity : 0 ≤ C*D*D) hs).mono
  unfold D
  linarith only [h₀, mul_le_mul_of_nonneg_right hsmall (mul_pos hM hε).le]

/-- Any one higher order closes with the same smallness parameter as
order zero, since the principal terms carry the same bilinear constant. -/
theorem order_step (hB : 0 < B) (hb : LineBound (collisionWeight p γ s A) B)
    (hC : 0 < C) (hc : Leading p γ s A C) (hM : 0 < M)
    (h : Development p γ s A U ε n T f) (hsmall : 16 * C * M * B * ε ≤ 1) (he₁ : ε ≤ 1)
    (h₀ : ∀ t ∈ Icc (0 : ℝ) T, SliceBound p t (2 * M * ε) f)
    {I : List TransportField} (hI : I ≠ []) (hD : 0 ≤ D)
    (hr : ∀ u ∈ Icc (0 : ℝ) T, u ≠ 1 →
      SourceBound p (collisionWeight p γ s A) u (D * ε ^ 2)
        ((remainder 0 I).eval (regularQ γ (A.μn n) n) f f))
    {P : ℝ} (hP : 0 < P) (hU : U I + D * B ≤ P) :
    ∀ t ∈ Icc (0 : ℝ) T, SliceBound p t (2 * P * ε) (word I f) := by
  have hε := h.amplitude
  let R := 4 * P * ε
  let L := 2 * M * ε
  have hR : 0 < R := by unfold R; positivity
  have hL : 0 < L := by unfold L; positivity
  have he : 2 * P * ε = R/2 := by unfold R; ring
  rw [he]
  apply h.bootstrap I hR
  · apply (h.initial I).mono
    have hu : U I ≤ P := (le_add_of_nonneg_right (mul_nonneg hD hB.le)).trans hU
    linarith [mul_le_mul_of_nonneg_right hu hε.le, mul_pos hP hε]
  intro t ht hstep
  have hs : ∀ u ∈ Ioo (0 : ℝ) t, u ≠ 1 →
      SourceBound p (collisionWeight p γ s A) u (C*R*L + C*L*R + D*ε^2)
        (commutedSource γ A n I f) := by
    intro u hu hu'
    have huT : u ∈ Icc (0 : ℝ) T := ⟨hu.1.le,hu.2.le.trans ht.2⟩
    have htop := hstep u (Ioo_subset_Icc_self hu)
    have hlow := h₀ u huT
    have h₁ := hc h huT hu' I [] hR.le hL.le htop hlow
    have h₂ := hc h huT hu' [] I hL.le hR.le hlow htop
    rw [commutedSource, expand, ite_eq_right hI]
    exact (h₁.add h₂).add (hr u huT hu')
  apply (h.advance I ht hb (by positivity : 0 ≤ C*R*L + C*L*R + D*ε^2) hs).mono
  unfold R L
  linarith only [mul_le_mul_of_nonneg_right hU hε.le,
    mul_le_mul_of_nonneg_right hsmall (mul_pos hP hε).le,
    mul_le_mul_of_nonneg_right he₁ (show 0 ≤ D*B*ε by positivity)]

/-- Strong induction on the length of each individual word. -/
theorem all_orders (hp : Parameters p γ s false)
    (hB : 0 < B) (hb : LineBound (collisionWeight p γ s A) B)
    (hC : 0 < C) (hc : Leading p γ s A C) (hM : 0 < M) (hU : U [] ≤ M)
    (hsmall : 16 * C * M * B * ε₀ ≤ 1) (he₁ : ε₀ ≤ 1) :
    UniformEstimates p γ s A U ε₀ := by
  have hs {ε : ℝ} (hε : ε ≤ ε₀) : 16 * C * M * B * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_left hε (by positivity)).trans hsmall
  intro I
  induction I using WellFounded.induction (measure (fun I : List TransportField => I.length)).wf with
  | h I ih =>
    by_cases hI : I = []
    · subst I
      exact ⟨2*M,by positivity,fun {_ _ _ _} h hε => order_zero hb hC hc hM hU h (hs hε)⟩
    have hlow (J : List TransportField) (hJ : J.length ≤ (remainder 0 I).depth) :
        UniformWord p γ s A U ε₀ J :=
      ih J (hJ.trans_lt (depth_remainder 0 I hI))
    obtain ⟨D,hD,hd⟩ := uniformWord_through hlow
    obtain ⟨K,hK,hk⟩ := (remainder 0 I).source_bound hp A
    let P := 1 + |U I| + (K * D^2) * B
    have hP : 0 < P := by unfold P; positivity
    refine ⟨2*P, by positivity, ?_⟩
    intro ε n T f h hε
    have h₀ := order_zero hb hC hc hM hU h (hs hε)
    apply order_step hB hb hC hc hM h (hs hε) (hε.trans he₁) h₀ hI
      (by positivity : 0 ≤ K * D^2) _ hP
    · unfold P
      linarith [le_abs_self (U I)]
    · intro t ht ht'
      have hb' := hd h hε t ht
      have hε' := h.amplitude
      rw [mul_assoc K, ← mul_pow]
      exact hk h ht ht' (by positivity) (by simpa using hb')

/-- Cutoff conclusion of the a priori part of `prop:uniform`, including
the single common threshold for derivatives of arbitrary order. -/
theorem uniform (hp : Parameters p γ s false) (A : AngularLaw s false)
    (U : WordConstants) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ UniformEstimates p γ s A U ε₀ := by
  obtain ⟨B,hB,hb⟩ := line_collisionWeight hp A
  obtain ⟨C,hC,hc⟩ := exists_leading hp A
  let M := 1 + |U []|
  have hM : 0 < M := by unfold M; positivity
  let ε₀ := min 1 (1 / (16 * C * M * B))
  have hε₀ : 0 < ε₀ := by unfold ε₀; positivity
  have hs : 16 * C * M * B * ε₀ ≤ 1 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  exact ⟨ε₀,hε₀,all_orders hp hB hb hC hc hM
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) hs (min_le_left _ _)⟩

end Cutoff
end Boltzmann
