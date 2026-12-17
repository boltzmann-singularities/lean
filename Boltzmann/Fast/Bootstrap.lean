module

public import Boltzmann.Fast.Absorb

/-!
# Closing the noncutoff induction in Proposition 3

First close the comparison through order two. This fixes the bound
used in both leading terms at every subsequent order. A commutator
constant R at any higher order is absorbed by increasing M, since it
only enters as R / M. Consequently the coefficient of the barrier
and the upper threshold on ε are chosen once for all derivative orders.

Equation (4.9) (`eq:bootstrap`). See `Noncutoff.higher` and `uniform_noncutoff`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
namespace Noncutoff

open Set Geometry

variable {m n : ℕ} {t p γ s M K ε L T C D R B H : ℝ}
    {A : AngularLaw s true} {U : WordConstants} {f : Gas}

/-- A barrier large enough for all initial values through order m. -/
def initialSize (m : ℕ) (U : WordConstants) : ℝ := 2 * ∑ i : Block m, |U i.val|

/-- The initial comparison size is nonnegative. -/
theorem initialSize_nonneg (m : ℕ) (U : WordConstants) : 0 ≤ initialSize m U :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem bootstrap_scalar {P Q J E S X : ℝ}
    (hε : 0 < ε) (hE : 0 ≤ E) (hB : C * H + (R / M + Real.exp 9 ^ 2) ≤ B)
    (h₁ : P + J ≤ C * (H * ε) * E * S ^ 2 + D * (H * ε) * X + Q)
    (h₂ : Q ≤ J + (R / M + Real.exp 9 ^ 2) * ε * E * S ^ 2) :
    P ≤ B * ε * E * S ^ 2 + D * (H * ε) * X := by
  have h := mul_le_mul_of_nonneg_right hB (show 0 ≤ ε * E * S ^ 2 by positivity)
  linarith only [h, h₁, h₂]

/-- The order-m comparison, assuming the required lower estimates under
the comparison hypothesis. This form includes the base case m = 2. -/
theorem compare (hf : Development p γ s A U ε n T f)
    (h₁ : Leading p γ s A C D n) (h₂ : Absorbed p γ s A m L R)
    (hD : 0 ≤ D) (hH : 0 < H) (hM : 0 < M) (hB : 0 ≤ B)
    (hsmall : comparisonStrength B (eta p γ s) * ε ≤ 1)
    (hinit : initialSize m U ≤ M)
    (hcoeff : C * H + (R / M + Real.exp 9 ^ 2) ≤ B)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      Compared p γ s M (comparisonStrength B (eta p γ s)) ε t m f →
      SliceThrough p t (H * ε) 2 f ∧ SliceThrough p t (L * ε) (max 2 (m-1)) f) :
    ∀ t ∈ Icc (0 : ℝ) T, SliceThrough p t (M * Real.exp 9 * ε) m f := by
  have hε := hf.amplitude
  have hK := comparisonStrength_pos hB hf.params.eta_lt_one
  have hD' : 0 ≤ D * (H * ε) := by positivity
  have hc := hf.compare_words (fun i : Block m => i.val) hM hB hD' hsmall hinit
  suffices he : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Block m,
      SliceBound p t (M * Real.exp 9 * ε) (word i.val f) from
    fun t ht I hI => he t ht ⟨I,(mem_wordsLE _ _).mpr hI⟩
  apply hc
  intro t ht ht' V hG x v
  have htT := Ioo_subset_Icc_self ht
  have ht₂ : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1.le, ht.2.le.trans hf.endpoint.2⟩
  obtain ⟨h₀, hlow⟩ := hb t htT hG
  have hs := hf.smooth.smooth t htT
  have hn := hf.nonneg t htT
  have hu := h₁ (m := m) ht₂ ht' hM hK hε hsmall (mul_pos hH hε).le hs hn h₀ hG x v
  have hv := h₂ hf.index ht₂ ht' hM hK hε hsmall hs hn hlow hG x v
  exact bootstrap_scalar hε (zero_le_one.trans (one_le_E _ _ _ _)) hcoeff hu hv

/-- The very same initial estimates and gain coefficient are valid all
the way through each order. -/
def Through (p γ s : ℝ) (A : AngularLaw s true) (U : WordConstants)
    (ε₀ : ℝ) (m : ℕ) : Prop :=
  ∀ I : List TransportField, I.length ≤ m → UniformWord p γ s A U ε₀ I

/-- Comparison for orders above two, with the same strength B and
the same through-two constant H as at the initial step. -/
theorem higher (hp : Parameters p γ s true)
    (h₁ : ∀ n : ℕ, 0 < n → ∃ D : ℝ, 0 ≤ D ∧ Leading p γ s A C D n)
    (hr : Remainder p γ s A) (hH : 0 < H) (hB : 0 ≤ B)
    (hcoeff : C * H + (1 + Real.exp 9 ^ 2) ≤ B)
    (h₀ : ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas}, Development p γ s A U ε n T f →
      ε ≤ 1 / comparisonStrength B (eta p γ s) →
      ∀ t ∈ Icc (0 : ℝ) T, SliceThrough p t (H * ε) 2 f) (m : ℕ) :
    Through p γ s A U (1 / comparisonStrength B (eta p γ s)) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m ≤ 2
    · intro I hI
      exact ⟨H,hH,fun hf hε t ht => h₀ hf hε t ht I (hI.trans hm)⟩
    obtain ⟨L,hL,hb⟩ := uniformWord_through (ih (max 2 (m-1)) (by omega))
    obtain ⟨R,hR,h₂⟩ := absorb hp hr (show 2 ≤ m by omega) hL
    let M := initialSize m U + R + 1
    have hM : 0 < M := by unfold M; linarith [initialSize_nonneg m U]
    have hinit : initialSize m U ≤ M := by unfold M; linarith
    have hsize : R / M ≤ 1 := (div_le_iff₀ hM).mpr (by unfold M; linarith [initialSize_nonneg m U])
    have hbound : C * H + (R / M + Real.exp 9 ^ 2) ≤ B :=
      (add_le_add_right (add_le_add_left hsize _) _).trans hcoeff
    intro I hI
    refine ⟨M * Real.exp 9, by positivity, ?_⟩
    intro ε n T f hf hε t ht
    obtain ⟨D,hD,hd⟩ := h₁ n hf.index
    have hs := (le_div_iff₀' (comparisonStrength_pos hB hp.eta_lt_one)).mp hε
    exact compare hf hd h₂ hD hH hM hB hs hinit hbound
      (fun r hr _ => ⟨h₀ hf hε r hr, hb hf hε r hr⟩) t ht I hI

end Noncutoff

open Noncutoff Set

/-- The noncutoff uniform word estimates in §4 (`prop:uniform`), with
one amplitude threshold independent of the regularisation and order. -/
theorem uniform_noncutoff {p γ s : ℝ} (hp : Parameters p γ s true)
    (A : AngularLaw s true) (U : WordConstants)
    (hrev : Reversed p γ s A) (hrem : Remainder p γ s A) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ UniformEstimates p γ s A U ε₀ := by
  obtain ⟨C,hC,h₁⟩ := leading hp A hrev
  let M := initialSize 2 U + 1
  let H := M * Real.exp 9
  have hM : 0 < M := by unfold M; linarith [initialSize_nonneg 2 U]
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨R,hR,h₂⟩ := absorb hp hrem (le_refl 2) hH
  let B := C * H + ((R / M + 1) + Real.exp 9 ^ 2)
  have hB : 0 ≤ B := by unfold B; positivity
  have hsmall := comparisonStrength_pos hB hp.eta_lt_one
  have h₀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas} (hf : Development p γ s A U ε n T f)
      (hε : ε ≤ 1 / comparisonStrength B (eta p γ s)) :
      ∀ t ∈ Icc (0 : ℝ) T, SliceThrough p t (H * ε) 2 f := by
    obtain ⟨D,hD,hd⟩ := h₁ n hf.index
    have hs := (le_div_iff₀' hsmall).mp hε
    apply Noncutoff.compare hf hd h₂ hD hH hM hB hs
      (show initialSize 2 U ≤ M by unfold M; linarith)
      (show C * H + (R / M + Real.exp 9 ^ 2) ≤ B by unfold B; linarith)
    intro t ht hG
    have ht₂ : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1,ht.2.trans hf.endpoint.2⟩
    have hb := hG.through hp.eta_lt_one ht₂ hM hsmall hf.amplitude hs
    exact ⟨hb,hb⟩
  refine ⟨_, one_div_pos.mpr hsmall, fun I =>
    higher hp h₁ hrem hH hB ?_ h₀ I.length I le_rfl⟩
  unfold B
  linarith [div_nonneg hR hM.le]

end Boltzmann
