module

public import Boltzmann.Construction.Cutoff

/-!
# Existence on the full slab and uniform families

This finishes the continuation and time-derivative steps of Proposition 3
(`prop:uniform`) given the first estimate at every order. It applies
simultaneously to all amplitudes and truncation radii. The positive
regularisation indices in the sequence are 1, 2, 3, ….

Main declarations
* `UniformEstimates.regularized`
* `UniformEstimates.sequence`
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set MeasureTheory

variable {p γ s ε ε₀ : ℝ} {N : Bool} {A : AngularLaw s N}
variable {U : WordConstants} {g : Vel → Vel → ℝ} {n : ℕ}

/-- The a priori estimate required in the order-zero continuation theorem. -/
theorem UniformEstimates.continuation (hu : UniformEstimates p γ s A U ε₀)
    (hp : Parameters p γ s N) (hε : 0 < ε) (hs : ε ≤ ε₀) (hg : WeightedData p ε U g) :
    ∃ B : ℝ, 0 < B ∧ SliceBound p 0 B (fun _ => g) ∧ ∀ n : ℕ, 0 < n →
      RegularizedBound p B (radialApprox γ n) (A.μn n) g := by
  obtain ⟨C,hC,h⟩ := hu []
  let M := max C (U [])
  have hM : 0 < M := hC.trans_le (le_max_left _ _)
  refine ⟨M*ε, by positivity, (hg.bound []).mono
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le), ?_⟩
  intro n hn T hT f hf t ht
  have hd := hf.development hp hn hε (Ioc_subset_Icc_self hT) hg
  exact (h hd hs t ht).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)

/-- Genuine existence on the full closed slab at each positive cutoff. -/
theorem UniformEstimates.regularized (hu : UniformEstimates p γ s A U ε₀)
    (hp : Parameters p γ s N) (hε : 0 < ε) (hs : ε ≤ ε₀) (hg : WeightedData p ε U g)
    (hn : 0 < n) :
    ∃ f, Regularized p (radialApprox γ n) (A.μn n) g 2 f := by
  obtain ⟨B,hB,hb,h⟩ := hu.continuation hp hε hs hg
  have hQ := regularQ_smooth hp.p_gt hp.γ_gt hp.γ_le (Nat.cast_pos.mpr hn) (A.ae_mem_n n)
  exact exists_regularized hQ (fun F => regularQ_zero γ (A.μn n) n F F)
    (fun _ => radialApprox_nonneg γ (Nat.cast_pos.mpr hn)) hg.smooth.continuous hg.nonneg
    hB hb (h n hn)

/-- The middle assertion of `eq:uniform` follows at any fixed word by
using two more phase derivatives on the commutator expansion. -/
theorem UniformEstimates.transport (hu : UniformEstimates p γ s A U ε₀)
    (hp : Parameters p γ s N) (I : List TransportField) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} {n : ℕ} {T : ℝ} {f : Gas},
      Development p γ s A U ε n T f → ε ≤ ε₀ → ∀ t ∈ Ioo (0 : ℝ) T, t ≠ 1 → ∀ y v,
      DifferentiableAt ℝ (fun r => word I f r (y + r • v) v) t ∧
      |alongDerivative (word I f) t y v| ≤
        C * ε ^ 2 * collisionWeight p γ s A t (y + t • v) v * W p t (y + t • v) v := by
  let P := KernelExpr.expand 0 I
  obtain ⟨K,hK,hk⟩ := P.source_bound hp A
  obtain ⟨D,hD,hd⟩ := uniformWord_through (m := P.depth + if N then 2 else 0)
    (fun J _ => hu J)
  refine ⟨K * D ^ 2, by positivity, ?_⟩
  intro ε n T f h hs t ht ht' y v
  have h₁ := h.hasDerivAt I ht y v
  refine ⟨h₁.differentiableAt, ?_⟩
  unfold alongDerivative
  rw [h₁.deriv, mul_assoc K, ← mul_pow]
  have hε := h.amplitude
  exact hk h (Ioo_subset_Icc_self ht) ht' (mul_pos hD hε).le
    (hd h hs _ (Ioo_subset_Icc_self ht)) _ _

variable {α : Type*}

/-- The two uniform estimates for a family at all positive regularisations
with a single amplitude threshold. -/
theorem UniformEstimates.family (hu : UniformEstimates p γ s A U ε₀)
    (hp : Parameters p γ s N) {e : α → ℝ} {n : α → ℕ} {g : α → Vel → Vel → ℝ}
    {F : α → Gas} (hε : ∀ a, 0 < e a) (hs : ∀ a, e a ≤ ε₀)
    (hg : ∀ a, WeightedData p (e a) U (g a)) (hn : ∀ a, 0 < n a)
    (hf : ∀ a, Regularized p (radialApprox γ (n a)) (A.μn (n a)) (g a) 2 (F a)) :
    UniformWords p (eta p γ s) e F (collisionWeight p γ s A) := by
  have h (a : α) := (hf a).development hp (hn a) (hε a) (by norm_num) (hg a)
  refine ⟨fun a => (h a).smooth.smooth, fun I a => ((h a).smooth.words I).line, ?_, ?_⟩
  · intro I
    obtain ⟨C,hC,hb⟩ := hu I
    refine ⟨C,hC.le,fun a t ht x v => ?_⟩
    exact (hb (h a) (hs a) t ht x v).trans_eq (mul_assoc _ _ _)
  · intro I
    obtain ⟨C,hC,hb⟩ := hu.transport hp I
    exact ⟨C,hC,fun a => hb (h a) (hs a)⟩

/-- Simultaneous approximating sequences for arbitrary families of
admissible data. This is the input for compactness at the start of §5. -/
theorem UniformEstimates.sequence (hu : UniformEstimates p γ s A U ε₀)
    (hp : Parameters p γ s N) {ε : α → ℝ} {g : α → Vel → Vel → ℝ}
    (hε : ∀ a, 0 < ε a) (hs : ∀ a, ε a ≤ ε₀) (hg : ∀ a, WeightedData p (ε a) U (g a)) :
    ∃ F : α → ℕ → Gas,
      (∀ a n, Regularized p (radialApprox γ (↑(n+1 : ℕ))) (A.μn (n+1)) (g a) 2 (F a n)) ∧
      UniformWords p (eta p γ s) (fun a : α × ℕ => ε a.1)
        (fun a => F a.1 a.2) (collisionWeight p γ s A) := by
  choose F hF using fun (a : α) (n : ℕ) =>
    hu.regularized hp (hε a) (hs a) (hg a) (Nat.succ_pos n)
  exact ⟨F, hF, hu.family hp (n := fun a : α × ℕ => a.2+1)
    (fun a => hε a.1) (fun a => hs a.1) (fun a => hg a.1)
    (fun a => Nat.succ_pos _) (fun a => hF a.1 a.2)⟩

end Boltzmann
