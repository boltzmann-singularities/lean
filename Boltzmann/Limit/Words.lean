module

public import Boltzmann.Limit.Compactness
public import Boltzmann.Limit.Coefficient
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Compactness with the ordered fields of §4

For the induction on time order in §5 one needs the original commuted
bounds on the limit. We show that convergence of the phase derivatives
implies pointwise convergence of every ordered word. This uses the norm
form of the Leibniz estimate for a linear-map-valued function applied
to the corresponding tangent field.

Section 5 (`sec:limit`). See `UniformPhaseLimit` and `UniformWords.compactness`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann

open Set Filter Topology
open scoped ContDiff

variable {F : ℕ → Gas} {f : Gas} {t : ℝ} {x v : Vel}

private theorem word_vanish (hs : ∀ n, ContDiff ℝ ∞
    (fun z : Vel × Vel => F n t z.1 z.2))
    (h : ∀ j, Tendsto (fun n => ‖phaseD j (F n) t x v‖) atTop (𝓝 0))
    (I : List TransportField) (j : ℕ) :
    Tendsto (fun n => ‖phaseD j (word I (F n)) t x v‖) atTop (𝓝 0) := by
  induction I generalizing j with
  | nil => exact h j
  | cons Z I ih =>
    let A (i n : ℕ) := (j.choose i : ℝ) * ‖phaseD (i + 1) (word I (F n)) t x v‖ *
      ‖iteratedFDeriv ℝ (j - i) (Z.dir t) (x, v)‖
    have hA (i : ℕ) : Tendsto (A i) atTop (𝓝 0) := by
      simpa only [A, mul_zero, zero_mul] using
        ((ih (i + 1)).const_mul (j.choose i : ℝ)).mul_const
          ‖iteratedFDeriv ℝ (j - i) (Z.dir t) (x, v)‖
    have hsum : Tendsto (fun n => ∑ i ∈ Finset.range (j + 1), A i n) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.range (j + 1)) (fun i _ => hA i)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => norm_nonneg _) ?_
    intro n
    have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤)
    have hb := norm_iteratedFDeriv_clm_apply
      ((word_contDiff (hs n) I).fderiv_right (by simp)) (Z.dir_contDiff t) (x, v) hj
    simpa only [norm_iteratedFDeriv_fderiv, A, phaseD, word_cons, TransportField.act] using hb

/-- Phase derivatives of every ordered field converge at every point of the slab. -/
theorem PhaseConverges.phase_word_at (h : PhaseConverges F f) (hF : PhaseSmooth F)
    (hf : PhaseRegular 0 f) (ht : t ∈ Icc (0 : ℝ) 2) (I : List TransportField)
    (j : ℕ) (x v : Vel) :
    Tendsto (fun n => phaseD j (word I (F n)) t x v) atTop (𝓝 (phaseD j (word I f) t x v)) := by
  have hs := hf.phase 0 le_rfl t ht
  rw [slabD_zero] at hs
  have hz (i : ℕ) : Tendsto (fun n => ‖phaseD i (F n - f) t x v‖) atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.mp (h.phase_at i ht x v)).congr' ?_
    exact .of_forall fun n => congrArg norm (phaseD_sub_of_contDiff (hF n t ht) hs i x v).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (word_vanish (F := fun n => F n - f) (t := t)
    (fun n => (hF n t ht).sub hs) hz I j).congr' ?_
  refine .of_forall fun n => ?_
  have he := phaseD_sub_of_contDiff (word_contDiff (hF n t ht) I) (word_contDiff hs I) j x v
  dsimp only
  rw [← he]
  simp only [phaseD, word_sub (hF n t ht) hs, Pi.sub_apply]

/-- Pointwise convergence of every field, with no restriction on the length. -/
theorem PhaseConverges.word_at (h : PhaseConverges F f) (hF : PhaseSmooth F)
    (hf : PhaseRegular 0 f) (ht : t ∈ Icc (0 : ℝ) 2)
    (I : List TransportField) (x v : Vel) :
    Tendsto (fun n => word I (F n) t x v) atTop (𝓝 (word I f t x v)) :=
  (continuousMultilinearCurryFin0 ℝ (Vel × Vel) ℝ).continuous.continuousAt.tendsto.comp
    (h.phase_word_at hF hf ht I 0 x v)

section Families

variable {α β : Type*} {p η : ℝ} {ε : α → ℝ} {U G : α → Gas} {D : Gas}

/-- Restrict a family of estimates, for instance to a single fixed amplitude. -/
theorem UniformWords.reindex (h : UniformWords p η ε U D) (u : β → α) :
    UniformWords p η (ε ∘ u) (U ∘ u) D where
  smooth b := h.smooth (u b)
  continuous I b := h.continuous I (u b)
  words I := by
    obtain ⟨C, hC, hI⟩ := h.words I
    exact ⟨C, hC, fun b => hI (u b)⟩
  transport I := by
    obtain ⟨C, hC, hI⟩ := h.transport I
    exact ⟨C, hC, fun b => hI (u b)⟩

/-- The phase part of `eq:approx` with constants uniform in every family index. -/
theorem UniformWords.approximation_zero (h : UniformWords p η ε U D)
    (hD : TransportWeight D) (hε : ∀ a, 0 < ε a)
    (hG : ∀ a t, ContDiff ℝ ∞ (fun z : Vel × Vel => G a t z.1 z.2))
    (hfree : ∀ a t y v, G a t (y + t • v) v = G a 0 y v)
    (h₀ : ∀ a, U a 0 = G a 0) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ a, Approximation p (ε a) 0 C (U a) (G a) := by
  choose B hB hb using h.phase (fun a => (hε a).le)
  choose D hD hd using h.phase_error_of_weight hD hG hfree h₀
  refine ⟨fun j => B j + D j, fun j => add_nonneg (hB j) (hD j), ?_⟩
  intro a i hi j t ht x v
  rw [Nat.eq_zero_of_le_zero hi, slabD_zero, slabD_zero, pow_zero, mul_one]
  apply (add_le_add (hb j a t ht x v)
    (mul_le_mul_of_nonneg_left (hd j a t ht x v) (inv_pos.mpr (hε a)).le)).trans_eq
  have ha := (hε a).ne'
  field_simp

/-- The limit obtained in §5 retains all of the commuted solution and error
estimates with constants uniform across amplitudes and truncations. -/
structure UniformPhaseLimit (p : ℝ) (ε : α → ℝ) (A : α → ℕ → Gas)
    (G : α → Gas) (φ : α → ℕ → ℕ) (f : α → Gas) : Prop where
  /-- One subsequence per outer parameter, common to all orders and compact sets. -/
  strict : ∀ a, StrictMono (φ a)
  /-- Convergence including the focusing time. -/
  converges : ∀ a, PhaseConverges (A a ∘ φ a) (f a)
  /-- Joint continuity and phase smoothness through the focus. -/
  regular : ∀ a, PhaseRegular 0 (f a)
  /-- The datum is independent of the regularisation index. -/
  initial : ∀ a, f a 0 = G a 0
  /-- Nonnegativity on the closed slab. -/
  nonneg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f a t x v
  /-- First bound of `eq:uniform` for the limiting density. -/
  words : ∀ I, Envelope (fun a t x v => ε a * W p t x v) (fun a => word I (f a))
  /-- Third bound of `eq:uniform` for the limiting density. -/
  error : ∀ I, Envelope (fun a t x v => ε a ^ 2 * W p t x v)
    (fun a => word I (f a - G a))
  /-- Closed-slab estimate at time order zero. -/
  approximation : ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
    ∀ a, Approximation p (ε a) 0 C (f a) (G a)

/-- Compactness from the actual commuted bounds, with arbitrary external
parameters such as the amplitude and the truncation radius. -/
theorem UniformWords.compactness {A : α → ℕ → Gas}
    (h : UniformWords p η (fun a : α × ℕ => ε a.1) (fun a => A a.1 a.2) D)
    (hp : 0 ≤ p) (hD : TransportWeight D) (hε : ∀ a, 0 < ε a)
    (hG : ∀ a t, ContDiff ℝ ∞ (fun z : Vel × Vel => G a t z.1 z.2))
    (hfree : ∀ a t y v, G a t (y + t • v) v = G a 0 y v)
    (h₀ : ∀ a n, A a n 0 = G a 0)
    (hn : ∀ a n, ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ A a n t x v) :
    ∃ (φ : α → ℕ → ℕ) (f : α → Gas), UniformPhaseLimit p ε A G φ f := by
  have hu (a : α) : UniformWords p η (fun _ => ε a) (A a) D :=
    h.reindex (fun n => (a, n))
  have hs (a : α) := (hu a).phaseBounds_general hp (hε a).le
  have ht (a : α) := (hu a).transportBounds_of_weight hD hp (hε a).le
  choose φ f hφ hr hc using fun a => (hs a).subsequence (ht a).increments
  have hw (a : α) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) (I : List TransportField)
      (x v : Vel) :
      Tendsto (fun n => word I (A a (φ a n)) t x v) atTop (𝓝 (word I (f a) t x v)) :=
    (hc a).word_at ((hs a).comp (φ a)).smooth (hr a) ht I x v
  refine ⟨φ, f, hφ, hc, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    funext x v
    exact (hc a).initial (g₀ := G a 0)
      (fun n x v => congrFun (congrFun (h₀ a (φ a n)) x) v) x v
  · exact fun a => (hc a).nonneg (fun n => hn a (φ a n))
  · intro I
    obtain ⟨C, hC, hI⟩ := h.words I
    refine ⟨C, hC, fun a t ht x v => ?_⟩
    exact le_of_tendsto (hw a t ht I x v).abs
      (.of_forall fun n => hI (a, φ a n) t ht x v)
  · intro I
    obtain ⟨C, hC, hI⟩ := h.error_of_weight (G := fun a => G a.1) hD
      (fun a => hG a.1) (fun a => hfree a.1) (fun a => h₀ a.1 a.2) I
    refine ⟨C, hC, fun a t ht x v => ?_⟩
    have hf := (hr a).phase 0 le_rfl t ht
    rw [slabD_zero] at hf
    dsimp only
    rw [word_sub hf (hG a t), Pi.sub_apply, Pi.sub_apply]
    refine le_of_tendsto ((hw a t ht I x v).sub_const (word I (G a) t x v)).abs ?_
    refine .of_forall fun n => ?_
    have he := hI (a, φ a n) t ht x v
    dsimp only at he
    rw [word_sub ((hu a).smooth (φ a n) t ht) (hG a t), Pi.sub_apply, Pi.sub_apply] at he
    exact he
  · obtain ⟨C, hC, ha⟩ := h.approximation_zero (G := fun a => G a.1)
      hD (fun a => hε a.1) (fun a => hG a.1) (fun a => hfree a.1)
      (fun a => h₀ a.1 a.2)
    refine ⟨C, hC, fun a => ?_⟩
    exact (hc a).approximation ((hs a).comp (φ a)) (hr a)
      (fun t _ => hG a t) (fun n => ha (a, φ a n))

end Families

end Boltzmann
