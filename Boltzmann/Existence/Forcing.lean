module

public import Boltzmann.Existence.Clip

/-!
# The collision source in the Picard iteration

For a fixed regularisation the bilinear estimates of §4 and additivity
give a Lipschitz constant on the clipped set. Along each characteristic
division by W is harmless because that factor is constant and positive.

Section 4 (`sec:construction`). See `Picard.forcing` and `Picard.forcing_estimates`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Picard
open Set Real

/-- A single bilinear estimate, at order zero. -/
def BilinearBound (p C : ℝ) (Q : ℕ → Gas → Gas → Gas) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 2, ∀ (f g : Gas) (B D : ℝ), 0 ≤ B → 0 ≤ D →
    Continuous (fun z : Lines => f t z.1 z.2) →
    Continuous (fun z : Lines => g t z.1 z.2) →
    SliceBound p t B f → SliceBound p t D g → SliceBound p t (C * B * D) (Q 0 f g)

variable {p C M c t D : ℝ} {Q : ℕ → Gas → Gas → Gas}

/-- On a bounded set the quadratic map has twice the bilinear Lipschitz bound. -/
theorem difference (hQ : SmoothKernel p Q) (h : BilinearBound p C Q)
    (ht : t ∈ Icc (0 : ℝ) 2) {f g : Gas} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hf : Continuous (fun z : Lines => f t z.1 z.2))
    (hg : Continuous (fun z : Lines => g t z.1 z.2))
    (h₁ : SliceBound p t M f) (h₂ : SliceBound p t M g)
    (hd : SliceBound p t D (f - g)) :
    SliceBound p t (2 * C * M * D) (Q 0 f f - Q 0 g g) := by
  have hks : KernelSlice p t f := ⟨hf, M, hM, h₁⟩
  have hks' : KernelSlice p t g := ⟨hg, M, hM, h₂⟩
  have hc : Continuous (fun z : Lines => (f - g) t z.1 z.2) := hf.sub hg
  intro x v
  have ha := h t ht (f - g) f D M hD hM hc hf hd h₁ x v
  have hb := h t ht g (f - g) M D hM hD hg hc h₂ hd x v
  rw [hQ.sub_left 0 t ht f g f hks hks' hks] at ha
  rw [hQ.sub_right 0 t ht g f g hks' hks hks'] at hb
  simp only [Pi.sub_apply] at ha hb ⊢
  exact (abs_sub_le _ (Q 0 g f t x v) _).trans ((add_le_add ha hb).trans_eq (by ring))

/-- The localised physical density. -/
def density (p M c : ℝ) (u : State Lines) : Gas := clip p M (recover p c u)

/-- The normalised forcing term on the characteristic labels. -/
def forcing (p M c : ℝ) (Q : ℕ → Gas → Gas → Gas)
    (u : State Lines) (z : ℝ × Lines) : ℝ :=
  let f := density p M c u
  Q 0 f f z.1 (z.2.1 + z.1 • z.2.2) z.2.2 / W p 0 z.2.1 z.2.2

private theorem density_slice (p M c t : ℝ) (u : State Lines) :
    Continuous (fun z : Lines => density p M c u t z.1 z.2) :=
  (continuous_clip p M (continuous_recover p c u)).comp
    (show Continuous (fun z : Lines => (t,z)) by fun_prop)

private theorem density_slab (hM : 0 ≤ M) (p c : ℝ) (u : State Lines) :
    WeightedSlab p 0 2 (density p M c u) :=
  ⟨(continuous_clip p M (continuous_recover p c u)).continuousOn,
    M, hM, fun t _ => clip_bound hM p t _⟩

private theorem forcing_continuous (hQ : SmoothKernel p Q) (hM : 0 ≤ M) (c : ℝ)
    (u : State Lines) : ContinuousOn (forcing p M c Q u) (Icc 0 2 ×ˢ univ) := by
  have hu := density_slab hM p c u
  have h := hQ.continuous 0 0 2 le_rfl (by norm_num) le_rfl _ _ hu hu
  have hw : Continuous (fun z : ℝ × Lines => W p 0 z.2.1 z.2.2) :=
    (continuous_weight p).comp (show Continuous (fun z : ℝ × Lines => ((0 : ℝ),z.2)) by fun_prop)
  exact (h.comp (f := fun z : ℝ × Lines => (z.1,z.2.1 + z.1 • z.2.2,z.2.2))
    (by fun_prop) (fun z (hz : z ∈ Icc (0 : ℝ) 2 ×ˢ (univ : Set Lines)) => ⟨hz.1, mem_univ _⟩)).div hw.continuousOn
      (fun _ _ => (W_pos _ _ _ _).ne')

/-- The quadratic source meets the hypotheses of the fixed-point argument.
The time weight depends on the regularisation and the chosen ball radius. -/
theorem forcing_estimates (hQ : SmoothKernel p Q) (hC : 0 < C) (h : BilinearBound p C Q)
    (hM : 0 < M) :
    Estimates (forcing p M (4 * C * M) Q) (C * M * M) (4 * C * M) := by
  let c := 4 * C * M
  have hu := density_slice p M c
  have hb (t : ℝ) (u : State Lines) : SliceBound p t M (density p M c u) :=
    clip_bound hM.le p t _
  refine ⟨by positivity, ?_, forcing_continuous hQ hM.le c, ?_⟩
  · intro u z ht
    have hx := h z.1 ht _ _ _ _ hM.le hM.le (hu z.1 u) (hu z.1 u) (hb z.1 u) (hb z.1 u)
      (z.2.1 + z.1 • z.2.2) z.2.2
    rw [W_flight] at hx
    unfold forcing
    dsimp only
    rw [abs_div, abs_of_pos (W_pos _ _ _ _), div_le_iff₀ (W_pos _ _ _ _)]
    exact hx
  · intro u v z ht
    have hx := difference hQ h ht hM.le (mul_nonneg (exp_pos _).le dist_nonneg)
      (hu z.1 u) (hu z.1 v) (hb z.1 u) (hb z.1 v) (clip_distance p M c z.1 u v)
      (z.2.1 + z.1 • z.2.2) z.2.2
    rw [W_flight] at hx
    unfold forcing
    dsimp only
    rw [← sub_div, abs_div, abs_of_pos (W_pos _ _ _ _), div_le_iff₀ (W_pos _ _ _ _)]
    exact hx.trans_eq (by dsimp [c]; ring)

end Boltzmann.Picard
