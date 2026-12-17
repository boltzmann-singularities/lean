module

public import Boltzmann.Existence.Forcing
public import Boltzmann.Existence.Mild
public import Boltzmann.Construction.Comparison

/-!
# Nonnegative solutions of the localised equation

For §4, at any fixed regularisation, undo the time scaling and construct
a continuous profile with the clipped density in the collision integral.
At a negative value of the solution the loss is zero, so that the
derivative along the line is nonnegative. The scalar comparison proves
nonnegativity of the solution even before removing the upper cutoff.

Section 4 (`sec:construction`). See `Picard.Localized.nonneg` and
`Picard.Localized.regularized`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Picard
open MeasureTheory Set Real

/-- Solutions of the auxiliary equation have a global drift bound in
the weighted space, which will provide continuation. -/
structure Localized (p M : ℝ) (Q : ℕ → Gas → Gas → Gas)
    (g : Vel → Vel → ℝ) (f : Gas) : Prop where
  /-- Correct pointwise initial values. -/
  initial : ∀ x v, f 0 x v = g x v
  /-- Joint continuity. Values outside the slab are immaterial. -/
  continuous : Continuous (fun z : ℝ × Lines => f z.1 z.2.1 z.2.2)
  /-- Evolution along the characteristics, with clipping only in the source. -/
  transport : ∀ t ∈ Icc (0 : ℝ) 2, ∀ y v, HasDerivWithinAt (fun r => f r (y + r • v) v)
    (Q 0 (clip p M f) (clip p M f) t (y + t • v) v) (Icc 0 2) t
  /-- The clipped source has a uniform weighted bound. -/
  drift : ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (0 : ℝ) 2,
    SliceBound p t D (Q 0 (clip p M f) (clip p M f))

variable {p M B T : ℝ} {Q : ℕ → Gas → Gas → Gas} {g : Vel → Vel → ℝ}
    {f : Gas} {a : ℝ → ℝ} {μ : Measure ℝ}

/-- A solution for every positive truncation level, initially in the weighted space. -/
theorem exists_localized (hQ : SmoothKernel p Q) (hM : 0 < M)
    (hg : Continuous (fun z : Lines => g z.1 z.2))
    (hB : ∀ x v, |g x v| ≤ B * W p 0 x v) :
    ∃ f : Gas, Localized p M Q g f := by
  obtain ⟨C, hC, h⟩ := hQ.bound 0
  let c := 4 * C * M
  let G := fun z : Lines => g z.1 z.2 / W p 0 z.1 z.2
  have hw : Continuous (fun z : Lines => W p 0 z.1 z.2) := by
    have hw := (continuous_weight p).comp (show Continuous
      (fun z : Lines => ((0 : ℝ),z)) from continuous_const.prodMk continuous_id)
    simp only [Function.comp_def] at hw
    exact hw
  have hG : Continuous G := hg.div hw fun z => (W_pos p 0 z.1 z.2).ne'
  have hGb : ∀ z, |G z| ≤ B := by
    intro z
    unfold G
    rw [abs_div, abs_of_pos (W_pos _ _ _ _), div_le_iff₀ (W_pos _ _ _ _)]
    exact hB z.1 z.2
  obtain ⟨u, hu, hd⟩ := exists_state (forcing_estimates hQ hC h hM) (by positivity) hG hGb
  let f := recover p c u
  have hc := continuous_recover p c u
  refine ⟨f, ?_, hc, ?_, C * M * M, by positivity, ?_⟩
  · intro x v
    simp only [f, recover, mul_zero, exp_zero, zero_smul, sub_zero, hu, one_mul, G,
      div_mul_cancel₀ _ (W_pos _ _ _ _).ne']
  · intro t ht y v
    have he := (hd t ht (y,v)).mul_const (W p 0 y v)
    simp only [forcing, div_mul_cancel₀ _ (W_pos _ _ _ _).ne'] at he
    exact he.congr_of_mem (fun r _ => recover_line p c r u y v) ht
  · intro t ht
    have hcl : Continuous (fun z : Lines => clip p M f t z.1 z.2) :=
      (continuous_clip p M hc).comp (show Continuous (fun z : Lines => (t,z)) by fun_prop)
    exact h t ht _ _ M M hM.le hM.le hcl hcl (clip_bound hM.le _ _ _) (clip_bound hM.le _ _ _)

/-- At zero density the loss vanishes and the gain is nonnegative. -/
theorem carleman_zero_nonneg (ha : ∀ r, 0 ≤ r → 0 ≤ a r) {g : Vel → ℝ}
    (hg : ∀ v, 0 ≤ g v) {v : Vel} (hv : g v = 0) : 0 ≤ carleman a μ g g v := by
  refine integral_nonneg fun z => mul_nonneg (hg _) (integral_nonneg fun ρ => ?_)
  rw [hv, mul_zero, sub_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (ha _ (by positivity)))
    (integral_nonneg fun _ => hg _)

/-- Nonnegativity of the auxiliary profile follows along each line. -/
theorem Localized.nonneg (hf : Localized p M Q g f) (hM : 0 ≤ M) (hg : ∀ x v, 0 ≤ g x v)
    (ha : ∀ r, 0 ≤ r → 0 ≤ a r)
    (he : ∀ F t x v, Q 0 F F t x v = carleman a μ (F t x) (F t x) v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) : 0 ≤ f t x v := by
  let y := x - t • v
  let b := fun s => -f s (y + s • v) v
  have hc : Continuous b :=
    (hf.continuous.comp (show Continuous (fun s : ℝ => (s,y + s • v,v)) by fun_prop)).neg
  have h₀ : b 0 ≤ 0 := by simp [b, hf.initial, hg]
  have hb : b t ≤ 0 := by
    refine scalar_barrier_across_one ht.1 hc.continuousOn h₀ fun s hs _ hneg => ?_
    have hI : s ∈ Ioo (0 : ℝ) 2 := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hd := (hf.transport s (Ioo_subset_Icc_self hI) y v).hasDerivAt
      (Icc_mem_nhds hI.1 hI.2)
    refine ⟨hd.neg.differentiableAt, ?_⟩
    change deriv (-(fun r => f r (y + r • v) v)) s ≤ 0
    rw [hd.neg.deriv, neg_nonpos, he]
    exact carleman_zero_nonneg ha (clip_nonneg hM p f s _) (clip_eq_zero hM p
      (neg_pos.mp hneg).le)
  simpa only [b, y, sub_add_cancel, neg_nonpos] using hb

/-- Agreement with the desired equation on every initial interval where
the auxiliary truncation never acts. -/
theorem Localized.regularized (hf : Localized p M Q g f) (hM : 0 ≤ M)
    (he : ∀ F t x v, Q 0 F F t x v = carleman a μ (F t x) (F t x) v)
    (hn : ∀ t ∈ Icc (0 : ℝ) 2, ∀ x v, 0 ≤ f t x v) (hT : T ≤ 2)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, SliceBound p t M f) :
    Regularized p a μ g T f := by
  have hsub : Icc (0 : ℝ) T ⊆ Icc 0 2 := Icc_subset_Icc le_rfl hT
  refine ⟨hf.initial, fun t ht => hn t (hsub ht), hf.continuous.continuousOn, ⟨M,hM,hb⟩, ?_⟩
  intro t ht y v
  have hd := (hf.transport t (hsub ht) y v).mono hsub
  rw [he, clip_eq (hb t ht) (hn t (hsub ht))] at hd
  exact hd

end Boltzmann.Picard
