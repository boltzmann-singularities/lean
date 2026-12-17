module

public import Landau.Limit.Subsequence
public import Landau.Uniqueness.Comparison
public import Landau.Sobolev.Extension

/-!
# Convergence of the full approximation family

The uniqueness argument of §4.1 removes subsequence choices from §3.3.
Every family obeying (3.1)–(3.2) has the same limit before the focus,
including at positive spatial orders and after replacing the time
variable by the clipped delay. Decay of the weight P D² also yields uniform
convergence on entire pre-focusing slabs. Above order two we divide the
jet by the extra powers of D.
-/

@[expose] public section

noncomputable section
open Set Filter Metric Topology

namespace Landau

variable {ε T t : ℝ} {C A : ℕ → ℝ} {g f : ℝ → Phase → ℝ}

/-- Controlled solutions with the same amplitude agree on each
pre-focusing slice, even if their sequences of constants differ. -/
theorem Controlled.eq_slice (hg : Controlled ε C g) (hf : Controlled ε A f)
    (ht : t ∈ Ico (0 : ℝ) 1) : g t = f t := by
  funext q
  have he := hf.unique _ hg.competitor t ht (q.1 - (1 - t) • q.2) q.2
  apply mul_left_cancel₀ hg.pos.ne'
  simpa only [physical, sub_add_cancel, Prod.mk.eta] using he

namespace Limit

/-- A failure of uniform convergence persists along a cofinal sequence. -/
private theorem uniform_of_further {E F : Type*} [UniformSpace F] {s : Set E}
    {u : ℕ → E → F} {v : E → F}
    (h : ∀ a : ℕ → ℕ, Tendsto a atTop atTop →
      ∃ φ : ℕ → ℕ, TendstoUniformlyOn (u ∘ a ∘ φ) v atTop s) :
    TendstoUniformlyOn u v atTop s := by
  intro B hB
  by_contra hn
  choose a ha hb using frequently_atTop.mp (not_eventually.mp hn)
  obtain ⟨φ, hφ⟩ := h a (tendsto_atTop_mono ha tendsto_id)
  obtain ⟨r, hr⟩ := (hφ B hB).exists
  exact hb (φ r) hr

/-- Uniform convergence on each compact subset for the full family of
current and delayed profiles. The target can be any controlled solution
at the same amplitude. -/
theorem Family.tendsto (X : Family ε C) (hg : Controlled ε A g) (k : ℕ)
    {K : Set (ℝ × Phase)} (hc : IsCompact K) (hs : K ⊆ Ico 0 1 ×ˢ univ) :
    TendstoUniformlyOn (fun r => jet k (X.f r)) (jet k g) atTop K ∧
    TendstoUniformlyOn (fun r => jet k (fun t => X.f r (delay (X.index r) t)))
      (jet k g) atTop K := by
  have hh (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
      ∃ φ : ℕ → ℕ,
        TendstoUniformlyOn (fun r => jet k (X.f (a (φ r)))) (jet k g) atTop K ∧
        TendstoUniformlyOn
          (fun r => jet k (fun t => X.f (a (φ r)) (delay (X.index (a (φ r))) t)))
          (jet k g) atTop K := by
    let Y : Family ε C := ⟨X.index ∘ a, X.growth.comp ha, X.f ∘ a, fun r => X.valid (a r)⟩
    obtain ⟨φ, _, _, f, hf, h⟩ := Y.subsequence
    have he : EqOn (jet k f) (jet k g) K := by
      intro p hp
      unfold jet
      rw [hf.eq_slice hg (hs hp).1]
    obtain ⟨h₁, h₂⟩ := h k K hc hs
    exact ⟨φ, h₁.congr_right he, h₂.congr_right he⟩
  constructor
  · apply uniform_of_further
    intro a ha
    obtain ⟨φ, hφ, _⟩ := hh a ha
    exact ⟨φ, hφ⟩
  · apply uniform_of_further
    intro a ha
    obtain ⟨φ, _, hφ⟩ := hh a ha
    exact ⟨φ, hφ⟩

/-- The solution of §3.3 is the simultaneous limit of every order along
the entire original sequence of approximations. -/
theorem Family.canonical (X : Family ε C) :
    ∃ g, Controlled ε C g ∧ ∀ k : ℕ, ∀ K : Set (ℝ × Phase),
      IsCompact K → K ⊆ Ico 0 1 ×ˢ univ →
      TendstoUniformlyOn (fun r => jet k (X.f r)) (jet k g) atTop K ∧
      TendstoUniformlyOn (fun r => jet k (fun t => X.f r (delay (X.index r) t)))
        (jet k g) atTop K := by
  obtain ⟨Y⟩ := X.extract
  exact ⟨Y.solution, Y.controlled, fun k _ hc hs => X.tendsto Y.controlled k hc hs⟩

/-- Full spatial derivative with each power of D beyond the second
divided out. Through order two it is the ordinary spatial derivative. -/
def scaledJet (k : ℕ) (f : ℝ → Phase → ℝ) (p : ℝ × Phase) : Jet k :=
  (D (bracket p.2.2) ^ (k - 2))⁻¹ • jet k f p

/-- Spatial decay is uniform in the time of evaluation, including delayed
times, provided that the remaining time in the estimate is at least 1−T. -/
private theorem scaledJet_decay (hT : T < 1) (k : ℕ) {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) :
    ∃ R : ℝ, ∀ f : ℝ → Phase → ℝ, ∀ p : ℝ × Phase, R < ‖p.2‖ → ∀ s : ℝ,
      1 - T ≤ s → NormBound k s N (f p.1) → ‖scaledJet k f p‖ < δ := by
  let B := 6 ^ k * (N * (1 + (1 - T)⁻¹) ^ k)
  have hs := sub_pos.mpr hT
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨R, hR⟩ := PD2_vanishes_under_shear (div_pos hδ hB)
  refine ⟨R, fun f p hp s ht hf => ?_⟩
  have hr : P p.2.1 p.2.2 * D (bracket p.2.2) ^ 2 < δ / B := by
    simpa only [zero_smul, add_zero] using hR 0 (by norm_num) p.2 hp
  have hD := D_pos (bracket_pos p.2.2)
  have hd := pow_pos hD (k - 2)
  have hP := P_pos p.2.1 p.2.2
  have he := pow_le_pow_right₀ (one_le_D (one_le_bracket p.2.2))
    (show k ≤ k - 2 + 2 by omega)
  refine lt_of_le_of_lt ?_ ((lt_div_iff₀' hB).mp hr)
  rw [scaledJet, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_le_iff₀ hd]
  refine (hf.norm_deriv le_rfl hN.le hs ht p.2).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hP.le) hB.le).trans_eq ?_
  rw [pow_add]
  ring

/-- Upgrade convergence on closed cylinders to convergence throughout
a slab by splitting the domain at a common decay radius. -/
theorem tendsto_scaledJet_of_normBound (hT : T < 1) (k : ℕ)
    {u : ℕ → ℝ → Phase → ℝ} {N : ℝ} (hN : 0 < N)
    (hu : ∀ᶠ r in atTop, ∀ t ∈ Icc (0 : ℝ) T, ∃ s : ℝ, 1 - T ≤ s ∧ NormBound k s N (u r t))
    (hc : ∀ R, TendstoUniformlyOn (fun r => jet k (u r)) (jet k g) atTop (box T R)) :
    TendstoUniformlyOn (fun r => scaledJet k (u r)) (scaledJet k g) atTop (Icc 0 T ×ˢ univ) := by
  refine tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  obtain ⟨R, hR⟩ := scaledJet_decay hT k hN (half_pos hδ)
  filter_upwards [hu, tendstoUniformlyOn_iff.mp (hc R) δ hδ] with r hr hc' p hp
  rcases le_or_gt ‖p.2‖ R with h | h
  · have hq : p ∈ box T R :=
      ⟨hp.1, mem_closedBall.mpr (by rw [dist_zero_right]; exact h)⟩
    have hd := one_le_pow₀ (one_le_D (one_le_bracket p.2.2)) (n := k - 2)
    refine (dist_smul_le (D (bracket p.2.2) ^ (k - 2))⁻¹ (jet k g p) (jet k (u r) p)).trans_lt
      (lt_of_le_of_lt ?_ (hc' p hq))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hd))]
    exact mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ hd)
  obtain ⟨s, hs, hf⟩ := hr p.1 hp.1
  have h₁ : ‖scaledJet k g p‖ ≤ δ / 2 := by
    have hlim := (hc ‖p.2‖).tendsto_at (x := p) ⟨hp.1, by simp⟩
    apply le_of_tendsto (hlim.const_smul (D (bracket p.2.2) ^ (k - 2))⁻¹).norm
    filter_upwards [hu] with i hi
    obtain ⟨a, ha, hu'⟩ := hi p.1 hp.1
    exact (hR (u i) p h a ha hu').le
  have h₂ := hR (u r) p h s hs hf
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves _))

/-- At all spatial orders the full sequence converges uniformly across
the entire slab after division by D to the power max(k−2,0). -/
theorem Family.tendsto_scaled (X : Family ε C) (hg : Controlled ε A g) (hT : T < 1) (k : ℕ) :
    TendstoUniformlyOn (fun r => scaledJet k (X.f r)) (scaledJet k g)
      atTop (Icc 0 T ×ˢ univ) ∧
    TendstoUniformlyOn (fun r => scaledJet k (fun t => X.f r (delay (X.index r) t)))
      (scaledJet k g) atTop (Icc 0 T ×ˢ univ) := by
  have hC := zero_lt_one.trans_le ((X.valid 0).one_le k)
  have hc (R : ℝ) := X.tendsto hg k (compact_box T R)
    (fun _ hp => ⟨Icc_subset_Ico_right hT hp.1, mem_univ _⟩)
  constructor
  · refine tendsto_scaledJet_of_normBound hT k hC ?_ (fun R => (hc R).1)
    filter_upwards [X.covers hT] with r hr t ht
    exact ⟨1 - t, sub_le_sub_left ht.2 _, (X.valid r).norm _ _ (Icc_subset_Icc_right hr ht)⟩
  · refine tendsto_scaledJet_of_normBound hT k hC ?_ (fun R => (hc R).2)
    filter_upwards [X.covers hT] with r hr t ht
    have hd := Icc_subset_Icc_right ht.2 (delay_mem (X.index r) ht.1)
    exact ⟨_, sub_le_sub_left hd.2 _, (X.valid r).norm _ _ (Icc_subset_Icc_right hr hd)⟩

/-- The ordinary derivatives through order two converge uniformly over
all moving phase points and all times in the slab. -/
theorem Family.tendsto_slab (X : Family ε C) (hg : Controlled ε A g) (hT : T < 1)
    {k : ℕ} (hk : k ≤ 2) :
    TendstoUniformlyOn (fun r => jet k (X.f r)) (jet k g) atTop (Icc 0 T ×ˢ univ) ∧
    TendstoUniformlyOn (fun r => jet k (fun t => X.f r (delay (X.index r) t)))
      (jet k g) atTop (Icc 0 T ×ˢ univ) := by
  have he (u : ℝ → Phase → ℝ) : scaledJet k u = jet k u := by
    funext p
    simp [scaledJet, Nat.sub_eq_zero_of_le hk]
  simpa only [he] using X.tendsto_scaled hg hT k

end Limit
end Landau
