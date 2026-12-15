module

public import BoltzmannBlowup.Fluid.Hydro.Limit

/-!
# Finite nets of rescaled paths

To verify compactness in `eq:profile`, only sequences of scales tending
to zero need a new argument. We allow the observation times to move in
the compact window and pass to a subsequence there as well.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

variable {ν T : ℝ} {u : Field}

/-- A common subsequence of scales with a limit at every converging sequence of times. -/
def ConvergentPaths (T : ℝ) (u : Field) (r : ℕ → ℝ) : Prop :=
  ∀ s ∈ profileWindow, ∃ v : Vel → Vel, ∀ (ψ : ℕ → ℕ) (σ : ℕ → ℝ),
    Tendsto ψ atTop atTop → (∀ n, σ n ∈ profileWindow) → Tendsto σ atTop (𝓝 s) →
    XLimit (fun n => profilePath T u (r (ψ n)) (σ n)) atTop v

/-- Sequential compactness at vanishing scales. -/
def CompactAtZero (T : ℝ) (u : Field) : Prop :=
  ∀ r : ℕ → ℝ, (∀ n, r n ∈ scaleRange T) → Tendsto r atTop (𝓝 0) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergentPaths T u (r ∘ φ)

/-- Extraction for all scales using continuity away from zero. -/
theorem StrongFlow.path_subsequence (h : StrongFlow ν T u) (hc : CompactAtZero T u)
    (r : ℕ → ℝ) (hr : ∀ n, r n ∈ scaleRange T) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergentPaths T u (r ∘ φ) := by
  obtain ⟨b, hb, φ, hφ, ht⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.sqrt T / 2)).tendsto_subseq
    (x := r) (fun n => Ioo_subset_Icc_self (hr n))
  rcases hb.1.eq_or_lt with h₀|h₀
  · rw [← h₀] at ht
    obtain ⟨ψ, hψ, hh⟩ := hc _ (fun n => hr (φ n)) ht
    exact ⟨φ ∘ ψ, hφ.comp hψ, hh⟩
  refine ⟨φ, hφ, fun s hs => ⟨profilePath T u b s, fun ψ σ hψ hσ ht' => ?_⟩⟩
  exact h.path_limit h₀ hb.2 hs (ht.comp hψ) ht' (.of_forall fun _ => hr _) (.of_forall hσ)

/-- Extract finitely many path centres with a uniform error on the time window. -/
theorem profile_net_of_subsequence
    (h : ∀ r : ℕ → ℝ, (∀ n, r n ∈ scaleRange T) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ConvergentPaths T u (r ∘ φ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : Finset ℝ, (∀ r ∈ R, r ∈ scaleRange T) ∧
      ∀ r ∈ scaleRange T, ∃ r' ∈ R, ∀ s ∈ profileWindow,
        xNorm (profilePath T u r s - profilePath T u r' s) ≤ δ := by
  by_contra! hbad
  obtain ⟨r, hr, hsep⟩ := exists_seq_of_forall_finset_exists (· ∈ scaleRange T)
    (fun x y => ∃ s ∈ profileWindow,
      δ < xNorm (profilePath T u y s - profilePath T u x s)) hbad
  obtain ⟨φ,hφ,hc⟩ := h r hr
  choose σ hσ hσ' using fun n => hsep _ _ (hφ (Nat.lt_succ_self n))
  obtain ⟨s,hs,ψ,hψ,hσs⟩ := (isCompact_Icc (a := (1:ℝ)/4) (b := (4:ℝ))).tendsto_subseq hσ
  obtain ⟨v,hv⟩ := hc s hs
  have h₁ := hv ψ (σ ∘ ψ) hψ.tendsto_atTop (fun _ => hσ _) hσs
  have h₂ := hv (fun n => ψ n + 1) (σ ∘ ψ) ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)
    (fun _ => hσ _) hσs
  obtain ⟨n, hn⟩ := ((h₂.dist h₁).eventually_lt_const hδ).exists
  exact (not_lt_of_ge (hσ' (ψ n)).le) hn

/-- The two singular-scale properties imply the full profile hypothesis for a strong flow. -/
theorem StrongFlow.profile (h : StrongFlow ν T u) (hc : CompactAtZero T u)
    (hl : ∃ c > (0 : ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (ell T t) * gradNorm (u t)) :
    Profile T u :=
  ⟨fun _ ht => h.memX ht, fun _ ht => h.solenoidal ht, fun _ hb _ hs => h.path_continuous hb hs,
    profile_net_of_subsequence (h.path_subsequence hc), hl⟩

end BoltzmannBlowup.Fluid
