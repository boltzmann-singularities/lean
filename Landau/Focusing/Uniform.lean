module

public import Landau.Singularity.ScaleLimits
public import Landau.Construction.Profile

/-!
# Uniformity of the leading derivative on earlier times

At the end of §4.5 the curvature asymptotic holds when t tends to one
and |x|D(M(1−t)) tends to zero. To integrate in time we need the
estimate at the same x on an entire interval ending at t. The
monotonicity of the velocity scale allows us to obtain this uniformity
by testing the limit at the minimum of two times.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology

namespace Landau.Focusing
open Singularity

/-- Shrinking spatial neighbourhood in the final two paragraphs of §4.5. -/
def regionSize (t : ℝ) (x : Vel) : ℝ := ‖x‖ * D (M (1 - t))

/-- Monotonicity permits using the same spatial point at all earlier times. -/
theorem regionSize_mono {t u : ℝ} (htu : t ≤ u) (hu : u < 1) (x : Vel) :
    regionSize t x ≤ regionSize u x := by
  have h₀ := sub_pos.mpr hu
  have h₁ := sub_pos.mpr (htu.trans_lt hu)
  exact mul_le_mul_of_nonneg_left
    (D_strictMonoOn.monotoneOn (M_pos _).le (M_pos _).le
      (M_strictAntiOn.antitoneOn h₀ h₁ (sub_le_sub_left htu _))) (norm_nonneg _)

/-- Convergence under the joint scaling used in the proof of (1.5).
Quantifying over filters also addresses varying spatial points and the
one-sided approach to time one. -/
def NearFocus (A : ℝ → Vel → ℝ) (a : ℝ) : Prop :=
  ∀ {α : Type} {l : Filter α} {t : α → ℝ} {x : α → Vel}, Tendsto t l (𝓝[<] 1) →
    Tendsto (fun b => regionSize (t b) (x b)) l (𝓝 0) →
    Tendsto (fun b => A (t b) (x b)) l (𝓝 a)

variable {α : Type} {l : Filter α} {t : α → ℝ} {x : α → Vel}

/-- The spatial points in this scaling necessarily converge to zero. -/
theorem spatial_zero (ht : Tendsto t l (𝓝[<] 1))
    (hx : Tendsto (fun b => regionSize (t b) (x b)) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := hx.div_atTop ((tendsto_D.comp tendsto_M_one).comp ht)
  exact h.congr fun b => mul_div_cancel_right₀ _ (D_pos (M_pos _)).ne'

/-- A limit in the scaled region controls all intermediate times from
some fixed a to the final time t, at the same spatial point. -/
theorem NearFocus.uniform {A : ℝ → Vel → ℝ} {a : ℝ} (hA : NearFocus A a)
    (ht : Tendsto t l (𝓝[<] 1)) (hx : Tendsto (fun b => regionSize (t b) (x b)) l (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ∈ Ioo (0 : ℝ) 1, ∀ᶠ b in l, ∀ u ∈ Icc T (t b), |A u (x b) - a| ≤ δ := by
  let L := l ×ˢ 𝓝[<] (1 : ℝ)
  let τ (p : α × ℝ) := min (t p.1) p.2
  have h₁ : Tendsto (fun p : α × ℝ => t p.1) L (𝓝[<] 1) := ht.comp tendsto_fst
  have h₂ : Tendsto (fun p : α × ℝ => p.2) L (𝓝[<] 1) := tendsto_snd
  have hτ : Tendsto τ L (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, (h₁.eventually eventually_mem_nhdsWithin).mono fun p hp =>
      (min_le_left _ _).trans_lt hp⟩
    exact (min_self (1 : ℝ)) ▸
      ((h₁.mono_right nhdsWithin_le_nhds).min (h₂.mono_right nhdsWithin_le_nhds))
  have hsmall : Tendsto (fun p => regionSize (τ p) (x p.1)) L (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun p =>
      mul_nonneg (norm_nonneg _) (D_pos (M_pos _)).le) ?_ (hx.comp tendsto_fst)
    filter_upwards [h₁.eventually eventually_mem_nhdsWithin] with p hp
    exact regionSize_mono (min_le_left _ _) hp _
  have he := Metric.tendsto_nhds.mp (hA hτ hsmall) δ hδ
  obtain ⟨B, hB, U, hU, h⟩ := mem_prod_iff.mp he
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hU
  obtain ⟨T, hT, hT'⟩ := exists_between (max_lt zero_lt_one (show u < 1 from hu))
  refine ⟨T, ⟨(le_max_left _ _).trans_lt hT, hT'⟩, ?_⟩
  filter_upwards [hB, ht.eventually eventually_mem_nhdsWithin] with b hb hbt r hr
  have h' : dist (A (min (t b) r) (x b)) a < δ :=
    h (show (b, r) ∈ B ×ˢ U from
      ⟨hb, hsub ⟨((le_max_right _ _).trans_lt hT).trans_le hr.1, hr.2.trans_lt hbt⟩⟩)
  rw [min_eq_right hr.2, Real.dist_eq] at h'
  exact h'.le

end Landau.Focusing
