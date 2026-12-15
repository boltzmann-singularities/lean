module

public import BoltzmannBlowup.Fluid.Rough.Paths

/-!
# Compactness after smoothing rough targets

To transfer the finite nets of `eq:profile`, we select rescalings
with a common coarse centre and converging scales. Their mollification
radii may differ. Along any convergent sequence of observation times,
the centre interacts continuously with these radii, including zero.

Remark 2 after Theorem 1. Main declarations
`regular_net`, `regular_lower`, `regular_profile`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Rough

variable {T s c : ℝ} {w : Field} {dw : Gradient}

private theorem constant_subseq {R : Finset ℝ} (b : ℕ → ℝ) (hb : ∀ n, b n ∈ R) :
    ∃ c ∈ R, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, b (φ n) = c := by
  let f : ℕ → ↥R := fun n => ⟨b n, hb n⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  have hi : (f ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
  refine ⟨c, c.2, Nat.exists_strictMono_subsequence (P := fun n => b n = c) fun N => ?_⟩
  obtain ⟨n, hn, hN⟩ := hi.exists_gt N
  exact ⟨n, hN, congrArg Subtype.val (show f n = c from hn)⟩

private theorem same_centre (hw : RoughProfile T w dw) (hc : c ∈ scaleRange T)
    {a : ℝ} {r p σ : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 a))
    (hp : Tendsto p atTop (𝓝 a)) (hs : s ∈ profileWindow)
    (hσ : ∀ n, σ n ∈ profileWindow) (hσs : Tendsto σ atTop (𝓝 s)) :
    Tendsto (fun n => size (average (r n * σ n) (path T w dw c (σ n)) -
      average (p n * σ n) (path T w dw c (σ n)))) atTop (𝓝 0) := by
  have ht : Tendsto σ atTop (𝓝[profileWindow] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσs, .of_forall hσ⟩
  have hm : ∀ᶠ n in atTop, FiniteX (path T w dw c (σ n)) :=
    .of_forall fun n => finite_path hw hc (hσ n)
  have h := finite_path hw hc hs
  have hd : Tendsto (fun n => size (path T w dw c (σ n) - path T w dw c s)) atTop (𝓝 0) :=
    (hw.continuous c hc s hs).comp ht
  exact dist_limit (h.average_mem (a * s)) (hm.mono fun _ hi => hi.average_mem _)
    (hm.mono fun _ hi => hi.average_mem _) (joint h hm hd (hr.mul hσs))
    (joint h hm hd (hp.mul hσs))

/-- Spatial regularisation preserves relative compactness of the entire
family of rescaled paths in the uniform X topology. -/
theorem regular_net (hw : RoughProfile T w dw) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : Finset ℝ, (∀ r ∈ R, r ∈ scaleRange T) ∧
      ∀ r ∈ scaleRange T, ∃ r' ∈ R, ∀ s ∈ profileWindow,
        xNorm (profilePath T (regularise T w) r s -
          profilePath T (regularise T w) r' s) ≤ δ := by
  by_contra! hbad
  obtain ⟨r, hr, hsep⟩ := exists_seq_of_forall_finset_exists (· ∈ scaleRange T)
    (fun x y => ∃ s ∈ profileWindow, δ < xNorm (profilePath T (regularise T w) y s -
      profilePath T (regularise T w) x s)) hbad
  obtain ⟨R, hR, hn⟩ := hw.net (δ/4) (by positivity)
  choose b hb he using fun n => hn (r n) (hr n)
  obtain ⟨c, hc, φ, hφ, hbc⟩ := constant_subseq b hb
  have hcr := hR c hc
  obtain ⟨a, _, ψ, hψ, ht⟩ := (isCompact_Icc (a := (0:ℝ)) (b := Real.sqrt T / 2)).tendsto_subseq
    (x := r ∘ φ) (fun _ => Ioo_subset_Icc_self (hr _))
  let k := φ ∘ ψ
  have hk : StrictMono k := hφ.comp hψ
  have close (n : ℕ) (y : ℝ) (hy : y ∈ profileWindow) :
      size (path T w dw (r (k n)) y - path T w dw c y) ≤ δ/4 := by
    simpa only [k, Function.comp_apply, hbc] using he (φ (ψ n)) y hy
  choose σ hσ hσ' using fun n => hsep _ _ (hk (Nat.lt_succ_self n))
  obtain ⟨s, hs, γ, hγ, hσs⟩ := (isCompact_Icc (a := (1:ℝ)/4) (b := (4:ℝ))).tendsto_subseq hσ
  have h := same_centre hw hcr (ht.comp ((tendsto_add_atTop_nat 1).comp hγ.tendsto_atTop))
    (ht.comp hγ.tendsto_atTop) hs (fun n => hσ (γ n)) hσs
  obtain ⟨n, hsmall⟩ := (h.eventually_lt_const (by positivity : 0 < δ/2)).exists
  let i := γ n
  have htime := hσ i
  have hbig := hσ' i
  rw [path_dist hw (hr _) (hr _) htime htime] at hbig
  have hbound := two_centres (finite_path hw (hr (k (i+1))) htime)
    (finite_path hw (hr (k i)) htime) (finite_path hw hcr htime)
    (r (k (i+1)) * σ i) (r (k i) * σ i)
  change size (average (r (k (i+1)) * σ i) (path T w dw c (σ i)) -
    average (r (k i) * σ i) (path T w dw c (σ i))) < δ/2 at hsmall
  linarith only [hsmall, hbig, hbound, close i _ htime, close (i+1) _ htime]

/-- The positive lower gradient bound is stable under the chosen
regularisation. -/
theorem regular_lower (hT : 0 < T) (hw : RoughProfile T w dw) :
    ∃ c > (0:ℝ), ∀ᶠ t in 𝓝[<] T, c ≤ Real.sqrt (ell T t) * gradNorm (regularise T w t) := by
  obtain ⟨d, hd, hl⟩ := hw.lower
  refine ⟨d/2, by positivity, ?_⟩
  filter_upwards [eventually_time hT, hl, (gap_limit hT hw).eventually_lt_const
    (by positivity : 0 < d/2)] with t ht h₁ h₂
  have hr : 0 < ell T t := Real.sqrt_pos.mpr (sub_pos.mpr ht.2)
  have hm := regular_mem hw ht
  have h := grad_le_add ((hw.mem t ht).dilate hr) (finite_classical (hm.rescale hr))
  rw [symm, grad_scale (hw.mem t ht) hr] at h
  change Real.sqrt (ell T t) * grad (atTime w dw t) ≤ size (gap T w dw t) +
    gradNorm (rescale (ell T t) (regularise T w t)) at h
  rw [gradNorm_rescale hm hr] at h
  linarith only [h₁, h₂, h]

/-- A smooth profile asymptotic in X to any rough solenoidal target
satisfying (H). -/
theorem regular_profile (hT : 0 < T) (hw : RoughProfile T w dw) :
    Profile T (regularise T w) :=
  ⟨fun _ ht => regular_mem hw ht, fun _ ht => regular_div hw ht,
    fun _ hr _ hs => path_cont hw hr hs, regular_net hw, regular_lower hT hw⟩

end BoltzmannBlowup.Fluid.Rough
