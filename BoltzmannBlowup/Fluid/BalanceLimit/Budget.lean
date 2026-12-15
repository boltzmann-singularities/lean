module

public import BoltzmannBlowup.Fluid.BalanceLimit.Strong

/-!
# Uniform integral estimates in the passage to the limit

For Remark 4 (`sec:conclude`) it is useful to dominate an integrand by
an integrable majorant and an arbitrarily small multiple of densities
with a common integral bound. Fatou and dominated convergence applied
to a clipped difference then give strong convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Global.Passage

open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  {E D f : ℕ → X → ℝ} {g : X → ℝ}

/-- Sequence of nonnegative functions with uniformly bounded integral. -/
structure Budget (μ : Measure X) (E : ℕ → X → ℝ) : Prop where
  /-- Nonnegative up to null sets. -/
  nonneg : ∀ i, ∀ᵐ x ∂μ, 0 ≤ E i x
  /-- Integrability at each index. -/
  terms : ∀ i, Integrable (E i) μ
  /-- Common upper bound. -/
  bound : ∃ B : ℝ, 0 < B ∧ ∀ i, (∫ x, E i x ∂μ) ≤ B

/-- Uniform integral bounds localise to smaller measures. -/
theorem Budget.mono (h : Budget μ E) (hle : ν ≤ μ) : Budget ν E := by
  obtain ⟨B,hB,hb⟩ := h.bound
  exact ⟨fun i => ae_mono hle (h.nonneg i), fun i => (h.terms i).mono_measure hle,
    B,hB,fun i => (integral_mono_measure hle (h.nonneg i) (h.terms i)).trans (hb i)⟩

/-- Uniform integral bounds for a sum of densities. -/
theorem Budget.add (h : Budget μ E) (k : Budget μ D) :
    Budget μ (fun i x => E i x + D i x) := by
  obtain ⟨A,hA,ha⟩ := h.bound
  obtain ⟨B,hB,hb⟩ := k.bound
  refine ⟨fun i => ((h.nonneg i).and (k.nonneg i)).mono fun _ hz => add_nonneg hz.1 hz.2,
    fun i => (h.terms i).add (k.terms i), A+B,by positivity, fun i => ?_⟩
  rw [integral_add (h.terms i) (k.terms i)]
  exact add_le_add (ha i) (hb i)

private theorem fatou_limit {A : ℝ} (hi : ∀ i, Integrable (f i) μ)
    (hb : ∀ i, (∫ x, |f i x| ∂μ) ≤ A)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    Integrable g μ := by
  let F := fun i x => ENNReal.ofReal |f i x|
  have hm (i) : AEMeasurable (F i) μ := (hi i).aemeasurable.norm.ennreal_ofReal
  have he : (fun x => ENNReal.ofReal |g x|) =ᵐ[μ]
      fun x => liminf (fun i => F i x) atTop :=
    ht.mono fun _ hx => (ENNReal.tendsto_ofReal hx.abs).liminf_eq.symm
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (fun i => (hi i).aestronglyMeasurable) ht, (hasFiniteIntegral_iff_norm g).mpr ?_⟩
  simp only [Real.norm_eq_abs]
  rw [lintegral_congr_ae he]
  refine (lintegral_liminf_le' hm).trans_lt (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := A)))
  refine (liminf_le_liminf (u := fun _ => ENNReal.ofReal A)
    (Eventually.of_forall fun i => ?_)).trans_eq (liminf_const _)
  unfold F
  rw [← ofReal_integral_eq_lintegral_ofReal (hi i).abs
    (ae_of_all _ fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hb i)

private theorem clipped {H : X → ℝ} (hi : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (hH : Integrable H μ) (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x))) :
    Tendsto (fun i => ∫ x, min (|H x| + |g x|) |f i x - g x| ∂μ) atTop (𝓝 0) := by
  have hh := hH.abs.add hg.abs
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun i => min (|H x| + |g x|) |f i x - g x|)
      atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ht] with x hx
    have ha : 0 ≤ |H x| + |g x| := by positivity
    simpa only [sub_self,abs_zero,min_eq_right ha] using
      (tendsto_const_nhds (x := |H x| + |g x|)).min (hx.sub_const (g x)).abs
  have him (i) : Integrable (fun x => min (|H x| + |g x|) |f i x - g x|) μ :=
    hh.inf ((hi i).sub hg).abs
  have h := tendsto_integral_of_dominated_convergence (fun x => |H x| + |g x|)
    (fun i => (him i).aestronglyMeasurable) hh
    (fun i => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact min_le_left _ _) hlim
  simpa only [integral_zero] using h

/-- If each small multiple of the budget gives an integrable bound up to
a fixed integrable majorant, then almost everywhere convergence is strong. -/
theorem Budget.strong (he : Budget μ E) (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun i => f i x) atTop (𝓝 (g x)))
    (hd : ∀ δ : ℝ, 0 < δ → ∃ H : X → ℝ, Integrable H μ ∧
      ∀ i, ∀ᵐ x ∂μ, |f i x| ≤ H x + δ * E i x) :
    Strong μ f g := by
  obtain ⟨B,hB,hb⟩ := he.bound
  obtain ⟨u,hu,h₁⟩ := hd 1 zero_lt_one
  have h₁' (i) : ∀ᵐ x ∂μ, |f i x| ≤ u x + E i x := by simpa only [one_mul] using h₁ i
  have hi (i) : Integrable (f i) μ := (hu.add (he.terms i)).mono' (hm i)
    (by simpa only [Real.norm_eq_abs,Pi.add_apply] using h₁' i)
  have hg : Integrable g μ := by
    refine fatou_limit (A := (∫ x, u x ∂μ) + B) hi (fun i => ?_) ht
    refine (integral_mono_ae (hi i).abs (hu.add (he.terms i)) (h₁' i)).trans ?_
    rw [integral_add' hu (he.terms i)]
    exact add_le_add_right (hb i) _
  refine ⟨hi,hg,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let δ := ε/2/B
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨H,hH,hh⟩ := hd δ hδ
  filter_upwards [(clipped hi hg hH ht).eventually_lt_const (half_pos hε)] with i hj
  have hclip : Integrable (fun x => min (|H x| + |g x|) |f i x - g x|) μ :=
    (hH.abs.add hg.abs).inf ((hi i).sub hg).abs
  have hiδ := (he.terms i).const_mul δ
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have hle : ∀ᵐ x ∂μ, |f i x - g x| ≤ min (|H x| + |g x|) |f i x - g x| + δ * E i x := by
    filter_upwards [hh i,he.nonneg i] with x hx he'
    rw [← min_add_add_right]
    refine le_min ((abs_sub _ _).trans ?_) (le_add_of_nonneg_right (by positivity))
    linarith only [hx, le_abs_self (H x)]
  refine (integral_mono_ae ((hi i).sub hg).abs (hclip.add hiδ) hle).trans_lt ?_
  rw [integral_add' hclip hiδ, integral_const_mul]
  have hcost := mul_le_mul_of_nonneg_left (hb i) hδ.le
  rw [show δ * B = ε/2 from div_mul_cancel₀ _ hB.ne'] at hcost
  exact (add_lt_add_of_lt_of_le hj hcost).trans_eq (add_halves ε)

end BoltzmannBlowup.Fluid.Global.Passage
