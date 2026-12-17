module

public import Landau.Galerkin.SmoothLimit
public import Landau.Linear.Mixed

/-!
# Passing from the projected problems to the exact evolution

Section 3.1. Uniform Cauchy estimates for the spatial words on the box
and uniform decay of the corresponding projection residuals suffice.
Off the common support of the coefficients and forcing, the approximate
time derivative agrees locally with the residual. Integrating this
identity shows that the limiting tensors vanish there, even on the
boundary of the box. The zero extension is therefore spatially smooth.
A final passage to the limit in the time integral gives the equation
on the whole space and up to the endpoints.
-/

@[expose] public section

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)

variable {a b t : ℝ} {K Q : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}
  {F u : ℝ → Phase → ℝ} {P : ℕ → Projector Q} {U : ℕ → ℝ → Phase → ℝ} {x : Phase}

private theorem integral_of_initial_zero {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (he : ∀ s ∈ Icc a b, HasDerivWithinAt f (g s) (Icc a b) s) (h₀ : f a = 0)
    (ht : t ∈ Icc a b) : f t = ∫ s in a..t, g s := by
  have hs : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hf.mono hs)
    (fun s hs' => (he s (hs (Ioo_subset_Icc_self hs'))).hasDerivAt
      (Icc_mem_nhds hs'.1 (hs'.2.trans_le ht.2)))
    ((hg.mono hs).intervalIntegrable_of_Icc ht.1), h₀, sub_zero]

/-- The unprojected expression vanishes wherever the columns and the forcing vanish. -/
theorem Slab.rhs_zero (H : Slab a b K V F) (ht : t ∈ Icc a b) (hx : x ∉ K)
    (u : ℝ → Phase → ℝ) : rhs V F u t x = 0 := by
  obtain ⟨hf, hv⟩ := H.outside t ht x hx
  simp [rhs, op, Linear.diffusion, hf, hv, iteratedFDeriv_two_apply]

/-- The differentiated integral identity at every spatial order. -/
theorem GalerkinSolution.jet_integral {P₀ : Projector Q} (hu : GalerkinSolution P₀ a b V F u)
    (H : Slab a b K V F) (hQ : IsCompact Q) (ht : t ∈ Icc a b) (x : Phase) (k : ℕ) :
    jet k u (t, x) = ∫ s in a..t, jet k (fun r => P₀.apply (rhs V F u r)) (s, x) := by
  have hP₀ := P₀.spatiallySmooth_apply hQ (H.rhs_smooth hu.regular)
  have hc {w : ℝ → Phase → ℝ} (hw : SpatiallySmooth a b w) :
      ContinuousOn (fun s => jet k w (s, x)) (Icc a b) :=
    (hw.joint k).comp (f := fun s => (s, x)) (by fun_prop) (fun _ hs => ⟨hs, trivial⟩)
  refine integral_of_initial_zero (hc hu.regular) (hc hP₀)
    (fun _ hs => hu.regular.hasDerivWithinAt_iteratedFDeriv hP₀ hu.equation k _ hs x) ?_ ht
  simp only [jet, hu.initial, iteratedFDeriv_zero, Pi.zero_apply]

namespace Slab

variable (H : Slab a b K V F) (hQ : IsCompact Q)
include H hQ

/-- The limiting tensors vanish off the common support. This argument
also covers points of the boundary and arbitrary closed boxes. -/
theorem tendsto_jet_outside (hU : ∀ n, GalerkinSolution (P n) a b V F (U n))
    {k : ℕ} (hr : ∀ I : Word k, TendstoUniformlyOn (fun n (z : ℝ × Phase) =>
      mixed I 1 ((P n).apply (rhs V F (U n) z.1) - rhs V F (U n) z.1) z.2)
      (fun _ => 0) atTop (Icc a b ×ˢ Q))
    (ht : t ∈ Icc a b) (hx : x ∈ Q) (hk : x ∉ K) :
    Tendsto (fun n => jet k (U n) (t, x)) atTop (𝓝 0) := by
  let W (n : ℕ) (s : ℝ) := (P n).apply (rhs V F (U n) s) - rhs V F (U n) s
  have hh := tendsto_zero_jet_of_words (U := W) hr
  have hs : uIcc a t ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, H.time⟩ ht
  have hu : TendstoUniformlyOn (fun n s => jet k (W n) (s, x)) 0 atTop (uIcc a t) :=
    (hh.comp (fun s => (s, x))).mono (fun _ h => ⟨hs h, hx⟩)
  apply (hu.tendsto_intervalIntegral_nhds_zero (μ := volume)).congr'
  refine .of_forall fun n => ?_
  dsimp only
  rw [(hU n).jet_integral H hQ ht]
  apply intervalIntegral.integral_congr
  intro s h
  have he : W n s =ᶠ[𝓝 x] (P n).apply (rhs V F (U n) s) := by
    filter_upwards [H.compact.isClosed.isOpen_compl.mem_nhds hk] with y hy
    exact sub_eq_self.mpr (H.rhs_zero (hs h) hy (U n))
  exact (he.iteratedFDeriv ℝ k).eq_of_nhds

omit H hQ in
private theorem dist_rhs (u v : ℝ → Phase → ℝ) (z : ℝ × Phase) :
    dist (rhs V F u z.1 z.2) (rhs V F v z.1 z.2) ≤
      dist (jet 2 u z) (jet 2 v z) * ∑ l, ‖V l z.1 z.2‖ ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, rhs, rhs, add_sub_add_right_eq_sub]
  unfold op Linear.diffusion
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  simpa only [jet, sub_apply, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    pow_two] using (jet 2 u z - jet 2 v z).le_opNorm ![V l z.1 z.2, V l z.1 z.2]

/-- The bounded columns on a compact cylinder give uniform convergence
of the unprojected right-hand sides from that of the second derivatives. -/
theorem tendsto_rhs
    (h : TendstoUniformlyOn (fun n => jet 2 (U n)) (jet 2 u) atTop (Icc a b ×ˢ Q)) :
    TendstoUniformlyOn (fun n (z : ℝ × Phase) => rhs V F (U n) z.1 z.2)
      (fun z => rhs V F u z.1 z.2) atTop (Icc a b ×ˢ Q) := by
  have hB : ContinuousOn (fun z : ℝ × Phase => ∑ l, ‖V l z.1 z.2‖ ^ 2) (Icc a b ×ˢ Q) :=
    continuousOn_finsetSum _ fun i _ =>
      ((H.columns i).continuousOn.mono (prod_mono_right (subset_univ _))).norm.pow 2
  obtain ⟨B, hb⟩ := (isCompact_Icc.prod hQ).exists_bound_of_continuousOn hB
  refine tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [tendstoUniformlyOn_iff.mp h (δ / (|B| + 1)) (by positivity)] with n hn z hz
  refine (dist_rhs _ _ _).trans_lt (lt_of_le_of_lt ?_
    ((lt_div_iff₀ (by positivity : 0 < |B| + 1)).mp (hn z hz)))
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  exact (Real.le_norm_self _).trans ((hb z hz).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

/-- Add the vanishing projection residual to identify the limit of
the time derivatives in the approximate equations. -/
theorem tendsto_projected_rhs
    (h : TendstoUniformlyOn (fun n => jet 2 (U n)) (jet 2 u) atTop (Icc a b ×ˢ Q))
    (hr : TendstoUniformlyOn (fun n (z : ℝ × Phase) =>
      ((P n).apply (rhs V F (U n) z.1) - rhs V F (U n) z.1) z.2)
      (fun _ => 0) atTop (Icc a b ×ˢ Q)) :
    TendstoUniformlyOn (fun n (z : ℝ × Phase) => (P n).apply (rhs V F (U n) z.1) z.2)
      (fun z => rhs V F u z.1 z.2) atTop (Icc a b ×ˢ Q) := by
  refine ((hr.add (H.tendsto_rhs hQ h)).congr ?_).congr_right ?_
  · exact .of_forall fun n z _ => sub_add_cancel _ _
  · exact fun _ _ => zero_add _

/-- The limiting integral identity on the box, with the prescribed initial value. -/
private theorem limit_integral
    (hU : ∀ n, GalerkinSolution (P n) a b V F (U n))
    (h : TendstoUniformlyOn (fun n (z : ℝ × Phase) => U n z.1 z.2)
      (fun z => u z.1 z.2) atTop (Icc a b ×ˢ Q))
    (hr : TendstoUniformlyOn (fun n (z : ℝ × Phase) => (P n).apply (rhs V F (U n) z.1) z.2)
      (fun z => rhs V F u z.1 z.2) atTop (Icc a b ×ˢ Q))
    (ht : t ∈ Icc a b) (hx : x ∈ Q) :
    u t x = ∫ s in Ioc a t, rhs V F u s x := by
  have hs : uIcc a t ⊆ Icc a b := uIcc_subset_Icc ⟨le_rfl, H.time⟩ ht
  have hc (n) := ((P n).spatiallySmooth_apply hQ (H.rhs_smooth (hU n).regular)).time x
  have he : TendstoUniformlyOn (fun n s => (P n).apply (rhs V F (U n) s) x)
      (fun s => rhs V F u s x) atTop (uIcc a t) :=
    (hr.comp (fun s => (s, x))).mono (fun _ h' => ⟨hs h', hx⟩)
  rw [← intervalIntegral.integral_of_le ht.1]
  refine tendsto_nhds_unique (h.tendsto_at (x := (t, x)) ⟨ht, hx⟩)
    ((he.tendsto_intervalIntegral_of_continuousOn
      (.of_forall fun n => (hc n).mono hs)).congr' ?_)
  exact .of_forall fun n =>
    (integral_of_initial_zero ((hU n).regular.time x) (hc n) (fun s h' => (hU n).equation s h' x)
      (congrFun (hU n).initial x) ht).symm

/-- The Galerkin limit in §3.1. Uniform Cauchy bounds and residual
estimates on the box give a globally spatially smooth solution supported
in K and uniform convergence of every derivative on the original box. -/
theorem exists_limit (hi : K ⊆ interior Q)
    (hU : ∀ n, GalerkinSolution (P n) a b V F (U n))
    (hc : ∀ {k : ℕ} (I : Word k), UniformCauchySeqOn
      (fun n (z : ℝ × Phase) => mixed I 1 (U n z.1) z.2) atTop (Icc a b ×ˢ Q))
    (hr : ∀ {k : ℕ} (I : Word k), TendstoUniformlyOn (fun n (z : ℝ × Phase) =>
      mixed I 1 ((P n).apply (rhs V F (U n) z.1) - rhs V F (U n) z.1) z.2)
      (fun _ => 0) atTop (Icc a b ×ˢ Q)) :
    ∃ u, SpatiallySmooth a b u ∧ (∀ x, u a x = 0) ∧
      (∀ t ∈ Icc a b, ∀ x ∉ K, u t x = 0) ∧
      (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (rhs V F u t x) (Icc a b) t) ∧
      ∀ {k : ℕ} (I : Word k), TendstoUniformlyOn
        (fun n (z : ℝ × Phase) => mixed I 1 (U n z.1) z.2)
        (fun z => mixed I 1 (u z.1) z.2) atTop (Icc a b ×ˢ Q) := by
  obtain ⟨u, hu, hz, hjet⟩ := exists_smooth_limit H.compact.isClosed hi
    (fun n => (hU n).regular) (fun k => cauchy_jet_of_words (hc (k := k)))
    (fun k _ ht _ hx hk => H.tendsto_jet_outside hQ hU (hr (k := k)) ht hx hk)
  have hv : TendstoUniformlyOn (fun n (z : ℝ × Phase) => U n z.1 z.2)
      (fun z => u z.1 z.2) atTop (Icc a b ×ˢ Q) :=
    tendsto_words_of_jet (hjet 0) Fin.elim0
  have h₀ (x : Phase) : u a x = 0 := by
    have ha : a ∈ Icc a b := ⟨le_rfl, H.time⟩
    by_cases hx : x ∈ Q
    · exact tendsto_nhds_unique (hv.tendsto_at (x := (a, x)) ⟨ha, hx⟩)
        (tendsto_const_nhds.congr' (.of_forall fun n => (congrFun (hU n).initial x).symm))
    exact hz a ha x (fun hk => hx (interior_subset (hi hk)))
  refine ⟨u, hu, h₀, hz, ?_, fun {k} I => tendsto_words_of_jet (hjet k) I⟩
  have hp := H.tendsto_projected_rhs hQ (P := P) (hjet 2) (hr (k := 0) Fin.elim0)
  intro t ht x
  by_cases hx : x ∈ Q
  · refine Linear.hasDerivWithinAt_of_integral ((H.rhs_smooth hu).time x) ?_ ht
    intro s hs
    rw [h₀, zero_add]
    exact H.limit_integral hQ hU hv hp hs hx
  have hk : x ∉ K := fun h => hx (interior_subset (hi h))
  rw [H.rhs_zero ht hk]
  exact (hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr
    (fun s hs => hz s hs x hk) (hz t ht x hk)

end Slab
end Landau.Galerkin
