module

public import Landau.Limit.Canonical

/-!
# Convergence of the first time derivatives

We strengthen the limit in §3.3 to uniform convergence on compact
sets of all spatial derivatives of (3.3) to those of (2.1). The key
step is dominated convergence at a *moving* point of evaluation.
Translating each slice puts the finite product rule in the setting
of `MixedLimit`. The derivative statement includes the right derivative
at time zero. The spatial estimates of §3.2 then give convergence on
unbounded slabs, with the same weights as for the densities.
-/

@[expose] public section

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff

namespace Landau.Limit
open Bernstein

section Translation

variable {F : ℕ → Phase → ℝ} {f : Phase → ℝ} {q : ℕ → Phase} {x : Phase}

/-- Translating the point of evaluation to the origin preserves all words. -/
private theorem mixed_translate {n : ℕ} (I : Word n) (g : Phase → ℝ) (y : Phase) :
    mixed I 1 (fun p => g (y + p)) 0 = mixed I 1 g y := by
  rw [mixed, iteratedFDeriv_comp_add_left, add_zero]
  rfl

/-- Place moving point evaluations at zero, so the finite product calculus applies. -/
private theorem translate_limit (hf : ContDiff ℝ ∞ f) (hF : ∀ᶠ r in atTop, ContDiff ℝ ∞ (F r))
    (h : ∀ k, Tendsto (fun r => iteratedFDeriv ℝ k (F r) (q r)) atTop
      (𝓝 (iteratedFDeriv ℝ k f x))) :
    MixedLimit 1 0 (fun r p => F r (q r + p)) (fun p => f (x + p)) := by
  refine ⟨hf.comp (contDiff_const.add contDiff_id),
    hF.mono (fun _ hr => hr.comp (contDiff_const.add contDiff_id)), ?_⟩
  intro n I
  simp only [mixed_translate]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Phase) ℝ (dir 1 ∘ I)).continuous
    |>.continuousAt.tendsto.comp (h n)

/-- The converse uses the finite basis expansion to control the operator norm. -/
private theorem of_translate_limit
    (h : MixedLimit 1 0 (fun r p => F r (q r + p)) (fun p => f (x + p))) (k : ℕ) :
    Tendsto (fun r => iteratedFDeriv ℝ k (F r) (q r)) atTop (𝓝 (iteratedFDeriv ℝ k f x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun _ => norm_le_sum_word _) ?_
  have hc (I : Word k) :
      Tendsto (fun r => ‖(iteratedFDeriv ℝ k (F r) (q r) -
        iteratedFDeriv ℝ k f x) (dir 1 ∘ I)‖) atTop (𝓝 0) := by
    have hi := h.tends I
    simp only [mixed_translate] at hi
    exact tendsto_iff_norm_sub_tendsto_zero.mp hi
  simpa using tendsto_finsetSum Finset.univ (fun I _ => hc I)

/-- Expand the varying velocity directions in the fixed unit-scale frame. -/
private theorem hessian_words {n : ℕ} (I : Word n) (s : ℝ) (i j : Fin 3)
    (hf : ContDiff ℝ ∞ f) (x : Phase) :
    mixed I 1 (fun p => fderiv ℝ (fderiv ℝ f) p (yDir s i) (yDir s j)) x =
      (mixed (prepend (false, i) (prepend (false, j) I)) 1 f x +
        s * mixed (prepend (true, i) (prepend (false, j) I)) 1 f x) +
      s * (mixed (prepend (false, i) (prepend (true, j) I)) 1 f x +
        s * mixed (prepend (true, i) (prepend (true, j) I)) 1 f x) := by
  have hy (l : Fin 3) : yDir s l = dir 1 (false, l) + s • dir 1 (true, l) := by
    ext <;> simp [yDir, dir]
  rw [mixed_hessian I 1 _ _ hf, hy, hy]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, mixed_cons _ _ 1 hf, directional_twice _ _ (mixed_smooth I 1 hf)]

/-- A varying velocity Hessian respects convergence at varying phase points. -/
private theorem translate_hessian (hf : ContDiff ℝ ∞ f)
    (hF : ∀ᶠ r in atTop, ContDiff ℝ ∞ (F r))
    (h : MixedLimit 1 0 (fun r p => F r (q r + p)) (fun p => f (x + p)))
    {s : ℕ → ℝ} {a : ℝ} (hs : Tendsto s atTop (𝓝 a)) (i j : Fin 3) :
    MixedLimit 1 0
      (fun r p => fderiv ℝ (fderiv ℝ (F r)) (q r + p) (yDir (s r) i) (yDir (s r) j))
      (fun p => fderiv ℝ (fderiv ℝ f) (x + p) (yDir a i) (yDir a j)) := by
  refine ⟨(hessian_smooth _ _ hf).comp (contDiff_const.add contDiff_id),
    hF.mono (fun _ hr => (hessian_smooth _ _ hr).comp (contDiff_const.add contDiff_id)), ?_⟩
  intro n I
  have h' (b : Bool) := (h.tends (prepend (false, i) (prepend (b, j) I))).add
    (hs.mul (h.tends (prepend (true, i) (prepend (b, j) I))))
  have ha := (h' false).add (hs.mul (h' true))
  simp only [mixed_translate] at ha
  have ht (u : ℝ) (g : Phase → ℝ) (y : Phase) :
      mixed I 1 (fun p => fderiv ℝ (fderiv ℝ g) (y + p) (yDir u i) (yDir u j)) 0 =
        mixed I 1 (fun p => fderiv ℝ (fderiv ℝ g) p (yDir u i) (yDir u j)) y :=
    mixed_translate I (fun p => fderiv ℝ (fderiv ℝ g) p (yDir u i) (yDir u j)) y
  simp only [ht, hessian_words I a i j hf]
  apply ha.congr'
  filter_upwards [hF] with r hr
  exact (hessian_words I _ i j hr (q r)).symm

end Translation

variable {ε T R : ℝ} {C A : ℕ → ℝ} {g : ℝ → Phase → ℝ}
  {p : ℕ → ℝ × Phase} {z : ℝ × Phase}

namespace Family

variable (X : Family ε C)

/-- Incoming density at the retarded time of the current approximation. -/
private def earlier (r : ℕ) (t : ℝ) : Phase → ℝ := X.f r (delay (X.index r) t)

/-- Spatial jets converge also at evaluation points that vary with the index. -/
private theorem along (hg : Controlled ε A g) (hT : T ∈ Ico (0 : ℝ) 1)
    {K : Set (ℝ × Phase)} (hc : IsCompact K) (hs : K ⊆ Icc 0 T ×ˢ univ)
    (hp : ∀ r, p r ∈ K) (hz : z ∈ K) (h : Tendsto p atTop (𝓝 z)) (k : ℕ) :
    Tendsto (fun r => jet k (X.f r) (p r)) atTop (𝓝 (jet k g z)) ∧
    Tendsto (fun r => jet k (X.earlier r) (p r)) atTop (𝓝 (jet k g z)) := by
  obtain ⟨hf, he⟩ := X.tendsto hg k hc
    (fun _ hq => ⟨Icc_subset_Ico_right hT.2 (hs hq).1, mem_univ _⟩)
  have hl : ContinuousWithinAt (jet k g) K z := ((hg.joint T hT).joint k).mono hs z hz
  have ht := tendsto_nhdsWithin_iff.mpr ⟨h, Eventually.of_forall hp⟩
  exact ⟨hf.tendsto_comp hl ht, he.tendsto_comp hl ht⟩

/-- The differentiated integral converges at arbitrary moving points on a
closed cylinder. Each fixed integration variable leads to a compact image
of the cylinder, while the integrable dominating function is independent
of the point and index. -/
private theorem along_diffusion (hg : Controlled ε A g) (hT : T ∈ Ico (0 : ℝ) 1)
    (hp : ∀ r, p r ∈ box T R) (hz : z ∈ box T R) (h : Tendsto p atTop (𝓝 z))
    (i j : Fin 3) (k : ℕ) :
    Tendsto (fun r => iteratedFDeriv ℝ k
      (fun y => diffusion (1 - (p r).1) (X.earlier r (p r).1) y i j) (p r).2)
      atTop (𝓝 (iteratedFDeriv ℝ k (fun y => diffusion (1 - z.1) (g z.1) y i j) z.2)) := by
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (ht.2.trans_lt hT.2), sub_le_self _ ht.1⟩
  have ha := Icc_subset_Ico_right hT.2 hz.1
  have hu (r : ℕ) (hr : T ≤ horizon (X.index r)) :=
    Icc_subset_Icc_right hr (hp r).1
  rw [iteratedFDeriv_diffusion (hs _ hz.1) (hg.smooth _ ha) (fun n => ⟨A n, hg.norm n _ ha⟩)]
  let F := fun r u => matrixSeries (1 - (p r).1) (X.earlier r (p r).1) i j (p r).2 u k
  have hd : Tendsto (fun r => ∫ u, F r u) atTop
      (𝓝 (∫ u, matrixSeries (1 - z.1) (g z.1) i j z.2 u k)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun u => jetBound k T R (C k) * coulombTail (1 - T) u)
    · filter_upwards [X.covers hT.2] with r hr
      exact aestronglyMeasurable_matrixSeries ((X.valid r).delay_smooth (hu r hr)) _ _ _ _ _
    · filter_upwards [X.covers hT.2] with r hr
      have he := (hp r).2
      rw [mem_closedBall, dist_zero_right] at he
      exact .of_forall fun u => norm_matrixSeries_le (hs _ (hp r).1) (sub_pos.mpr hT.2)
        (sub_le_sub_left (hp r).1.2 _) ((X.valid r).delay_norm k (hu r hr)) i j he u
    · exact (integrable_coulombTail (sub_pos.mpr hT.2)).const_mul _
    · refine .of_forall fun u => ?_
      let Z := fun w : ℝ × Phase => (w.1, shift (1 - w.1) w.2 u)
      have hZ : Continuous Z := by unfold Z shift; fun_prop
      have hb : Z '' box T R ⊆ Icc 0 T ×ˢ univ := by
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨hy.1, mem_univ _⟩
      have ht := X.along hg hT ((compact_box T R).image hZ) hb
        (fun r => mem_image_of_mem Z (hp r)) (mem_image_of_mem Z hz)
        (hZ.continuousAt.tendsto.comp h) k
      exact ht.2.const_smul (Landau.K u i j)
  apply hd.congr'
  filter_upwards [X.covers hT.2] with r hr
  exact (iteratedFDeriv_diffusion (hs _ (hp r).1) ((X.valid r).delay_smooth (hu r hr))
    (fun n => ⟨C n, (X.valid r).delay_norm n (hu r hr)⟩) k (p r).2 i j).symm

/-- The untruncated expression about each point of evaluation. -/
private def bare (r : ℕ) (t : ℝ) (y : Phase) : ℝ :=
  ε * (diffuse (1 - t) (diffusion (1 - t) (X.earlier r t) y) (X.f r t) y +
    8 * Real.pi * (X.earlier r t y) ^ 2)

/-- Pass to the limit in both the Hessian contraction and the reaction term. -/
private theorem along_bare (hg : Controlled ε A g) (hT : T ∈ Ico (0 : ℝ) 1)
    (hp : ∀ r, p r ∈ box T R) (hz : z ∈ box T R) (h : Tendsto p atTop (𝓝 z)) :
    MixedLimit 1 0 (fun r y => X.bare r (p r).1 ((p r).2 + y))
      (fun y => movingRhs ε (1 - z.1) (g z.1) (z.2 + y)) := by
  have hs (t : ℝ) (ht : t ∈ Icc 0 T) : 1 - t ∈ Ioc (0 : ℝ) 1 :=
    ⟨sub_pos.mpr (ht.2.trans_lt hT.2), sub_le_self _ ht.1⟩
  have ha := Icc_subset_Ico_right hT.2 hz.1
  have hu (r : ℕ) (hr : T ≤ horizon (X.index r)) :=
    Icc_subset_Icc_right hr (hp r).1
  have hφ := X.along hg hT (compact_box T R) (fun _ hq => ⟨hq.1, mem_univ _⟩) hp hz h
  have hf : ∀ᶠ r in atTop, ContDiff ℝ ∞ (X.f r (p r).1) :=
    (X.covers hT.2).mono fun r hr => (X.valid r).smooth.smooth _ (hu r hr)
  have he : ∀ᶠ r in atTop, ContDiff ℝ ∞ (X.earlier r (p r).1) :=
    (X.covers hT.2).mono fun r hr => (X.valid r).delay_smooth (hu r hr)
  have hc := translate_limit (q := fun r => (p r).2) (x := z.2)
    (hg.smooth _ ha) hf (fun k => (hφ k).1)
  have hd := translate_limit (q := fun r => (p r).2) (x := z.2)
    (hg.smooth _ ha) he (fun k => (hφ k).2)
  have hA (i j : Fin 3) :
      MixedLimit 1 0
        (fun r y => diffusion (1 - (p r).1) (X.earlier r (p r).1) ((p r).2 + y) i j)
        (fun y => diffusion (1 - z.1) (g z.1) (z.2 + y) i j) := by
    refine translate_limit (q := fun r => (p r).2) (x := z.2)
      (F := fun r y => diffusion (1 - (p r).1) (X.earlier r (p r).1) y i j)
      (diffusion_smooth (hs _ hz.1) (hg.smooth _ ha) (fun n => ⟨A n, hg.norm _ _ ha⟩) i j)
      ?_ (X.along_diffusion hg hT hp hz h i j)
    filter_upwards [X.covers hT.2] with r hr
    exact diffusion_smooth (hs _ (hp r).1) ((X.valid r).delay_smooth (hu r hr))
      (fun n => ⟨C n, (X.valid r).delay_norm n (hu r hr)⟩) i j
  have ht := ((continuous_fst.tendsto z).comp h).const_sub 1
  exact (MixedLimit.const _ _ ε).mul
    ((MixedLimit.sum fun i => MixedLimit.sum fun j =>
      (hA i j).mul (translate_hessian (hg.smooth _ ha) hf hc ht i j)).add
        ((MixedLimit.const _ _ (8 * Real.pi)).mul hd.sq))

/-- The truncation is eventually identically one near every point in the cylinder. -/
private theorem along_rhs (hg : Controlled ε A g) (hT : T ∈ Ico (0 : ℝ) 1)
    (hp : ∀ r, p r ∈ box T R) (hz : z ∈ box T R) (h : Tendsto p atTop (𝓝 z)) (k : ℕ) :
    Tendsto (fun r => jet k (delayedRhs ε (X.index r) (X.f r)) (p r)) atTop
      (𝓝 (jet k (fun t => movingRhs ε (1 - t) (g t)) z)) := by
  have hlim := of_translate_limit (q := fun r => (p r).2) (x := z.2)
    (F := fun r => X.bare r (p r).1) (f := movingRhs ε (1 - z.1) (g z.1))
    (X.along_bare hg hT hp hz h) k
  apply hlim.congr'
  have hn : ∀ᶠ r in atTop, R < (X.index r : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp X.growth).eventually (eventually_gt_atTop _)
  filter_upwards [hn] with r hr
  have hb := (hp r).2
  rw [mem_closedBall, dist_zero_right] at hb
  have hc : X.bare r (p r).1 =ᶠ[𝓝 (p r).2] delayedRhs ε (X.index r) (X.f r) (p r).1 := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds (hb.trans_lt hr))] with y hy
    simp only [bare, earlier, delayedRhs, cutMatrix, cutoff_eq_one (X.valid r).index_pos
      (show ‖y‖ ≤ (X.index r : ℝ) from hy.le), one_pow, one_smul, mul_one]
  exact (hc.iteratedFDeriv ℝ k).eq_of_nhds

end Family

/-- Joint spatial regularity of the untruncated limiting equation. -/
private theorem smooth_limit_rhs (hg : Controlled ε A g) (hT : T ∈ Ico (0 : ℝ) 1) :
    Linear.SpatiallySmooth 0 T (fun t => movingRhs ε (1 - t) (g t)) := by
  have hu := hg.joint T hT
  have hY (i : Fin 3) : Linear.SpatiallySmooth 0 T (fun t (_ : Phase) => yDir (1 - t) i) :=
    .spatial_const (by unfold yDir; fun_prop)
  have hA := spatiallySmooth_diffusion le_rfl hT.2 hu
    (fun k => ⟨A k, fun t ht => hg.norm k t (Icc_subset_Ico_right hT.2 ht)⟩)
  exact (Linear.SpatiallySmooth.const ε).mul
    ((Linear.SpatiallySmooth.sum Finset.univ fun i _ =>
      Linear.SpatiallySmooth.sum Finset.univ fun j _ =>
        (hA i j).mul ((hu.deriv.deriv.clm_apply (hY i)).clm_apply (hY j))).add
          ((Linear.SpatiallySmooth.const (8 * Real.pi)).mul (hu.pow 2)))

/-- A closed cylinder permits a convergent subsequence of points witnessing
any failure of uniformity. This would contradict convergence along moving points. -/
private theorem Family.tendsto_rhs_box (X : Family ε C) (hg : Controlled ε A g)
    (hT : T < 1) (R : ℝ) (k : ℕ) :
    TendstoUniformlyOn (fun r => jet k (delayedRhs ε (X.index r) (X.f r)))
      (jet k (fun t => movingRhs ε (1 - t) (g t))) atTop (box T R) := by
  refine tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  by_contra hn
  choose a ha hb using frequently_atTop.mp (not_eventually.mp hn)
  push Not at hb
  choose p hp he using hb
  obtain ⟨z, hz, φ, hφ, h⟩ := (compact_box T R).tendsto_subseq hp
  have ht : T ∈ Ico (0 : ℝ) 1 := ⟨hz.1.1.trans hz.1.2, hT⟩
  have hi := (tendsto_atTop_mono ha tendsto_id).comp hφ.tendsto_atTop
  let Y : Family ε C :=
    ⟨X.index ∘ a ∘ φ, X.growth.comp hi, X.f ∘ a ∘ φ, fun r => X.valid (a (φ r))⟩
  have h₁ := Y.along_rhs hg ht (fun r => hp (φ r)) hz h k
  have h₂ := ((smooth_limit_rhs hg ht).joint k z ⟨hz.1, mem_univ _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨h, Eventually.of_forall (fun r => ⟨(hp (φ r)).1, mem_univ _⟩)⟩)
  have hw := h₂.dist h₁
  change Tendsto _ _ (𝓝 (dist (jet k (fun t => movingRhs ε (1 - t) (g t)) z)
    (jet k (fun t => movingRhs ε (1 - t) (g t)) z))) at hw
  rw [dist_self] at hw
  obtain ⟨r, hr⟩ := (hw.eventually_lt_const hδ).exists
  exact (he (φ r)).not_gt hr

/-- The complete sequence of differentiated right-hand sides converges
uniformly on each compact subset, with no restriction on spatial order. -/
theorem Family.tendsto_rhs (X : Family ε C) (hg : Controlled ε A g) (k : ℕ)
    {K : Set (ℝ × Phase)} (hc : IsCompact K) (hs : K ⊆ Ico 0 1 ×ˢ univ) :
    TendstoUniformlyOn (fun r => jet k (delayedRhs ε (X.index r) (X.f r)))
      (jet k (fun t => movingRhs ε (1 - t) (g t))) atTop K := by
  obtain ⟨T, hT, R, hsub⟩ := compact_in_box hc hs
  exact (X.tendsto_rhs_box hg hT R k).mono hsub

/-- Continuation from compact cylinders to the entire slab uses the
same weights as for the densities themselves. -/
theorem Family.tendsto_rhs_scaled (X : Family ε C) (hg : Controlled ε A g) (hT : T < 1)
    (k : ℕ) :
    TendstoUniformlyOn (fun r => scaledJet k (delayedRhs ε (X.index r) (X.f r)))
      (scaledJet k (fun t => movingRhs ε (1 - t) (g t))) atTop (Icc 0 T ×ˢ univ) := by
  have hC (n : ℕ) := zero_lt_one.trans_le ((X.valid 0).one_le n)
  have hn : 0 < timeBound k T ε C := by
    have hs : 0 < ∑ m ∈ Finset.range (k + 1), C m :=
      (hC k).trans_le (Finset.single_le_sum (f := C) (fun m _ => (hC m).le)
        (Finset.mem_range.mpr (Nat.lt_succ_self k)))
    have hε := hg.pos
    have hs' := sub_pos.mpr hT
    unfold timeBound
    positivity
  refine tendsto_scaledJet_of_normBound hT k hn ?_ (fun R => X.tendsto_rhs_box hg hT R k)
  filter_upwards [X.covers hT] with r hr t ht
  exact ⟨1 - t, sub_le_sub_left ht.2 _, rhs_norm (X.valid r) hT hr ht k⟩

/-- First time derivative of a full spatial derivative, taken from the
right at the initial time. -/
def dtJet (k : ℕ) (u : ℝ → Phase → ℝ) (z : ℝ × Phase) : Jet k :=
  derivWithin (fun t => iteratedFDeriv ℝ k (u t) z.2) (Ico 0 1) z.1

/-- Commutation of the spatial and time derivatives at times lying
strictly before the end of the interval of existence. -/
private theorem dtJet_eq {u v : ℝ → Phase → ℝ} (hu : Linear.SpatiallySmooth 0 T u)
    (hv : Linear.SpatiallySmooth 0 T v)
    (he : ∀ t ∈ Icc (0 : ℝ) T, ∀ q,
      HasDerivWithinAt (fun r => u r q) (v t q) (Icc 0 T) t)
    (k : ℕ) (hz : z.1 ∈ Ico (0 : ℝ) 1) (ht : z.1 < T) : dtJet k u z = jet k v z := by
  have h := hu.hasDerivWithinAt_iteratedFDeriv hv he k z.1 ⟨hz.1, ht.le⟩ z.2
  refine (h.mono_of_mem_nhdsWithin ?_).derivWithin (uniqueDiffOn_Ico _ _ _ hz)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with t h₁ h₂
  exact ⟨h₁.1, h₂.le⟩

/-- Time derivative of the limiting spatial jets computed from the equation. -/
theorem dtJet_limit (hg : Controlled ε A g) (k : ℕ) (hz : z.1 ∈ Ico (0 : ℝ) 1) :
    dtJet k g z = jet k (fun t => movingRhs ε (1 - t) (g t)) z := by
  obtain ⟨S, ht, hS⟩ := exists_between hz.2
  have hs : S ∈ Ico (0 : ℝ) 1 := ⟨hz.1.trans ht.le, hS⟩
  exact dtJet_eq (hg.joint S hs) (smooth_limit_rhs hg hs)
    (fun _ hu q => (hg.equation (Icc_subset_Ico_right hS hu) q).mono
      (Icc_subset_Ico_right hS)) k hz ht

/-- Derivative identification on a common tail, including the joins of
the successive delay intervals. -/
private theorem Family.eventually_dtJet (X : Family ε C) (hT : T < 1) (k : ℕ) :
    ∀ᶠ r in atTop, EqOn (jet k (delayedRhs ε (X.index r) (X.f r)))
      (dtJet k (X.f r)) (Icc 0 T ×ˢ univ) := by
  filter_upwards [(tendsto_horizon.comp X.growth).eventually_const_lt hT] with r hr z hz
  exact (dtJet_eq (X.valid r).smooth (X.valid r).rhs_smooth (X.valid r).equation k
    (Icc_subset_Ico_right hT hz.1) (hz.1.2.trans_lt hr)).symm

/-- Joint convergence of the first time derivatives and every spatial
derivative thereof on arbitrary compact sets before focusing. -/
theorem Family.tendsto_dt (X : Family ε C) (hg : Controlled ε A g) (k : ℕ)
    {K : Set (ℝ × Phase)} (hc : IsCompact K) (hs : K ⊆ Ico 0 1 ×ˢ univ) :
    TendstoUniformlyOn (fun r => dtJet k (X.f r)) (dtJet k g) atTop K := by
  obtain ⟨T, hT, _, hsub⟩ := compact_in_box hc hs
  refine ((X.tendsto_rhs hg k hc hs).congr ?_).congr_right ?_
  · filter_upwards [X.eventually_dtJet hT k] with r hr z hz
    exact hr ⟨(hsub hz).1, mem_univ _⟩
  · exact fun _ hz => (dtJet_limit hg k (hs hz).1).symm

/-- Uniform convergence of time derivatives at every spatial order over
an entire pre-focusing slab, with the same power of D as in `scaledJet`. -/
theorem Family.tendsto_dt_scaled (X : Family ε C) (hg : Controlled ε A g)
    (hT : T < 1) (k : ℕ) :
    TendstoUniformlyOn (fun r z => (D (bracket z.2.2) ^ (k - 2))⁻¹ • dtJet k (X.f r) z)
      (fun z => (D (bracket z.2.2) ^ (k - 2))⁻¹ • dtJet k g z) atTop (Icc 0 T ×ˢ univ) := by
  refine ((X.tendsto_rhs_scaled hg hT k).congr ?_).congr_right ?_
  · filter_upwards [X.eventually_dtJet hT k] with r hr z hz
    rw [scaledJet, hr hz]
  · intro z hz
    rw [scaledJet, ← dtJet_limit hg k (Icc_subset_Ico_right hT hz.1)]

/-- In particular the first time derivatives converge uniformly through
two spatial orders on the whole slab, without any weights. -/
theorem Family.tendsto_dt_slab (X : Family ε C) (hg : Controlled ε A g)
    (hT : T < 1) {k : ℕ} (hk : k ≤ 2) :
    TendstoUniformlyOn (fun r => dtJet k (X.f r)) (dtJet k g) atTop (Icc 0 T ×ˢ univ) := by
  simpa only [Nat.sub_eq_zero_of_le hk, pow_zero, inv_one, one_smul] using
    X.tendsto_dt_scaled hg hT k

end Landau.Limit
