module

public import BoltzmannSoft.Mild.Equation
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The signed Picard iteration before focusing

At the start of §2.4, preceding `eq:product` (2.8), the signed integral
map contracts on the weighted ball of radius 2d. Theorems
`signedMap_ball` and `signedMap_contract` verify this for all times covered
by `eq:line` (2.1), including the whole future half-line when γ > −2.
The integrated equation identifies the positive fixed point as the limit
in `IsMildFixedPoint.signed_picard_uniform`, with an explicit geometric
rate in `IsMildFixedPoint.signed_picard_gap`. The separate regularity
argument uses differences of the limit directly.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft

/-- The signed Borel ball of §2.4 in the true weighted supremum norm. -/
def SignedBall (k : Kernel) (R : ℝ) (f : Gas) : Prop :=
  BorelGas f ∧ ∀ t x v, |f t x v| ≤ R * envelope k t x v

/-- The undamped signed map in §2.4, extended by zero off the
continuation interval of the positive fixed point. -/
def signedMap (k : Kernel) (d : ℝ) (f : Gas) : Gas :=
  fun t x v => if 0 ≤ t ∧ inTime k t then free k d t x v +
    ∫ s in Icc 0 t, gain k f f s (flight t s x v) v -
      f s (flight t s x v) v * loss k f s (flight t s x v) v else 0

variable {k : Kernel} {A B D d t L : ℝ} {f g : Gas}

/-- Taking the absolute value puts a nonnegative gas in the signed ball. -/
theorem GasBall.signed (hf : GasBall k A f) : SignedBall k A f := ⟨hf.1,hf.abs_le⟩

/-- The signed map preserves joint Borel measurability. -/
theorem signedMap_measurable (k : Kernel) (d : ℝ) (hf : BorelGas f) :
    BorelGas (signedMap k d f) := by
  let X := (ℝ × Vel × Vel) × ℝ
  have hm := ((gain_measurable k hf hf).sub (hf.mul (loss_measurable k hf))).comp
    (show Measurable (fun z : X =>
      (z.2,flight z.1.1 z.2 z.1.2.1 z.1.2.2,z.1.2.2)) by unfold flight; fun_prop)
  have hj := measurable_interval_integral hm
    (show Measurable (fun _ : ℝ × Vel × Vel => (0 : ℝ)) from measurable_const) measurable_fst
  have hfree := ((free_analytic k d).contDiff (n := 1)).continuous.measurable
  exact Measurable.ite ((solutionTimes_measurable k).preimage measurable_fst)
    (hfree.add hj) measurable_const

/-- Restriction of the global pointwise estimate to the continuation slab. -/
theorem SignedBall.bound (hf : SignedBall k A f) :
    ∀ s ∈ Icc (0 : ℝ) L, ∀ y w, |f s y w| ≤ A * envelope k s y w :=
  fun s _ => hf.2 s

/-- The bilinear loss term evaluated along a free line. -/
private def signedLoss (k : Kernel) (f g : Gas) (t : ℝ) (x v : Vel) (s : ℝ) : ℝ :=
  f s (flight t s x v) v * loss k g s (flight t s x v) v

private theorem signedLoss_dom (hf : SignedBall k A f) (g : Gas)
    (t : ℝ) (x v : Vel) (s : ℝ) :
    ‖signedLoss k f g t x v s‖ ≤ A * envelope k t x v * |loss k g s (flight t s x v) v| := by
  rw [Real.norm_eq_abs,signedLoss,abs_mul]
  have hs := hf.2 s (flight t s x v) v
  rw [envelope,focus_on_line] at hs
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

private theorem signedLoss_bound (hf : SignedBall k A f) (hg : SignedBall k B g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : t ≤ L) (x v : Vel) (hL : inTime k L) :
    IntegrableOn (signedLoss k f g t x v) (Icc 0 t) ∧
    |∫ s in Icc 0 t, signedLoss k f g t x v s| ≤
      SmallData.lineConstant k * A * B * envelope k t x v := by
  let F := fun s => loss k g s (flight t s x v) v
  have hm : Measurable (fun s : ℝ => (s,flight t s x v,v)) := by unfold flight; fun_prop
  have hme' := (hf.1.comp hm).mul ((loss_measurable k hg.1).comp hm)
  have hme : Measurable (signedLoss k f g t x v) := hme'
  have hi : IntegrableOn F (Icc 0 t) :=
    (weighted_loss_integrable_on L k hg.1 hg.bound t x v).mono_set (Icc_subset_Icc le_rfl ht)
  have h := hi.integrable.abs.const_mul (A * envelope k t x v)
  have hh : ∀ᵐ s ∂volume.restrict (Icc 0 t),
      ‖signedLoss k f g t x v s‖ ≤ A * envelope k t x v * |F s| :=
    Eventually.of_forall (signedLoss_dom hf g t x v)
  refine ⟨h.mono' hme.aestronglyMeasurable hh,?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (f := signedLoss k f g t x v) h hh).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (integrated_abs_loss_on L k hg.1 hg.bound hb le_rfl ht x v hL)
    (mul_nonneg ha (envelope_pos k t x v).le)).trans_eq (by ring)

private theorem signedLoss_diff (hf : SignedBall k A f) (hg : SignedBall k B g)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hD : 0 ≤ D) (hgap : GasGap k D f g)
    (ht : t ≤ L) (x v : Vel) (hL : inTime k L) :
    |(∫ s in Icc 0 t, signedLoss k f f t x v s) -
      ∫ s in Icc 0 t, signedLoss k g g t x v s| ≤
      SmallData.lineConstant k * (A+B) * D * envelope k t x v := by
  have hd : SignedBall k D (f-g) := ⟨hf.1.sub hg.1, hgap⟩
  have h₁ := signedLoss_bound hd hf hD ha ht x v hL
  have h₂ := signedLoss_bound hg hd hb hD ht x v hL
  have he : (fun s => signedLoss k f f t x v s - signedLoss k g g t x v s)
      =ᵐ[volume.restrict (Icc 0 t)]
        (fun s => signedLoss k (f-g) f t x v s + signedLoss k g (f-g) t x v s) := by
    refine ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht) ?_
    filter_upwards [weighted_loss_ae_on L k hf.1 hf.bound t x v,
      weighted_loss_ae_on L k hg.1 hg.bound t x v] with s hs₁ hs₂
    simp only [signedLoss,loss,Pi.sub_apply,mul_sub,integral_sub hs₁.1 hs₂.1]
    ring
  rw [← integral_sub (signedLoss_bound hf hf ha ha ht x v hL).1
    (signedLoss_bound hg hg hb hb ht x v hL).1,integral_congr_ae he,integral_add h₁.1 h₂.1]
  exact (abs_add_le _ _).trans ((add_le_add h₁.2 h₂.2).trans_eq (by ring))

/-- Each signed iterate has a genuine time-integrable collision source on every line. -/
theorem SignedBall.line_integrable (hf : SignedBall k A f) (ha : 0 ≤ A)
    (ht : t ≤ L) (x v : Vel) (hL : inTime k L) :
    IntegrableOn (fun s => gain k f f s (flight t s x v) v -
      f s (flight t s x v) v * loss k f s (flight t s x v) v) (Icc 0 t) :=
  ((weighted_gain_integrable_on L k hf.1 hf.1 hf.bound hf.bound t x v).mono_set
    (Icc_subset_Icc le_rfl ht)).sub (signedLoss_bound hf hf ha ha ht x v hL).1

private theorem signedMap_eq (d : ℝ) (hf : SignedBall k A f) (ha : 0 ≤ A)
    (ht : 0 ≤ t ∧ inTime k t) (x v : Vel) :
    signedMap k d f t x v = free k d t x v +
      ((∫ s in Icc 0 t, gain k f f s (flight t s x v) v) -
        ∫ s in Icc 0 t, signedLoss k f f t x v s) := by
  have hi := (weighted_gain_integrable_on t k hf.1 hf.1 hf.bound hf.bound t x v).mono_set
    (Icc_subset_Icc le_rfl (le_refl t))
  rw [signedMap,ite_eq_left ht,← integral_sub hi (signedLoss_bound hf hf ha ha (le_refl t) x v ht.2).1]
  rfl


/-- The two signed collision terms together cost at most 8Cd² in the weighted norm. -/
theorem signedMap_ball (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (f : Gas) (hf : SignedBall k (2 * d) f) : SignedBall k (2 * d) (signedMap k d f) := by
  refine ⟨signedMap_measurable k d hf.1,fun t x v => ?_⟩
  have ha : 0 ≤ 2 * d := by positivity
  have hw := (envelope_pos k t x v).le
  by_cases ht : 0 ≤ t ∧ inTime k t
  · rw [signedMap_eq d hf ha ht]
    have hf' : |free k d t x v| ≤ d * envelope k t x v := by
      rw [abs_of_pos (show 0 < free k d t x v from datum_pos hd k _ _)]
      exact free_le_envelope k hd.le t x v
    have hg := integrated_abs_gain_on t k hf.1 hf.1 hf.bound hf.bound ha ha le_rfl (le_refl t) x v ht.2
    have hl := (signedLoss_bound hf hf ha ha (le_refl t) x v ht.2).2
    refine (abs_add_le _ _).trans ((add_le_add hf' ((abs_sub _ _).trans
      (add_le_add (abs_integral_le_integral_abs.trans hg) hl))).trans ?_)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (SmallData.iteration_bounds hd hs).2.1 hw)
    ring
  · rw [signedMap,ite_eq_right ht,abs_zero]
    exact mul_nonneg ha hw

/-- The signed contraction factor 8Cd is at most one half. -/
theorem signedMap_contract (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (f g : Gas) (hf : SignedBall k (2 * d) f) (hg : SignedBall k (2 * d) g)
    (D : ℝ) (hD : 0 ≤ D) (hgap : GasGap k D f g) :
    GasGap k (D / 2) (signedMap k d f) (signedMap k d g) := by
  intro t x v
  have ha : 0 ≤ 2 * d := by positivity
  have hw := (envelope_pos k t x v).le
  by_cases ht : 0 ≤ t ∧ inTime k t
  · rw [signedMap_eq d hf ha ht,signedMap_eq d hg ha ht,
      add_sub_add_left_eq_sub,sub_sub_sub_comm]
    have hi := (weighted_gain_integrable_on t k hf.1 hf.1 hf.bound hf.bound t x v).mono_set
      (Icc_subset_Icc le_rfl (le_refl t))
    have hj := (weighted_gain_integrable_on t k hg.1 hg.1 hg.bound hg.bound t x v).mono_set
      (Icc_subset_Icc le_rfl (le_refl t))
    rw [← integral_sub hi hj]
    have h := integrated_gain_diff_on t k hf.1 hg.1 hf.bound hg.bound (fun s _ => hgap s)
      ha ha hD le_rfl (le_refl t) x v ht.2
    refine (abs_sub _ _).trans ((add_le_add (abs_integral_le_integral_abs.trans h)
      (signedLoss_diff hf hg ha ha hD hgap (le_refl t) x v ht.2)).trans ?_)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (SmallData.iteration_bounds hd hs).2.2.2.1 hD) hw).trans_eq ?_)
    · ring
    · ring
  · rw [signedMap,signedMap,ite_eq_right ht,ite_eq_right ht,sub_zero,abs_zero]
    exact mul_nonneg (by positivity) hw

/-- Every undamped Picard iterate belongs to the signed Borel ball. -/
theorem signed_picard_ball (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) : SignedBall k (2 * d) (picard (signedMap k d) n) := by
  induction n with
  | zero =>
    rw [picard]
    refine ⟨measurable_const, fun t x v => ?_⟩
    rw [abs_zero]
    exact mul_nonneg (by positivity) (envelope_pos k t x v).le
  | succ n ih =>
    rw [picard]
    exact signedMap_ball k hd hs _ ih

/-- The signed recursion along a free line issued from the point y at time zero. -/
theorem signed_picard_equation (k : Kernel) (d : ℝ) (n : ℕ) (ht : t ∈ Icc (0 : ℝ) 2)
    (y v : Vel) :
    picard (signedMap k d) (n+1) t (y + t • v) v = datum k d y v +
      ∫ s in Icc 0 t, gain k (picard (signedMap k d) n) (picard (signedMap k d) n)
        s (y + s • v) v - picard (signedMap k d) n s (y + s • v) v *
          loss k (picard (signedMap k d) n) s (y + s • v) v := by
  have hh : 0 ≤ t ∧ inTime k t := ⟨ht.1,(inTime_two k).mono ht.2⟩
  simp only [picard,signedMap,ite_eq_left hh,flight_characteristic,free,add_sub_cancel_right]

/-- The integrated equation identifies the positive solution as a signed fixed point. -/
theorem IsMildFixedPoint.signedMap_eq (hf : IsMildFixedPoint k d f) :
    signedMap k d f = f := by
  funext t x v
  by_cases ht : 0 ≤ t ∧ inTime k t
  · rw [signedMap,ite_eq_left ht]
    exact (hf.line_global ht.1 x v ht.2).2.symm
  · have h := congrFun (congrFun (congrFun hf.2 t) x) v
    rw [mildMap,ite_eq_right ht] at h
    rw [signedMap,ite_eq_right ht,h]

/-- Each iterate halves the weighted error to the positive solution. -/
theorem IsMildFixedPoint.signed_picard_gap (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (n : ℕ) :
    GasGap k (2 * d * (1 / 2) ^ n) (picard (signedMap k d) n) f := by
  induction n with
  | zero =>
    intro t x v
    rw [picard,zero_sub,abs_neg,pow_zero,mul_one]
    exact hf.1.abs_le t x v
  | succ n ih =>
    have h := signedMap_contract k hd hs _ _ (signed_picard_ball k hd hs n)
      hf.1.signed _ (by positivity) ih
    rw [hf.signedMap_eq] at h
    rw [picard,show 2 * d * (1 / 2 : ℝ) ^ (n+1) = 2 * d * (1 / 2) ^ n / 2 by ring]
    exact h

/-- Weighted uniform convergence of signed Picard iterates, even through focusing. -/
theorem IsMildFixedPoint.signed_picard_uniform (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    TendstoUniformly
      (fun n (p : ℝ × Vel × Vel) => picard (signedMap k d) n p.1 p.2.1 p.2.2 /
        envelope k p.1 p.2.1 p.2.2)
      (fun p => f p.1 p.2.1 p.2.2 / envelope k p.1 p.2.1 p.2.2) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have h : Tendsto (fun n : ℕ => 2 * d * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * d)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  intro p
  have hw := envelope_pos k p.1 p.2.1 p.2.2
  rw [dist_comm,Real.dist_eq,← sub_div,abs_div,abs_of_pos hw]
  exact ((div_le_iff₀ hw).mpr (hf.signed_picard_gap hd hs n _ _ _)).trans_lt hn

end BoltzmannSoft
