module

public import BoltzmannBlowup.Torus.Conservation.SlabMapContinuity
public import BoltzmannBlowup.Torus.Conservation.CharDerivative

/-!
# Continuity of the slab solution before and through the focus

The continuity statements of §2.4 and §3.4. The Picard iterates of the
positive map `eq:map` (2.7) are continuous on `[0,2] × ℝ⁶`
(`slabMap_continuousOn`) and converge uniformly, since the weighted gap
decays geometrically and the weight `W` is bounded. The right side of
`eq:boltz` (1.1) is continuous before the focus (`collisionRhs_continuousOn`);
the fundamental theorem of calculus on the integrated equation then gives the
equation along every characteristic before time one. On the zero-velocity
characteristic at the origin the time derivative tends to `-∞`, the second
limit of `eq:sing` (1.3).

Two clauses are stated in the form in which they hold:
* integrability of the velocity slices holds for `t ≠ 1` only: at
  `t = 1` and `x = 0` the slice is bounded below by a multiple of `B`,
  which is not integrable;
* the characteristic derivative at `t = 0` is one-sided, since the
  slab solution vanishes for negative times.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Torus

/-- The slab solution lies in the weighted ball of radius `2d`. -/
theorem slabSol_wball {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) : WBall W (2 * d) (slabSol d) := by
  obtain ⟨hb, hfix, -, -, hbd⟩ := slabSol_spec hd hds
  refine ⟨hb, fun t x v => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · exact ⟨(hbd t ht x v).1, (hbd t ht x v).2.1⟩
  · rw [← hfix, slabMap_out _ _ ht]
    exact ⟨le_rfl, by have := W_pos t x v; positivity⟩

/-- The Picard iterates lie in the weighted ball of radius `2d`. -/
private theorem slabIter_wball {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (n : ℕ) :
    WBall W (2 * d) (slabIter d n) := by
  induction n with
  | zero => exact ⟨measurable_const, fun t x v => ⟨le_rfl, by have := W_pos t x v; positivity⟩⟩
  | succ n ih =>
    exact slabMap_ball W_lineWeight₀ Cρ₀_nonneg Cg₀_nonneg (datum_continuous d)
      (fun x v => ⟨(datum_pos hd x v).le, datum_le_W hd.le x v⟩) hd (small_of_le hds) _ ih

/-- The Picard iterates are continuous on the slab. -/
theorem slabIter_continuousOn {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) (n : ℕ) :
    ContinuousOn (fun p : ℝ × Vel × Vel => slabIter d n p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih => exact slabMap_continuousOn (slabIter_wball hd hds n) ih

/-- The Picard iterates converge uniformly. -/
theorem slabIter_tendstoUniformly {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    TendstoUniformly (fun n (p : ℝ × Vel × Vel) => slabIter d n p.1 p.2.1 p.2.2)
      (fun p => slabSol d p.1 p.2.1 p.2.2) atTop := by
  obtain ⟨f, -, -, hlim, hrate⟩ := wball_iteration W_lineWeight₀.pos (by positivity : 0 ≤ 2 * d)
    (slabMap (datum d)) (slabMap_ball W_lineWeight₀ Cρ₀_nonneg Cg₀_nonneg (datum_continuous d)
      (fun x v => ⟨(datum_pos hd x v).le, datum_le_W hd.le x v⟩) hd (small_of_le hds))
    (slabMap_contract W_lineWeight₀ Cρ₀_nonneg Cg₀_nonneg
      (fun x v => ⟨(datum_pos hd x v).le, datum_le_W hd.le x v⟩) hd (small_of_le hds))
  obtain ⟨-, -, hlim', -⟩ := slabSol_spec hd hds
  have hf : f = slabSol d := by
    funext t x v
    exact tendsto_nhds_unique (hlim t x v) (hlim' t x v)
  subst hf
  obtain ⟨C, hC, hW⟩ := W_bounded
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have ht : Tendsto (fun n : ℕ => 2 * (2 * d) * (1 / 2 : ℝ) ^ n * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 * (2 * d))).mul_const C
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn p
  rw [dist_comm, Real.dist_eq]
  refine lt_of_le_of_lt ((hrate n p.1 p.2.1 p.2.2).trans ?_) hn
  exact mul_le_mul_of_nonneg_left (hW _ _ _) (by positivity)

/-- The slab solution is continuous on the slab. -/
theorem slabSol_continuousOn {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁) :
    ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ) :=
  (slabIter_tendstoUniformly hd hds).tendstoUniformlyOn.continuousOn
    (Eventually.of_forall (slabIter_continuousOn hd hds)).frequently

/-- The characteristic derivative of the slab solution before the focus. -/
theorem slabSol_hasDerivWithinAt {d : ℝ} (hd : 0 < d) (hds : d ≤ ε₁)
    (hrhs : ContinuousOn (fun p : ℝ × Vel × Vel => collisionRhs κ (slabSol d) p.1 p.2.1 p.2.2)
      (Ico 0 1 ×ˢ univ)) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) (y v : Vel) :
    HasDerivWithinAt (fun s => slabSol d s (y + s • v) v)
      (collisionRhs κ (slabSol d) t (y + t • v) v) (Ici 0) t := by
  have hml := slabSol_mildLine hd hds (y, v)
  let G := fun u : ℝ => collisionRhs κ (slabSol d) u (y + u • v) v
  have hi : IntegrableOn G (Icc (0 : ℝ) 2) := hml.gain_time.sub hml.loss_time
  have ht2 : t ∈ Icc (0 : ℝ) 2 := ⟨ht.1, by linarith [ht.2]⟩
  have hcont : ContinuousWithinAt G (Icc 0 2) t := by
    have hmap : MapsTo (fun u : ℝ => (u, y + u • v, v)) (Ico (0 : ℝ) 1) (Ico 0 1 ×ˢ univ) :=
      fun _ hu => ⟨hu, mem_univ _⟩
    have hcu : Continuous (fun u : ℝ => (u, y + u • v, v)) := by fun_prop
    have h1 : ContinuousWithinAt G (Ico (0 : ℝ) 1) t :=
      (hrhs.comp hcu.continuousOn hmap) t ht
    refine h1.mono_of_mem_nhdsWithin ?_
    have : Icc (0 : ℝ) 2 ∩ Iio 1 ⊆ Ico (0 : ℝ) 1 := fun u hu => ⟨hu.1.1, hu.2⟩
    exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)) this
  have hmeas : StronglyMeasurableAtFilter G (𝓝[Icc 0 2] t) volume :=
    ⟨_, self_mem_nhdsWithin, hi.aestronglyMeasurable⟩
  have hInt : IntervalIntegrable G volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hi.mono_set (Icc_subset_Icc le_rfl ht2.2))
  let : Fact (t ∈ Icc (0 : ℝ) 2) := ⟨ht2⟩
  have h := intervalIntegral.integral_hasDerivWithinAt_right hInt (s := Icc 0 2) hmeas hcont
  have he (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) :
      slabSol d u (y + u • v) v = datum d y v + ∫ r in (0 : ℝ)..u, G r := by
    rw [hml.equation u hu, intervalIntegral.integral_of_le hu.1, integral_Icc_eq_integral_Ioc]
  have h2 := (h.const_add (datum d y v)).congr he (he t ht2)
  refine h2.mono_of_mem_nhdsWithin ?_
  have : Ici (0 : ℝ) ∩ Iio 2 ⊆ Icc 0 2 := fun u hu => ⟨hu.1, hu.2.le⟩
  exact mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith [ht.2]))) this

/-- Continuity of the slab solution, the equation along characteristics before time one
and the blow-down of the time derivative at the origin. -/
theorem slab_continuity : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ∀ d : ℝ, 0 < d → d ≤ ε →
    ContinuousOn (fun p : ℝ × Vel × Vel => slabSol d p.1 p.2.1 p.2.2) (Icc 0 2 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × Vel × Vel => collisionRhs κ (slabSol d) p.1 p.2.1 p.2.2)
      (Ico 0 1 ×ˢ univ) ∧
    (∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ x, Integrable (slabSol d t x)) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, ∀ y v, HasDerivWithinAt (fun s => slabSol d s (y + s • v) v)
      (collisionRhs κ (slabSol d) t (y + t • v) v) (Ici 0) t) ∧
    Tendsto (fun t => deriv (fun s => slabSol d s 0 0) t) (𝓝[<] 1) atBot := by
  refine ⟨ε₁, ε₁_pos, le_rfl, fun d hd hds => ?_⟩
  have hball := slabSol_wball hd hds
  have hc := slabSol_continuousOn hd hds
  have hrhs : ContinuousOn (fun p : ℝ × Vel × Vel => collisionRhs κ (slabSol d) p.1 p.2.1 p.2.2)
      (Ico 0 1 ×ˢ univ) := collisionRhs_continuousOn hball hc
  have hder := slabSol_hasDerivWithinAt hd hds hrhs
  refine ⟨hc, hrhs, fun t ht h1 x => ?_, hder, ?_⟩
  · exact (W_slice_integrable ht h1 x).const_mul (2 * d) |>.mono'
      ((hball.1.comp (show Measurable (fun w : Vel => (t, x, w)) by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hball.2 t x w).1]
        exact (hball.2 t x w).2)
  · refine (slabSol_rhs_atBot hd hds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have h := (hder t ⟨ht.1.le, ht.2⟩ 0 0).hasDerivAt (Ici_mem_nhds ht.1)
    simp only [smul_zero, add_zero] at h
    exact h.deriv.symm

/-- A function whose phase slices are C¹ with jointly continuous phase derivative and
which is differentiable along free characteristics with continuous derivative is C¹. -/
theorem contDiffOn_one_of_characteristic {g R : ℝ → Vel → Vel → ℝ} {a b : ℝ}
    (hz : ∀ t ∈ Ico a b, ContDiff ℝ 1 (fun z : Vel × Vel => g t z.1 z.2))
    (hdz : ContinuousOn (fun p : ℝ × Vel × Vel =>
      fderiv ℝ (fun z : Vel × Vel => g p.1 z.1 z.2) p.2) (Ico a b ×ˢ univ))
    (hR : ContinuousOn (fun p : ℝ × Vel × Vel => R p.1 p.2.1 p.2.2) (Ico a b ×ˢ univ))
    (hchar : ∀ t ∈ Ico a b, ∀ y v, HasDerivWithinAt (fun s => g s (y + s • v) v)
      (R t (y + t • v) v) (Ici a) t) :
    ContDiffOn ℝ 1 (fun p : ℝ × Vel × Vel => g p.1 p.2.1 p.2.2) (Ico a b ×ˢ univ) :=
  contDiffOn_one_of_characteristic' hz hdz hR hchar

end BoltzmannBlowup.Torus
