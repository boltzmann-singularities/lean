module

public import BoltzmannSoft.Plane.Mild.Bounds
public import BoltzmannSoft.Plane.Interval

/-!
# Positive mild iteration on the continuation interval

The map of `eq:map` (2.4) contracts the Borel ball in the pointwise
weighted norm. `positiveMap` works for every continuous datum on the weighted ball,
including the analytic profile (1.2). `exists_mildFixedPoint` gives a single representative
on all characteristics. `IsMildFixedPoint.bounds` proves `eq:approx`
(2.5), with a threshold independent of the angular kernel.

This is the two-dimensional case of Remark 4, at the end of §2.6.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannSoft.Plane

/-- Decidability used to extend the Borel iteration by zero. -/
instance inTimeDecidable (k : Kernel) (t : ℝ) : Decidable (inTime k t) := by
  unfold inTime
  infer_instance

/-- The integral term of (2.4), including the damping factor. -/
def integratedGain (k : Kernel) (f : Gas) (t : ℝ) (x v : Vel) : ℝ :=
  ∫ u in Icc 0 t, attenuation k f u t x v * gain k f f u (flight t u x v) v

/-- The class of continuous data for the positive iteration, before imposing smallness. -/
structure AdmissibleDatum (k : Kernel) (d : ℝ) (a : Vel → Vel → ℝ) : Prop where
  /-- Joint continuity at time zero. -/
  continuous : Continuous (fun z : Vel × Vel => a z.1 z.2)
  /-- The initial nonnegative Gaussian barrier. -/
  bound : ∀ x v, 0 ≤ a x v ∧ a x v ≤ d * envelope k 0 x v

/-- The datum (1.2) meets the assumptions in the envelope. -/
theorem admissible_datum (k : Kernel) {d : ℝ} (hd : 0 < d) :
    AdmissibleDatum k d (datum k d) := by
  refine ⟨(datum_smooth k d).continuous, fun x v => ⟨(datum_pos hd k x v).le, ?_⟩⟩
  simpa [free] using free_le_envelope k hd.le 0 x v

/-- The transported data satisfy the same bound at every time. -/
theorem AdmissibleDatum.transport {k : Kernel} {d : ℝ} {a : Vel → Vel → ℝ}
    (ha : AdmissibleDatum k d a) (t : ℝ) (x v : Vel) :
    0 ≤ a (x - t • v) v ∧ a (x - t • v) v ≤ d * envelope k t x v := by
  have he : focusY 0 (x - t • v) v = focusY t x v := by unfold focusY; module
  simpa only [envelope, he] using ha.bound (x - t • v) v

/-- The positive map (2.4) for general data, extended by zero outside the time interval. -/
def positiveMap (k : Kernel) (a : Vel → Vel → ℝ) (f : Gas) : Gas :=
  fun t x v => if 0 ≤ t ∧ inTime k t then
    attenuation k f 0 t x v * a (x - t • v) v + integratedGain k f t x v else 0

/-- The fixed point for the general data in the envelope. -/
def IsPositiveSolution (k : Kernel) (d : ℝ) (a : Vel → Vel → ℝ) (f : Gas) : Prop :=
  GasBall k (2 * d) f ∧ positiveMap k a f = f

/-- The positive map specialised to (1.2). -/
def mildMap (k : Kernel) (d : ℝ) (f : Gas) : Gas :=
  fun t x v => if 0 ≤ t ∧ inTime k t then
    attenuation k f 0 t x v * free k d t x v + integratedGain k f t x v else 0

/-- A solution of the positive iteration in its nonnegative Borel ball. -/
def IsMildFixedPoint (k : Kernel) (d : ℝ) (f : Gas) : Prop :=
  GasBall k (2 * d) f ∧ mildMap k d f = f

variable {k : Kernel} {R d D : ℝ} {a : Vel → Vel → ℝ} {f g : Gas}

/-- Measurability of the integral term in (2.4), including the endpoints. -/
theorem integratedGain_measurable (k : Kernel) (hf : BorelGas f) :
    BorelGas (integratedGain k f) := by
  let X := (ℝ × Vel × Vel) × ℝ
  have ha := (attenuation_measurable k hf).comp
    (show Measurable (fun z : X => (z.2,z.1.1,z.1.2.1,z.1.2.2)) by fun_prop)
  have hg := (BoltzmannSoft.Plane.gain_measurable k hf hf).comp
    (show Measurable (fun z : X =>
      (z.2,flight z.1.1 z.2 z.1.2.1 z.1.2.2,z.1.2.2)) by unfold flight; fun_prop)
  exact measurable_interval_integral (ha.mul hg)
    (show Measurable (fun _ : ℝ × Vel × Vel => (0 : ℝ)) from measurable_const) measurable_fst

/-- The positive mild map acts on Borel representatives. -/
theorem positiveMap_measurable (k : Kernel)
    (ha₀ : Continuous (fun z : Vel × Vel => a z.1 z.2)) (hf : BorelGas f) :
    BorelGas (positiveMap k a f) := by
  have ha := (attenuation_measurable k hf).comp
    (show Measurable (fun z : ℝ × Vel × Vel => ((0 : ℝ),z.1,z.2.1,z.2.2)) by fun_prop)
  have hfree := ha₀.measurable.comp
    (show Measurable (fun p : ℝ × Vel × Vel => (p.2.1 - p.1 • p.2.2, p.2.2)) by fun_prop)
  have hg : Measurable (fun z : ℝ × Vel × Vel => integratedGain k f z.1 z.2.1 z.2.2) :=
    integratedGain_measurable k hf
  exact Measurable.ite ((solutionTimes_measurable k).preimage measurable_fst)
    ((ha.mul hfree).add hg) measurable_const

/-- Joint measurability for the special datum (1.2). -/
theorem mildMap_measurable (k : Kernel) (d : ℝ) (hf : BorelGas f) :
    BorelGas (mildMap k d f) :=
  positiveMap_measurable (a := datum k d) k (datum_smooth k d).continuous hf

/-- For nonnegative data the exponential never amplifies the gain. -/
theorem GasBall.attenuation_le_global (hf : GasBall k R f) {u t : ℝ}
    (hu : 0 ≤ u) (x v : Vel) : attenuation k f u t x v ≤ 1 :=
  attenuation_le_one_on t k (fun s _ => hf.nonneg s) hu le_rfl x v

/-- Specialisation to the compact interval around the focus. -/
theorem GasBall.attenuation_le (hf : GasBall k R f) {u t : ℝ}
    (hu : 0 ≤ u) (_ht : t ≤ 2) (x v : Vel) : attenuation k f u t x v ≤ 1 :=
  hf.attenuation_le_global hu x v

/-- Each integrand of (2.4) is integrable on its time interval. -/
theorem GasBall.damped_gain_integrable_global (hf : GasBall k R f) {t : ℝ}
    (x v : Vel) :
    IntegrableOn (fun u => attenuation k f u t x v * gain k f f u (flight t u x v) v)
      (Icc 0 t) := by
  have ha := (attenuation_measurable k hf.1).comp
    (show Measurable (fun u : ℝ => (u,t,x,v)) by fun_prop)
  have hg := (BoltzmannSoft.Plane.gain_measurable k hf.1 hf.1).comp
    (show Measurable (fun u : ℝ => (u,flight t u x v,v)) by unfold flight; fun_prop)
  refine (hf.gain_line_integrable_on t t x v).integrable.mono'
    (ha.mul hg).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have h := hf.gain_nonneg u (flight t u x v) v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (attenuation_pos _ _ _ _ _ _).le h)]
  exact mul_le_of_le_one_left h (hf.attenuation_le_global hu.1 x v)

/-- Specialisation to the compact interval around the focus. -/
theorem GasBall.damped_gain_integrable (hf : GasBall k R f) {t : ℝ}
    (_ht : t ≤ 2) (x v : Vel) :
    IntegrableOn (fun u => attenuation k f u t x v * gain k f f u (flight t u x v) v)
      (Icc 0 t) :=
  hf.damped_gain_integrable_global x v

/-- Nonnegative gain contribution to the mild solution. -/
theorem GasBall.integratedGain_nonneg (hf : GasBall k R f) (t : ℝ) (x v : Vel) :
    0 ≤ integratedGain k f t x v :=
  integral_nonneg fun u =>
    mul_nonneg (attenuation_pos k f u t x v).le (hf.gain_nonneg u (flight t u x v) v)

/-- Dropping the damping and enlarging the interval controls every
partial integral by the same function of the initial phase point. -/
theorem GasBall.integratedGain_le_on (T : ℝ) (hf : GasBall k R f) {t : ℝ} (ht : t ≤ T) (x v : Vel) :
    integratedGain k f t x v ≤ ∫ u in Icc (0 : ℝ) T, gain k f f u (flight t u x v) v := by
  have hi := hf.gain_line_integrable_on T t x v
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht
  refine (setIntegral_mono_on (hf.damped_gain_integrable_global x v)
    (hi.mono_set hsub) measurableSet_Icc (fun u hu => mul_le_of_le_one_left
      (hf.gain_nonneg _ _ _) (hf.attenuation_le_global hu.1 x v))).trans ?_
  exact setIntegral_mono_set hi (Eventually.of_forall fun u => hf.gain_nonneg u _ _)
    (ae_of_all volume hsub)

/-- Specialisation to the compact interval around the focus. -/
theorem GasBall.integratedGain_le (hf : GasBall k R f) {t : ℝ} (ht : t ≤ 2) (x v : Vel) :
    integratedGain k f t x v ≤ ∫ u in Icc (0 : ℝ) 2, gain k f f u (flight t u x v) v :=
  hf.integratedGain_le_on 2 ht x v

/-- Quadratic bound for the gain term in the positive map. -/
theorem GasBall.integratedGain_bound_global (hf : GasBall k R f) {t : ℝ} (x v : Vel) (hT : inTime k t) :
    integratedGain k f t x v ≤ SmallData.lineConstant k * R * R * envelope k t x v := by
  have hi := hf.gain_line_integrable_on t t x v
  refine (setIntegral_mono_on (hf.damped_gain_integrable_global x v)
    hi.integrable.abs measurableSet_Icc (fun u hu =>
      (mul_le_of_le_one_left (hf.gain_nonneg _ _ _) (hf.attenuation_le_global hu.1 x v)).trans
        (le_abs_self _))).trans ?_
  exact integrated_abs_gain_on t k hf.1 hf.1 (hf.bound_on t) (hf.bound_on t) hf.radius_nonneg hf.radius_nonneg
    le_rfl le_rfl x v hT

/-- Specialisation to the compact interval around the focus. -/
theorem GasBall.integratedGain_bound (hf : GasBall k R f) {t : ℝ} (_ht : t ≤ 2) (x v : Vel) :
    integratedGain k f t x v ≤ SmallData.lineConstant k * R * R * envelope k t x v :=
  hf.integratedGain_bound_global x v ((inTime_two k).mono _ht)

private theorem damped_diff {a b x y L : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hd : |a - b| ≤ L) :
    |a * x - b * y| ≤ |x - y| + L * |y| := by
  refine (abs_sub_le _ (a * y) _).trans ?_
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg ha]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha')
    (mul_le_mul_of_nonneg_right hd (abs_nonneg _))

/-- Lipschitz bound for the product of attenuation and gain, integrated
in time. Both coefficient errors are included. -/
theorem GasBall.integratedGain_diff_global (hf : GasBall k R f) (hg : GasBall k R g)
    (hD : 0 ≤ D) (hgap : GasGap k D f g) {t : ℝ} (x v : Vel) (hT : inTime k t) :
    |integratedGain k f t x v - integratedGain k g t x v| ≤
      (SmallData.lineConstant k * (R + R) * D +
       SmallData.lineConstant k * D * (SmallData.lineConstant k * R * R)) * envelope k t x v := by
  let C := SmallData.lineConstant k
  let F := fun u => gain k f f u (flight t u x v) v
  let G := fun u => gain k g g u (flight t u x v) v
  have hiF : IntegrableOn F (Icc 0 t) :=
    hf.gain_line_integrable_on t t x v
  have hiG : IntegrableOn G (Icc 0 t) :=
    hg.gain_line_integrable_on t t x v
  have hi := (hiF.integrable.sub hiG.integrable).abs
  have hj := hiG.integrable.abs.const_mul (C * D)
  have hl : 0 ≤ C := (SmallData.lineConstant_pos k).le
  unfold integratedGain
  rw [← integral_sub (hf.damped_gain_integrable_global x v) (hg.damped_gain_integrable_global x v),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.add hj) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [Real.norm_eq_abs]
    exact damped_diff (attenuation_pos _ _ _ _ _ _).le (hf.attenuation_le_global hu.1 x v)
      (attenuation_lipschitz_on t k hf.1 hg.1 (fun s _ => hf.nonneg s) (fun s _ => hg.nonneg s)
        (hf.bound_on t) (hg.bound_on t) (fun s _ => hgap s) hD hu.1 le_rfl x v hT)
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, integral_const_mul]
    refine (add_le_add
      (integrated_gain_diff_on t k hf.1 hg.1 (hf.bound_on t) (hg.bound_on t) (fun s _ => hgap s)
        hf.radius_nonneg hg.radius_nonneg hD le_rfl le_rfl x v hT)
      (mul_le_mul_of_nonneg_left
        (integrated_abs_gain_on t k hg.1 hg.1 (hg.bound_on t) (hg.bound_on t) hg.radius_nonneg hg.radius_nonneg
          le_rfl le_rfl x v hT) (mul_nonneg hl hD))).trans_eq ?_
    unfold C
    ring

/-- Specialisation to the compact interval around the focus. -/
theorem GasBall.integratedGain_diff (hf : GasBall k R f) (hg : GasBall k R g)
    (hD : 0 ≤ D) (hgap : GasGap k D f g) {t : ℝ} (_ht : t ≤ 2) (x v : Vel) :
    |integratedGain k f t x v - integratedGain k g t x v| ≤
      (SmallData.lineConstant k * (R + R) * D +
       SmallData.lineConstant k * D * (SmallData.lineConstant k * R * R)) * envelope k t x v :=
  hf.integratedGain_diff_global hg hD hgap x v ((inTime_two k).mono _ht)

/-- The radius of the image in (2.4) before imposing the smallness condition. -/
theorem positiveMap_radius (ha₀ : AdmissibleDatum k d a) (hd : 0 < d)
    (f : Gas) (hf : GasBall k (2 * d) f) :
    GasBall k (d + 4 * SmallData.lineConstant k * d ^ 2) (positiveMap k a f) := by
  refine ⟨positiveMap_measurable (a := a) k ha₀.continuous hf.1, fun t x v => ?_⟩
  have hw := (envelope_pos k t x v).le
  unfold positiveMap
  by_cases ht : 0 ≤ t ∧ inTime k t
  · rw [ite_eq_left ht]
    obtain ⟨hfree,hfreeB⟩ := ha₀.transport t x v
    refine ⟨add_nonneg (mul_nonneg (attenuation_pos _ _ _ _ _ _).le hfree)
      (hf.integratedGain_nonneg _ _ _), ?_⟩
    have ha := (mul_le_of_le_one_left hfree (hf.attenuation_le_global (t := t) le_rfl x v)).trans
      hfreeB
    refine (add_le_add ha (hf.integratedGain_bound_global x v ht.2)).trans ?_
    exact le_of_eq (by ring)
  · rw [ite_eq_right ht]
    have h := SmallData.lineConstant_pos k
    exact ⟨le_rfl, mul_nonneg (by positivity) hw⟩

/-- The common numerical threshold makes (2.4) preserve the ball of radius 2d. -/
theorem positiveMap_ball (ha₀ : AdmissibleDatum k d a) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (f : Gas) (hf : GasBall k (2 * d) f) : GasBall k (2 * d) (positiveMap k a f) := by
  have h := positiveMap_radius ha₀ hd f hf
  exact ⟨h.1, fun t x v => ⟨h.nonneg t x v, (h.le t x v).trans
    (mul_le_mul_of_nonneg_right (SmallData.iteration_bounds hd hs).1
      (envelope_pos k t x v).le)⟩⟩

/-- A Lipschitz factor of order d + d² for (2.4), before any
smallness condition is used. -/
def mapFactor (k : Kernel) (d : ℝ) : ℝ :=
  5 * SmallData.lineConstant k * d + 4 * SmallData.lineConstant k ^ 2 * d ^ 2

/-- Pointwise form of the weighted Lipschitz bound for (2.4). -/
theorem positiveMap_gap (ha₀ : AdmissibleDatum k d a) (hd : 0 < d)
    (f g : Gas) (hf : GasBall k (2 * d) f) (hg : GasBall k (2 * d) g)
    (D : ℝ) (hD : 0 ≤ D) (hgap : GasGap k D f g) :
    GasGap k (mapFactor k d * D) (positiveMap k a f) (positiveMap k a g) := by
  intro t x v
  have hw := (envelope_pos k t x v).le
  unfold positiveMap
  by_cases ht : 0 ≤ t ∧ inTime k t
  · rw [ite_eq_left ht, ite_eq_left ht, add_sub_add_comm, ← sub_mul]
    refine (abs_add_le _ _).trans ?_
    obtain ⟨hfree,hfreeB⟩ := ha₀.transport t x v
    rw [abs_mul, abs_of_nonneg hfree]
    have hl := attenuation_lipschitz_on t k hf.1 hg.1 (fun s _ => hf.nonneg s)
      (fun s _ => hg.nonneg s) (hf.bound_on t) (hg.bound_on t) (fun s _ => hgap s)
      hD (u := 0) le_rfl le_rfl x v ht.2
    have h := mul_le_mul hl hfreeB hfree
      ((abs_nonneg _).trans hl)
    refine (add_le_add h (hf.integratedGain_diff_global hg hD hgap x v ht.2)).trans ?_
    unfold mapFactor
    exact le_of_eq (by ring)
  · rw [ite_eq_right ht, ite_eq_right ht, sub_zero, abs_zero]
    have h := SmallData.lineConstant_pos k
    unfold mapFactor
    exact mul_nonneg (by positivity) hw

/-- The contraction estimate for the actual map in (2.4). -/
theorem positiveMap_contract (ha₀ : AdmissibleDatum k d a) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (f g : Gas) (hf : GasBall k (2 * d) f) (hg : GasBall k (2 * d) g)
    (D : ℝ) (hD : 0 ≤ D) (hgap : GasGap k D f g) :
    GasGap k (D / 2) (positiveMap k a f) (positiveMap k a g) := by
  intro t x v
  have hnum : mapFactor k d ≤ 1 / 2 :=
    (SmallData.iteration_bounds hd hs).2.2.1.trans (by norm_num)
  refine (positiveMap_gap ha₀ hd f g hf hg D hD hgap t x v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (envelope_pos k t x v).le
  exact (mul_le_mul_of_nonneg_right hnum hD).trans_eq (by ring)

/-- Every Picard iterate belongs to the same Borel ball. -/
theorem positiveMap_picard_ball (ha₀ : AdmissibleDatum k d a) (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) : GasBall k (2 * d) (picard (positiveMap k a) n) := by
  induction n with
  | zero =>
    exact ⟨measurable_const, fun t x v =>
      ⟨le_rfl, mul_nonneg (by positivity) (envelope_pos k t x v).le⟩⟩
  | succ n ih => exact positiveMap_ball ha₀ hd hs _ ih

/-- The common numerical threshold makes (2.4) preserve the ball of radius 2d. -/
theorem mildMap_ball (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (f : Gas) (hf : GasBall k (2 * d) f) : GasBall k (2 * d) (mildMap k d f) :=
  positiveMap_ball (admissible_datum k hd) hd hs f hf

/-- The contraction estimate for the actual map in (2.4). -/
theorem mildMap_contract (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (f g : Gas) (hf : GasBall k (2 * d) f) (hg : GasBall k (2 * d) g)
    (D : ℝ) (hD : 0 ≤ D) (hgap : GasGap k D f g) :
    GasGap k (D / 2) (mildMap k d f) (mildMap k d g) :=
  positiveMap_contract (admissible_datum k hd) hd hs f g hf hg D hD hgap

/-- Every Picard iterate belongs to the same Borel ball. -/
theorem mildMap_picard_ball (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k)
    (n : ℕ) : GasBall k (2 * d) (picard (mildMap k d) n) :=
  positiveMap_picard_ball (admissible_datum k hd) hd hs n

/-- Construction of the nonlinear fixed point with pointwise convergence on every line. -/
theorem exists_mildFixedPoint (k : Kernel) {d : ℝ} (hd : 0 < d) (hs : d ≤ SmallData.threshold k) :
    ∃ f, IsMildFixedPoint k d f ∧ ∀ t x v,
      Tendsto (fun n => picard (mildMap k d) n t x v) atTop (𝓝 (f t x v)) := by
  obtain ⟨f,hb,he,hp,-⟩ := weighted_iteration k (by positivity : 0 ≤ 2 * d)
    (mildMap k d) (mildMap_ball k hd hs) (mildMap_contract k hd hs)
  exact ⟨f,⟨hb,he⟩,hp⟩

/-- Evaluation of (2.4) at all nonnegative times for the chosen representative. -/
theorem IsMildFixedPoint.eq_global (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) :
    f t x v = attenuation k f 0 t x v * free k d t x v + integratedGain k f t x v := by
  calc
    f t x v = mildMap k d f t x v := by rw [hf.2]
    _ = _ := ite_eq_left ⟨ht, hT⟩

/-- Evaluation of (2.4) on the time slab for the chosen representative. -/
theorem IsMildFixedPoint.eq (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    f t x v = attenuation k f 0 t x v * free k d t x v + integratedGain k f t x v :=
  hf.eq_global ht.1 x v ((inTime_two k).mono ht.2)

/-- The two nonlinear barriers (2.5) hold pointwise through the focusing time. -/
theorem IsMildFixedPoint.bounds_global (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) :
    Real.exp (-(SmallData.lineConstant k * (2 * d))) * free k d t x v ≤ f t x v ∧
      f t x v ≤ 2 * d * envelope k t x v := by
  refine ⟨?_,hf.1.le t x v⟩
  have hd : 0 ≤ d := by linarith only [hf.1.radius_nonneg]
  have hp : 0 ≤ free k d t x v :=
    mul_nonneg (mul_nonneg hd (profile_pos k v).le) (Real.exp_pos _).le
  conv_rhs => rw [hf.eq_global ht x v hT]
  exact (mul_le_mul_of_nonneg_right
    (attenuation_lower_on t k hf.1.1 (hf.1.bound_on t) hf.1.radius_nonneg le_rfl le_rfl x v hT) hp).trans
      (le_add_of_nonneg_right (hf.1.integratedGain_nonneg t x v))

/-- The two nonlinear barriers (2.5) hold pointwise through the focusing time. -/
theorem IsMildFixedPoint.bounds (hf : IsMildFixedPoint k d f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) :
    Real.exp (-(SmallData.lineConstant k * (2 * d))) * free k d t x v ≤ f t x v ∧
      f t x v ≤ 2 * d * envelope k t x v :=
  hf.bounds_global ht.1 x v ((inTime_two k).mono ht.2)

/-- The constructed density is strictly positive, including on the extension. -/
theorem IsMildFixedPoint.pos_global (hf : IsMildFixedPoint k d f) (hd : 0 < d) {t : ℝ}
    (ht : 0 ≤ t) (x v : Vel) (hT : inTime k t) : 0 < f t x v :=
  (mul_pos (Real.exp_pos _) (show 0 < free k d t x v from datum_pos hd k _ _)).trans_le
    (hf.bounds_global ht x v hT).1

/-- The constructed density is strictly positive, including on the extension. -/
theorem IsMildFixedPoint.pos (hf : IsMildFixedPoint k d f) (hd : 0 < d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 2) (x v : Vel) : 0 < f t x v :=
  hf.pos_global hd ht.1 x v ((inTime_two k).mono ht.2)

end BoltzmannSoft.Plane
