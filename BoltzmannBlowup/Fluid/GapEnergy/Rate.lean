module

public import BoltzmannBlowup.Fluid.Energy.Balance
public import BoltzmannBlowup.Fluid.GapEnergy.Collision

/-!
# Pointwise time differentiation of the spatial energy

For `sec:regular` §2.2, transport gives an integrated identity for the
energy of each derivative. It gives continuity of the energy immediately.
Lower semicontinuity of the squares of `f ± a q` for small `a` then gives
continuity of the scalar product with the source `q`. This yields classical
derivatives at every interior time and one-sided derivatives at both ends.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- Lower semicontinuity of squared integrals for pointwise continuous
families, with only the integrability of each slice required. -/
theorem lower_square {X α : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [MeasurableSpace α] {μ : Measure α} {D : Set X} {t : X} {f : X → α → ℝ}
    (hc : ∀ z, ContinuousOn (fun s => f s z) D)
    (hi : ∀ s ∈ D, Integrable (fun z => f s z ^ 2) μ) (ht : t ∈ D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ s in 𝓝[D] t, (∫ z, f t z ^ 2 ∂μ) - δ < ∫ z, f s z ^ 2 ∂μ := by
  let W := fun s z => min (f s z ^ 2) (f t z ^ 2)
  have hm (s) (hs : s ∈ D) : Integrable (W s) μ := (hi s hs).inf (hi t ht)
  have h : Tendsto (fun s => ∫ z, W s z ∂μ) (𝓝[D] t) (𝓝 (∫ z, f t z ^ 2 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => f t z ^ 2)
      (Eventually.mono (eventually_mem_set.mpr self_mem_nhdsWithin) fun s hs => (hm s hs).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun z => ?_) (hi t ht)
      (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ W s z from
        le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _
    · have h' : ContinuousWithinAt (fun s => W s z) D t :=
        ((hc z t ht).pow 2).min continuousWithinAt_const
      simpa only [ContinuousWithinAt,W,min_self] using h'
  filter_upwards [self_mem_nhdsWithin,h.eventually (lt_mem_nhds
    (sub_lt_self _ hδ))] with s hs hh
  exact hh.trans_le (integral_mono (hm s hs) (hi s hs) fun _ => min_le_left _ _)

variable {ε A B S t : ℝ} {f q : Series}

private theorem sum_sq (hf : SquareBound phaseVolume (f t) A)
    (hq : SquareBound phaseVolume (q t) B) (a : ℝ) :
    (∫ z, (f t z + a * q t z) ^ 2 ∂phaseVolume) =
      (∫ z, f t z ^ 2 ∂phaseVolume) +
        (2 * a) * (∫ z, f t z * q t z ∂phaseVolume) +
        a ^ 2 * (∫ z, q t z ^ 2 ∂phaseVolume) := by
  have hid (z : Phase) : (f t z + a * q t z) ^ 2 =
      f t z ^ 2 + 2 * a * (f t z * q t z) + a ^ 2 * q t z ^ 2 := by ring
  simp_rw [hid]
  have hi : Integrable (fun z => f t z ^ 2 + 2 * a * (f t z * q t z)) phaseVolume :=
    hf.int.add ((hf.mul hq).const_mul (2 * a))
  rw [integral_add hi (hq.int.const_mul _),
    integral_add hf.int ((hf.mul hq).const_mul _), integral_const_mul, integral_const_mul]

/-- Continuity of the scalar product with the source follows from
continuity of the energy and the uniform source bound. -/
theorem continuous_pair (hf : Strip S f) (hq : Strip S q)
    (hA : ∀ t ∈ Icc 0 S, SquareBound phaseVolume (f t) A)
    (hB : ∀ t ∈ Icc 0 S, SquareBound phaseVolume (q t) B)
    (hc : ContinuousOn (fun s => ∫ z, f s z ^ 2 ∂phaseVolume) (Icc 0 S)) :
    ContinuousOn (fun s => ∫ z, f s z * q s z ∂phaseVolume) (Icc 0 S) := by
  intro t ht
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have h₀ := (hB t ht).nonneg
  let a := δ / (B+1)
  have ha : 0 < a := by unfold a; positivity
  have hal : a ^ 2 * B < a * δ := by
    rw [sq, mul_assoc]
    apply mul_lt_mul_of_pos_left _ ha
    have h : a * (B + 1) = δ := div_mul_cancel₀ δ (by positivity)
    linarith
  have hsmall : 0 < a * δ / 2 := by positivity
  have hl (b : ℝ) := lower_square (f := fun s z => f s z + b * q s z)
    (fun z => (hf.time z).add ((hq.time z).const_mul b))
    (fun s hs => ((hA s hs).add ((hB s hs).scale b)).int) ht hsmall
  filter_upwards [self_mem_nhdsWithin,hl a,hl (-a),
    (hc t ht).eventually (gt_mem_nhds (lt_add_of_pos_right _ hsmall))]
    with s hs hp hm he
  rw [sum_sq (hA t ht) (hB t ht) a,sum_sq (hA s hs) (hB s hs) a] at hp
  rw [sum_sq (hA t ht) (hB t ht) (-a),sum_sq (hA s hs) (hB s hs) (-a)] at hm
  have hs' := (mul_le_mul_of_nonneg_left (hB s hs).le (sq_nonneg a)).trans_lt hal
  have ht' := mul_nonneg (sq_nonneg a) (show 0 ≤ ∫ z, q t z ^ 2 ∂phaseVolume from
    integral_nonneg fun _ => sq_nonneg _)
  rw [Real.dist_eq,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hp,he,hs',ht']
  · apply lt_of_mul_lt_mul_left _ ha.le
    linarith only [hm,he,hs',ht']

/-- The differential free-transport energy identity, including endpoints. -/
theorem derivative_square (h : Evolves ε S f q) (hf : Strip S f) (hq : Strip S q)
    (hA : ∀ t ∈ Icc 0 S, SquareBound phaseVolume (f t) A)
    (hB : ∀ t ∈ Icc 0 S, SquareBound phaseVolume (q t) B) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => ∫ z, f s z ^ 2 ∂phaseVolume)
      (2 * ∫ z, f t z * q t z ∂phaseVolume) (Icc 0 S) t := by
  have hbal (s) (hs : s ∈ Icc 0 S) : (∫ z, f s z ^ 2 ∂phaseVolume) =
      (∫ z, f 0 z ^ 2 ∂phaseVolume) + ∫ u in Icc 0 s, rate 0 f q u := by
    simpa using h.balance le_rfl hf hq hA hB hs
  have hrep (s) (hs : s ∈ Icc 0 S) : rate 0 f q s =
      2 * ∫ z, f s z * q s z ∂phaseVolume := by
    simpa using rate_eq 0 (hA s hs) (hB s hs)
  have hi := rate_integrableOn le_rfl hf hq hA hB
  have hc : ContinuousOn (fun s => ∫ z, f s z ^ 2 ∂phaseVolume) (Icc 0 S) :=
    ((intervalIntegral.continuousOn_primitive_Icc hi).const_add _).congr hbal
  have hr : ContinuousOn (rate 0 f q) (Icc 0 S) :=
    ((continuous_pair hf hq hA hB hc).const_mul 2).congr hrep
  rw [← hrep t ht]
  exact ((Regular.derivWithin_timeIntegral hr ht).const_add _).congr hbal (hbal t ht)

/-- Sum the differentiated balances of all words of length at most two. -/
theorem derivative_E {e : Gas} {r : H2.Index → Series}
    (he : Controlled S e A) (h : Evolves ε S (jet [] e) q)
    (hd : ∀ i, Chain S i.val q (r i))
    (hr : ∀ i, ∀ t ∈ Icc 0 S, SquareBound phaseVolume (r i t) B) (ht : t ∈ Icc 0 S) :
    HasDerivWithinAt (fun s => E e s ^ 2)
      (2 * pair (derivatives e t) (snapshot r t)) (Icc 0 S) t := by
  have hl (i : H2.Index) : i.val.length ≤ 6 :=
    (mem_words.mp i.property).trans (by decide : 2 ≤ 6)
  unfold E pair
  simp_rw [length_sq,sqNorm,Finset.mul_sum]
  exact HasDerivWithinAt.fun_sum fun i _ =>
    derivative_square (h.jet he (hl i) (hd i)) (he.strip (hl i)) (hd i).tgt
      (fun _ hs => he.square (hl i) hs) (hr i) ht

end BoltzmannBlowup.Fluid.GapEnergy
