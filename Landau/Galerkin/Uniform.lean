module

public import Landau.Galerkin.Energy
public import Landau.Galerkin.Completeness
public import Landau.Galerkin.Fourier

/-!
# Uniform Fourier convergence of the Galerkin data

The linear equation of §3.1 is solved on a closed time slab. The
orthogonal complement is an L² contraction, so a single estimate at a
fixed time controls the projection error on a time neighbourhood. Joint
continuity of the source derivatives makes those neighbourhoods uniform
in the frequency cutoff. Compactness of the time interval and commutation
of the spatial words then give convergence in every energy norm.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped ContDiff

namespace Landau.Galerkin
open Bernstein (Index mixed_smooth mixed_sub)

variable {Q : Set Phase} {a b : ℝ} {U : ℝ → Phase → ℝ}

/-- Comparing the projection residuals at two inputs costs the squared
L² distance and the squared residual at the chosen reference input. -/
theorem Projector.Spectral.residual_le {P : Projector Q} (hP : P.Spectral)
    (hQ : IsCompact Q) {u v : Phase → ℝ} (hu : Continuous u) (hv : Continuous v) :
    (∫ x in Q, (P.apply u x - u x) ^ 2) ≤
      2 * (∫ x in Q, (u x - v x) ^ 2) + 2 * ∫ x in Q, (P.apply v x - v x) ^ 2 := by
  have hi (w : Phase → ℝ) (hw : Continuous w) :
      IntegrableOn (fun x => (P.apply w x - w x) ^ 2) Q :=
    (((P.smooth_apply _).continuous.sub hw).pow 2).continuousOn.integrableOn_compact hQ
  have h := (hP.contractions hQ (hu.sub hv)).2
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h
    (by norm_num : (0 : ℝ) ≤ 2)) _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((hi (u - v) (hu.sub hv)).const_mul 2) ((hi v hv).const_mul 2)]
  refine integral_mono (hi u hu)
    (((hi (u - v) (hu.sub hv)).const_mul 2).add ((hi v hv).const_mul 2)) ?_
  intro x
  simp only [P.apply_sub hQ hu hv, Pi.sub_apply]
  linarith only [sq_nonneg (P.apply u x - u x - 2 * (P.apply v x - v x))]

/-- Uniform L² convergence for a continuous family on a fixed compact slab.
The argument works for any convergent sequence of orthogonal projectors. -/
theorem residual_uniform (hQ : IsCompact Q) {P : ℕ → Projector Q}
    (hP : ∀ n, (P n).Spectral)
    (hp : ∀ u : Phase → ℝ, Continuous u →
      Tendsto (fun n => ∫ x in Q, ((P n).apply u x - u x) ^ 2) atTop (𝓝 0))
    (hc : ∀ t ∈ Icc a b, Continuous (U t))
    (hU : ContinuousOn (fun z : ℝ × Phase => U z.1 z.2) (Icc a b ×ˢ Q)) :
    TendstoUniformlyOn (fun n t => ∫ x in Q, ((P n).apply (U t) x - U t x) ^ 2)
      (fun _ => 0) atTop (Icc a b) := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
    (Metric.tendstoLocallyUniformlyOn_iff.mpr fun δ hδ t ht => ?_)
  let D := fun r : ℝ => ∫ x in Q, (U r x - U t x) ^ 2
  have hd : ContinuousOn D (Icc a b) :=
    continuousOn_integral (U := fun r x => (U r x - U t x) ^ 2) hQ
      ((hU.sub ((hc t ht).comp continuous_snd).continuousOn).pow 2)
  have hD : D t = 0 := by simp [D]
  have hδ' : 0 < δ / 4 := by positivity
  have hn : ∀ᶠ r in 𝓝[Icc a b] t, D r < δ / 4 :=
    (hd.continuousWithinAt ht).tendsto.eventually (gt_mem_nhds (hD.trans_lt hδ'))
  refine ⟨Icc a b ∩ {r | D r < δ / 4}, inter_mem self_mem_nhdsWithin hn, ?_⟩
  filter_upwards [(hp (U t) (hc t ht)).eventually (gt_mem_nhds hδ')] with n hn'
  intro r hr
  have h := (hP n).residual_le hQ (hc r hr.1) (hc t ht)
  have hr' : D r < δ / 4 := hr.2
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact h.trans_lt (by unfold D at hr'; linarith only [hr', hn'])

private theorem sum_uniform_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ → ℝ)
    (hf : ∀ i, TendstoUniformlyOn (f i) (fun _ => 0) atTop (Icc a b)) :
    TendstoUniformlyOn (fun n t => ∑ i ∈ s, f i n t) (fun _ => 0) atTop (Icc a b) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => .of_forall fun n t ht => ?_
    simpa using hδ
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Pi.add_def, add_zero] using (hf i).add ih

/-- Commuting each word through the spectral projector expresses the
energy of the error as the sum of scalar residuals. -/
theorem Projector.Spectral.energy_error {P : Projector Q} (hP : P.Spectral)
    (hQ : IsCompact Q) (m : ℕ) {u : Phase → ℝ} (hu : ContDiff ℝ ∞ u)
    (hs : tsupport u ⊆ interior Q) :
    energySq Q m (P.apply u - u) = ∑ i : Index m,
      ∫ x in Q, (P.apply (mixed i.2 1 u) x - mixed i.2 1 u x) ^ 2 := by
  have he (i : Index m) (x : Phase) :
      mixed i.2 1 (P.apply u - u) x = P.apply (mixed i.2 1 u) x - mixed i.2 1 u x := by
    change mixed i.2 1 (fun p => P.apply u p - u p) x = _
    rw [mixed_sub i.2 1 (P.smooth_apply u) hu, hP.commute _ _ hu hs]
  simp only [energySq, energy, he]
  refine integral_finsetSum _ (fun i _ => ?_)
  exact (((P.smooth_apply _).continuous.sub (mixed_smooth i.2 1 hu).continuous).pow 2).continuousOn
    |>.integrableOn_compact hQ

/-- From scalar projection convergence to uniform convergence of
all Sobolev energies on a closed time slab. -/
theorem energy_uniform (hQ : IsCompact Q) {P : ℕ → Projector Q}
    (hP : ∀ n, (P n).Spectral)
    (hp : ∀ u : Phase → ℝ, Continuous u →
      Tendsto (fun n => ∫ x in Q, ((P n).apply u x - u x) ^ 2) atTop (𝓝 0))
    (hU : Linear.SpatiallySmooth a b U) (hs : ∀ t ∈ Icc a b, tsupport (U t) ⊆ interior Q)
    (m : ℕ) :
    TendstoUniformlyOn (fun n t => energySq Q m ((P n).apply (U t) - U t))
      (fun _ => 0) atTop (Icc a b) := by
  let f (i : Index m) (n : ℕ) (t : ℝ) :=
    ∫ x in Q, ((P n).apply (mixed i.2 1 (U t)) x - mixed i.2 1 (U t) x) ^ 2
  have hf (i : Index m) : TendstoUniformlyOn (f i) (fun _ => 0) atTop (Icc a b) :=
    residual_uniform (U := fun t => mixed i.2 1 (U t)) hQ hP hp
      (fun t ht => (mixed_smooth i.2 1 (hU.smooth t ht)).continuous) (word_continuousOn i.2 hU)
  refine (sum_uniform_zero Finset.univ f hf).congr (.of_forall fun n t ht => ?_)
  exact ((hP n).energy_error hQ m (hU.smooth t ht) (hs t ht)).symm

/-- Fourier projections of the data in §3.1 converge uniformly in time
in each energy norm, assuming smooth dependence on phase and interior
support at every time. -/
theorem projection_uniform (c : Cube) {a b : ℝ} {U : ℝ → Phase → ℝ}
    (hU : Linear.SpatiallySmooth a b U) (hs : ∀ t ∈ Icc a b, tsupport (U t) ⊆ interior c.region)
    (m : ℕ) :
    TendstoUniformlyOn (fun n t => energySq c.region m ((c.fourier n).apply (U t) - U t))
      (fun _ => 0) atTop (Icc a b) :=
  energy_uniform c.compact c.fourier_spectral (projection_tendsto c) hU hs m

end Landau.Galerkin
