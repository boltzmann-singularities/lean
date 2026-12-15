module

public import BoltzmannBlowup.Fluid.Spectral.Basic
public import BoltzmannBlowup.Fluid.LerayEntropy.Weak

/-!
# Weak convergence of velocity tensor products

For the compactness argument of Remark 4 after `sec:conclude`,
pair a tensor square against an arbitrary square-integrable kernel.
Integrating in one variable gives strong convergence by dominated
convergence. The remaining pairing then uses only weak convergence.
The main declaration is `tensor_converges`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.Spectral

open Energy (SquareBound)
open LerayEntropy (Weak)

variable {k : Vel × Vel → ℝ} {F : ℕ → Vel → ℝ} {f : Vel → ℝ}

/-- Pair the second kernel variable against a velocity function. -/
private def partialPair (k : Vel × Vel → ℝ) (f : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ w, f w * k (v,w)

private theorem tensor_eq (hk : MemLp k 2 (volume.prod volume)) (hf : MemLp f 2 volume) :
    (∫ q, k q * (f q.1 * f q.2) ∂volume.prod volume) = ∫ v, f v * partialPair k f v := by
  have hi : Integrable (fun q => k q * (f q.1 * f q.2)) (volume.prod volume) :=
    hk.integrable_mul (tensor_memLp hf hf)
  rw [integral_prod _ hi]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [partialPair,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

private theorem partial_strong (mk : Measurable k) (hk : MemLp k 2 (volume.prod volume))
    (hF : ∀ n, SquareBound volume (F n) 1) (hf : SquareBound volume f 1)
    (hw : Weak volume F f) :
    Tendsto (fun n => ∫ v, (partialPair k (F n) v - partialPair k f v) ^ 2) atTop (𝓝 0) := by
  have hK := SquareBound.of_int mk hk.integrable_sq
  let m (v : Vel) := ∫ w, k (v,w) ^ 2
  have hi : Integrable m := hk.integrable_sq.integral_prod_left
  have hm (n : ℕ) : Measurable (fun v => partialPair k (F n) v - partialPair k f v) :=
    ((hF n).project hK).meas.sub (hf.project hK).meas
  have hs : ∀ᵐ v : Vel, SquareBound volume (fun w => k (v,w)) (m v) := by
    filter_upwards [hk.integrable_sq.prod_right_ae] with v hv
    exact SquareBound.of_int (mk.comp (show Measurable (fun w => (v,w)) by fun_prop)) hv
  rw [← integral_zero Vel ℝ]
  refine tendsto_integral_of_dominated_convergence (fun v => 4 * m v)
    (fun n => ((hm n).pow_const 2).aestronglyMeasurable) (hi.const_mul _) ?_ ?_
  · intro n
    filter_upwards [hs] with v hv
    have h₁ : partialPair k (F n) v ^ 2 ≤ m v := (hF n).unit_pair hv
    have h₂ : partialPair k f v ^ 2 ≤ m v := hf.unit_pair hv
    rw [Real.norm_eq_abs,abs_sq]
    nlinarith only [h₁,h₂,sq_nonneg (partialPair k (F n) v + partialPair k f v)]
  · filter_upwards [hs] with v hv
    simpa only [partialPair, sub_self, zero_pow (by decide : 2 ≠ 0)] using
      ((hw.test _ hv.memLp).sub_const (partialPair k f v)).pow 2

/-- Weak convergence on the velocity L² unit ball implies weak
convergence of the tensor squares in two velocities. -/
theorem tensor_converges (hn : ∀ n, Measurable (F n)) (hm : Measurable f)
    (hw : Weak volume F f) (hb : ∀ n, (∫ v, F n v ^ 2) ≤ 1) (hf : (∫ v, f v ^ 2) ≤ 1)
    (mk : Measurable k) (hk : MemLp k 2 (volume.prod volume)) :
    Tendsto (fun n => ∫ q, k q * (F n q.1 * F n q.2) ∂volume.prod volume) atTop
      (𝓝 (∫ q, k q * (f q.1 * f q.2) ∂volume.prod volume)) := by
  have hF (n : ℕ) : SquareBound volume (F n) 1 := ⟨hn n,(hw.seq n).integrable_sq,hb n⟩
  have h : SquareBound volume f 1 := ⟨hm,hw.limit.integrable_sq,hf⟩
  have hK := SquareBound.of_int mk hk.integrable_sq
  let A := partialPair k
  have hl : Tendsto (fun n => ∫ v, F n v * (A (F n) v - A f v)) atTop (𝓝 0) := by
    have ht := (partial_strong mk hk hF h hw).sqrt
    rw [Real.sqrt_zero] at ht
    refine squeeze_zero_norm (fun n => Real.le_sqrt_of_sq_le ?_) ht
    rw [Real.norm_eq_abs, sq_abs]
    exact (hF n).unit_pair (SquareBound.of_int
      (((hF n).project hK).sub (h.project hK)).meas
      (((hF n).project hK).sub (h.project hK)).int)
  have ht := hl.add (hw.test (A f) (h.project hK).memLp)
  rw [zero_add,← tensor_eq hk hw.limit] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [tensor_eq hk (hw.seq n)]
  simp only [mul_sub,A,partialPair]
  rw [integral_sub ((hF n).mul ((hF n).project hK)) ((hF n).mul (h.project hK)),
    sub_add_cancel]

end BoltzmannBlowup.Fluid.Spectral
