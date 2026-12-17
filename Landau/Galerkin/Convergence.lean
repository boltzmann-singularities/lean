module

public import Landau.Galerkin.Error
public import Landau.Galerkin.Stability
public import Landau.Galerkin.Tails

/-!
# Convergence in every spatial Sobolev norm on a closed slab

In §3.1, compare the Galerkin evolution with the projection of any
smooth solution supported in the interior of the phase box. Stability
controls the difference by the projection error two orders higher.
Uniform convergence of Fourier projections yields convergence of the
full sequence on the closed time interval. One further order gives
a quantitative estimate of the error.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Landau.Galerkin
open Linear (SpatiallySmooth)

variable {a b : ℝ} {Q K : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}
  {F u : ℝ → Phase → ℝ}

/-- Monotonicity of integrated energies in the maximal word length. -/
theorem energySq_le_succ (hQ : IsCompact Q) (m : ℕ) {v : Phase → ℝ}
    (hv : ContDiff ℝ ∞ v) : energySq Q m v ≤ energySq Q (m + 1) v :=
  integral_mono (energy_integrable _ hQ hv) (energy_integrable _ hQ hv) (energy_le_succ m v)

namespace Slab
variable (H : Slab a b K V F)
include H

/-- The Galerkin error at order m is controlled by the uniform
projection error at order m+2. The stability constant is independent
of both the exact solution and the spectral projector. -/
theorem error_bound (hQ : IsCompact Q) (hK : K ⊆ interior Q) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Projector Q} {W u : ℝ → Phase → ℝ} {M : ℝ},
      P.Spectral → GalerkinSolution P a b V F W →
      SpatiallySmooth a b u → u a = 0 →
      (∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (rhs V F u t x) (Icc a b) t) →
      0 ≤ M → (∀ t ∈ Icc a b, energySq Q (m + 2) (P.apply (u t) - u t) ≤ M) →
      ∀ t ∈ Icc a b, energySq Q m (W t - u t) ≤ C * M := by
  obtain ⟨A,hA,ha⟩ := H.op_bound hQ m
  obtain ⟨B,hB,hb⟩ := H.stability hQ hK m
  refine ⟨2 * (B * A + 1), by positivity, ?_⟩
  intro P W u M hP hW hu hu0 he hM hp t ht
  have hs (r : ℝ) (hr : r ∈ Icc a b) : ContDiff ℝ ∞ (P.apply (u r) - u r) :=
    (P.smooth_apply _).sub (hu.smooth r hr)
  have hg (r : ℝ) (hr : r ∈ Icc a b) : energySq Q m (errorForcing P V u r) ≤ A * M :=
    (ha r hr _ (hs r hr)).trans (mul_le_mul_of_nonneg_left (hp r hr) hA)
  have hE := hW.error H hQ hu hu0 he
  have h₁ := hb hP (H.error_forcing hQ P hu) hE (mul_nonneg hA hM) hg t ht
  have h₂ := (energySq_le_succ hQ m (hs t ht)).trans
    ((energySq_le_succ hQ (m + 1) (hs t ht)).trans (hp t ht))
  rw [← sub_add_sub_cancel (W t) (P.apply (u t)) (u t)]
  refine (energySq_add_le m hQ (hE.regular.smooth t ht) (hs t ht)).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : 0 ≤ (2:ℝ))).trans_eq
    (by ring)

variable {c : Cube} {U : ℕ → ℝ → Phase → ℝ}

/-- Full-sequence convergence in C([a,b],H^m) on the phase cube for
every m, written using the sum of squares of coordinate derivatives. -/
theorem convergence (hK : K ⊆ interior c.region)
    (hU : ∀ n, GalerkinSolution (c.fourier n) a b V F (U n))
    (hu : SpatiallySmooth a b u) (hu0 : u a = 0)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (rhs V F u t x) (Icc a b) t)
    (hs : ∀ t ∈ Icc a b, tsupport (u t) ⊆ K) (m : ℕ) :
    TendstoUniformlyOn (fun n t => energySq c.region m (U n t - u t))
      (fun _ => 0) atTop (Icc a b) := by
  obtain ⟨C,hC,h⟩ := H.error_bound c.compact hK m
  have hp := projection_uniform c hu (fun t ht => (hs t ht).trans hK) (m + 2)
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  have hd : 0 < δ / (C + 1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp _ hd] with n hn
  intro t ht
  have hn' (r : ℝ) (hr : r ∈ Icc a b) :
      energySq c.region (m + 2) ((c.fourier n).apply (u r) - u r) ≤ δ / (C + 1) := by
    have hh := hn r hr
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (energySq_nonneg _ _ _)] at hh
    exact hh.le
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (energySq_nonneg _ _ _)]
  refine (h (c.fourier_spectral n) (hU n) hu hu0 he hd.le hn' t ht).trans_lt ?_
  exact (mul_lt_mul_of_pos_right (lt_add_one C) hd).trans_eq
    (mul_div_cancel₀ _ (by positivity))

/-- A quantitative version of the convergence estimate. The extra order
needed for the Fourier tail is available on any compact slab of a
spatially smooth solution. -/
theorem convergence_rate (hK : K ⊆ interior c.region)
    (hU : ∀ n, GalerkinSolution (c.fourier n) a b V F (U n))
    (hu : SpatiallySmooth a b u) (hu0 : u a = 0)
    (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (rhs V F u t x) (Icc a b) t)
    (hs : ∀ t ∈ Icc a b, tsupport (u t) ⊆ K) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ t ∈ Icc a b,
      energySq c.region m (U N t - u t) ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨B,hB,hb⟩ := H.error_bound c.compact hK m
  obtain ⟨A,hA,ha⟩ := projection_tail c (m + 2)
  obtain ⟨M,hM,hm⟩ := bounded_energy c.compact hu (m + 3)
  refine ⟨B * A * M, by positivity, ?_⟩
  intro N hN t ht
  have hp (r : ℝ) (hr : r ∈ Icc a b) :
      energySq c.region (m + 2) ((c.fourier N).apply (u r) - u r) ≤ A / (N : ℝ) ^ 2 * M :=
    (ha N hN _ (hu.smooth r hr) ((hs r hr).trans hK)).trans
      (mul_le_mul_of_nonneg_left (hm r hr) (by positivity))
  refine (hb (c.fourier_spectral N) (hU N) hu hu0 he (by positivity) hp t ht).trans_eq ?_
  ring

end Slab
end Landau.Galerkin
