module

public import Landau.Galerkin.Convergence
public import Landau.Galerkin.RhsBound

/-!
# Convergence of time derivatives in the Fourier scheme

For the linear equation in §3.1, the discrepancy between the projected
and exact time derivatives is the sum of the projection residual and
the second-order operator applied to the solution error. The estimate
therefore holds in every spatial order and uniformly on the entire
closed time slab.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Landau.Galerkin

variable {a b : ℝ} {K : Set Phase} {V : Fin 3 → ℝ → Phase → Phase}
  {F u : ℝ → Phase → ℝ} {c : Cube} {U : ℕ → ℝ → Phase → ℝ}

namespace Slab

variable (H : Slab a b K V F) (hK : K ⊆ interior c.region)
  (hU : ∀ n, GalerkinSolution (c.fourier n) a b V F (U n))
  (hu : Linear.SpatiallySmooth a b u) (hu0 : u a = 0)
  (he : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (rhs V F u t x) (Icc a b) t)
  (hs : ∀ t ∈ Icc a b, tsupport (u t) ⊆ K)

include H hK hU hu hu0 he hs

/-- Quantitative control of the squared spatial energy of the error
in the time derivatives, including the specified endpoint derivatives. -/
theorem derivative_rate (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ t ∈ Icc a b,
      energySq c.region m ((c.fourier N).apply (rhs V F (U N) t) - rhs V F u t)
        ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨A,hA,ha⟩ := H.op_bound c.compact m
  obtain ⟨B,hB,hb⟩ := H.convergence_rate hK hU hu hu0 he hs (m + 2)
  obtain ⟨D,hD,hd⟩ := H.remainder_bound hK m
  refine ⟨2 * (D + A * B), by positivity, ?_⟩
  intro N hN t ht
  have hR := (H.remainder_smooth c.compact (c.fourier N) (hU N).regular).smooth t ht
  have hw := (hU N).regular.smooth t ht
  have hv := hu.smooth t ht
  have hL := (H.op_smooth ((hU N).regular.sub hu)).smooth t ht
  have heq : (c.fourier N).apply (rhs V F (U N) t) - rhs V F u t =
      remainder (c.fourier N) V F (U N) t + op (fun l => V l t) (U N t - u t) := by
    funext x
    simp only [rhs, remainder, Pi.sub_apply, Pi.add_apply, op_sub _ hw hv]
    ring
  have hL' := (ha t ht _ (hw.sub hv)).trans
    (mul_le_mul_of_nonneg_left (hb N hN t ht) hA)
  rw [heq]
  refine (energySq_add_le m c.compact hR hL).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (hd N hN (hU N) t ht) hL')
    (by norm_num : 0 ≤ (2:ℝ))).trans_eq (by ring)

/-- Uniform convergence in the spatial energy of the first time
derivative, for every order and the full sequence of cutoffs. -/
theorem derivative_convergence (m : ℕ) :
    TendstoUniformlyOn (fun n t => energySq c.region m
      ((c.fourier n).apply (rhs V F (U n) t) - rhs V F u t)) (fun _ => 0) atTop (Icc a b) := by
  obtain ⟨C,_,h⟩ := H.derivative_rate hK hU hu hu0 he hs m
  have hn : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [eventually_gt_atTop 0, (hn.const_div_atTop C).eventually (gt_mem_nhds hδ)]
    with n hn hn'
  intro t ht
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (energySq_nonneg _ _ _)]
  exact (h n hn t ht).trans_lt hn'

end Slab
end Landau.Galerkin
