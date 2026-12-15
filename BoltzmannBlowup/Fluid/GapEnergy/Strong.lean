module

public import BoltzmannBlowup.Fluid.GapEnergy.Balance
public import BoltzmannBlowup.Fluid.GapEnergy.Hilbert

/-!
# Strong Hilbert formulation of the energy inequality

The squared norm of the error is continuous by the balance in
`sec:regular`. Pointwise continuity and the auxiliary uniform L² bounds
give weak continuity against each fixed time slice, so the error path
is strongly continuous in X. Its differential inequality now has the
literal Hilbert norms and the orthogonal projection.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

variable {ε S B t c C : ℝ} {e : Gas} {u : ℝ → H2.X}

private theorem fixed_pair (he : Controlled S e B) (ht : t ∈ Icc 0 S) :
    ContinuousOn (fun s => pair (derivatives e t) (derivatives e s)) (Icc 0 S) := by
  refine continuousOn_finsetSum _ fun i _ => ?_
  have hl := (mem_words.mp i.property).trans (by decide : 2 ≤ 6)
  have hf := he.strip hl
  have h : Strip S (fun _ => jet i.val e t) := by
    obtain ⟨K,hK,hb⟩ := hf.bound
    exact ⟨((hf.slice ht).comp continuous_snd).continuousOn,K,hK,fun _ _ => hb t ht⟩
  exact continuous_pair h hf (fun _ _ => he.square hl ht)
    (fun _ hs => he.square hl hs) continuousOn_const

/-- The given representative has a strongly continuous H² graph whenever
its total spatial energy is continuous. -/
theorem strong_graph (he : Controlled S e B)
    (hc : ContinuousOn (fun s => E e s ^ 2) (Icc 0 S)) :
    ∃ v : ℝ → H2.X, ContinuousOn v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, H2.Represents (jet [] e t) (v t).val := by
  have h (s) (hs : s ∈ Icc 0 S) : ∃ x : H2.X, x.val = (derivatives_valid he hs).graph :=
    ⟨⟨_,(derivatives_represents he hs).mem⟩,rfl⟩
  choose! v hv using h
  have hn (s) (hs : s ∈ Icc 0 S) : ‖v s‖ = E e s := by
    change ‖(v s).val‖ = _
    rw [hv s hs,(derivatives_valid he hs).graph_norm]
    rfl
  refine ⟨v,?_,fun s hs => ?_⟩
  · intro t ht
    have hp (s) (hs : s ∈ Icc 0 S) :
        ⟪v t,v s⟫ = pair (derivatives e t) (derivatives e s) := by
      change ⟪(v t).val,(v s).val⟫ = _
      rw [hv t ht,hv s hs]
      exact (derivatives_valid he ht).pairing (derivatives_valid he hs)
    have hd : ContinuousOn (fun s => dist (v s) (v t) ^ 2) (Icc 0 S) := by
      refine ((hc.const_add (E e t ^ 2)).sub ((fixed_pair he ht).const_mul 2)).congr ?_
      intro s hs
      simp only [Pi.sub_apply]
      rw [dist_comm,dist_eq_norm,norm_sub_sq_real,hn s hs,hn t ht,hp s hs]
      ring
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hs := (hd t ht).sqrt
    simpa only [ContinuousWithinAt,Real.sqrt_sq dist_nonneg,dist_self,zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_zero] using hs
  · rw [hv s hs]
    exact derivatives_represents he hs

/-- The orthogonal complement in the actual Hilbert space X. -/
def perpendicular (x : H2.X) : H2.X := x - macroSpace.starProjection x

/-- The second-order inequality expressed using only Hilbert-space norms. -/
def HilbertDifferential (ε S c C : ℝ) (v : ℝ → H2.X) : Prop :=
  ∀ t ∈ Icc 0 S, ∃ d : ℝ,
    HasDerivWithinAt (fun s => ‖v s‖ ^ 2) d (Icc 0 S) t ∧
      d / 2 + c * ε⁻¹ ^ 2 * ‖perpendicular (v t)‖ ^ 2 ≤
        C * (ε⁻¹ * (‖v t‖ + ‖v t‖ ^ 2) * ‖perpendicular (v t)‖ +
          ‖perpendicular (v t)‖ + ε * ‖v t‖)

/-- The pointwise energy balance gives a continuous trajectory in X. -/
theorem Differential.trajectory (h : Differential ε S c C e) (he : Controlled S e B) :
    ∃ v : ℝ → H2.X, ContinuousOn v (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, H2.Represents (jet [] e t) (v t).val := by
  refine strong_graph he fun s hs => ?_
  obtain ⟨_,hd,_⟩ := h s hs
  exact hd.continuousWithinAt

/-- All realizations of the error in X obey the same second-order gap estimate. -/
theorem Differential.hilbert (h : Differential ε S c C e) (he : Controlled S e B)
    (hu : ∀ t ∈ Icc 0 S, H2.Represents (jet [] e t) (u t).val) :
    HilbertDifferential ε S c C u := by
  intro t ht
  obtain ⟨d,hd,hb⟩ := h t ht
  obtain ⟨h₁,h₂⟩ := error_norms he ht (hu t ht)
  refine ⟨d,hd.congr_of_mem (fun s hs => congrArg (· ^ 2) (error_norms he hs (hu s hs)).1)
    ht,?_⟩
  rwa [perpendicular,h₁,h₂]

/-- The interior differential inequality in the usual derivative notation. -/
theorem HilbertDifferential.interior (h : HilbertDifferential ε S c C u)
    (ht : t ∈ Ioo 0 S) :
    deriv (fun s => ‖u s‖ ^ 2) t / 2 + c * ε⁻¹ ^ 2 * ‖perpendicular (u t)‖ ^ 2 ≤
      C * (ε⁻¹ * (‖u t‖ + ‖u t‖ ^ 2) * ‖perpendicular (u t)‖ +
        ‖perpendicular (u t)‖ + ε * ‖u t‖) := by
  obtain ⟨_,hd,hb⟩ := h t (Ioo_subset_Icc_self ht)
  rwa [(hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]

end BoltzmannBlowup.Fluid.GapEnergy
