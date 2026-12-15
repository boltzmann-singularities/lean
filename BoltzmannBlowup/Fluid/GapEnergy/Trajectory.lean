module

public import BoltzmannBlowup.Fluid.GapEnergy.Equation
public import BoltzmannBlowup.Fluid.HeatExpansion.H2Evolution

/-!
# Strong H² continuity of the physical fluctuation

We identify each regular gas in `sec:regular` with its trajectory in
the Hilbert space used in the local Cauchy theory. Rapid phase decay
gives strong continuity of the full weak derivative graph. The E and Z
appearing in the differential inequality are actual norms in that space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

variable {ε S B t : ℝ} {e g : Gas}

/-- The spatial norms in the gap estimate are norms of elements of the
closed weak derivative graph X. -/
theorem hilbert_norms (he : Controlled S e B) (ht : t ∈ Icc 0 S) :
    ∃ u v : H2.X, H2.Represents (jet [] e t) u.val ∧
      H2.Represents (micro (jet [] e t)) v.val ∧ ‖u‖ = E e t ∧ ‖v‖ = Z e t := by
  obtain ⟨U,V,hU,hV,h₁,h₂⟩ := norms he ht
  exact ⟨⟨U,hU.mem⟩,⟨V,hV.mem⟩,hU,hV,h₁,h₂⟩

private theorem envelope (hg : Fluctuation ε S g) (l : List (Fin 3)) :
    ∃ P : Phase → ℝ, Integrable P phaseVolume ∧
      ∀ s ∈ Icc 0 S, ∀ z, jet l g s z ^ 2 ≤ P z := by
  obtain ⟨K,hK,hb⟩ := hg.decay l 4
  refine ⟨fun z => K^2 * (1 + ‖z‖) ^ (-(8:ℝ)),
    (integrable_one_add_norm (E := Phase) (μ := volume.prod volume) (r := 8)
      (by norm_num [Phase,Vel,Module.finrank_prod])).const_mul _,?_⟩
  intro s hs z
  dsimp only
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat,le_mul_inv_iff₀ (by positivity),
    mul_comm,show (8:ℕ) = 4*2 by decide,pow_mul]
  have h := pow_le_pow_left₀ (by positivity) (hb s hs z) 2
  rwa [mul_pow,sq_abs] at h

private theorem slot (hg : Fluctuation ε S g) (l : List (Fin 3))
    {u : ℝ → Lp ℝ 2 phaseVolume} (hu : ∀ s ∈ Icc 0 S, u s =ᵐ[phaseVolume] jet l g s) :
    ContinuousOn u (Icc 0 S) := by
  obtain ⟨P,hP,hb⟩ := envelope hg l
  intro t ht
  let W := fun s z => (jet l g s z - jet l g t z) ^ 2
  have hd (s) (hs : s ∈ Icc 0 S) :
      (u s - u t : Lp ℝ 2 phaseVolume) =ᵐ[phaseVolume] jet l g s - jet l g t :=
    (Lp.coeFn_sub _ _).trans ((hu s hs).sub (hu t ht))
  have hm (s) (hs : s ∈ Icc 0 S) : MemLp (jet l g s - jet l g t) 2 phaseVolume :=
    (Lp.memLp _).ae_eq (hd s hs)
  have h : Tendsto (fun s => ∫ z, W s z ∂phaseVolume) (𝓝[Icc 0 S] t) (𝓝 0) := by
    conv_rhs => rw [← integral_zero Phase ℝ (μ := phaseVolume)]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 4 * P z)
      ?_ ?_ (hP.const_mul 4) (ae_of_all _ fun z => ?_)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hm s hs).integrable_sq.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ W s z from sq_nonneg _)]
      unfold W
      nlinarith only [hb s hs z,hb t ht z,sq_nonneg (jet l g s z + jet l g t z)]
    · have hc : ContinuousOn (fun s => jet l g s z) (Icc 0 S) :=
        (hg.xcont l).comp (f := fun s => (s,z)) (by fun_prop)
          (fun _ hs => ⟨hs,mem_univ _⟩)
      have hn : ContinuousWithinAt (fun s => W s z) (Icc 0 S) t :=
        ((hc t ht).sub continuousWithinAt_const).pow 2
      simpa [ContinuousWithinAt,W] using hn
  have h' : Tendsto (fun s => Real.sqrt (∫ z, W s z ∂phaseVolume))
      (𝓝[Icc 0 S] t) (𝓝 0) := by simpa using h.sqrt
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : (hm s hs).toLp _ = u s - u t :=
    Lp.ext ((hm s hs).coeFn_toLp.trans (hd s hs).symm)
  have hn := LerayEntropy.norm_square (hm s hs)
  rw [he] at hn
  change Real.sqrt (∫ z, ((jet l g s - jet l g t) z)^2 ∂phaseVolume) = dist _ _
  rw [← hn,Real.sqrt_sq (norm_nonneg _),dist_eq_norm]

/-- A smooth gas admits a strongly continuous H² realization of all
spatial derivatives at every time. -/
theorem trajectory (hg : Fluctuation ε S g) :
    ∃ u : ℝ → H2.X, ContinuousOn u (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, H2.Represents (jet [] g t) (u t).val := by
  obtain ⟨B,hb⟩ := hg.controlled
  have h (t) (ht : t ∈ Icc 0 S) : ∃ x : H2.X, x.val = (derivatives_valid hb ht).graph :=
    ⟨⟨_,(derivatives_represents hb ht).mem⟩,rfl⟩
  choose! u hu using h
  refine ⟨u,?_,fun t ht => ?_⟩
  · have hi (i : H2.Index) : ContinuousOn (fun t => (u t).val i) (Icc 0 S) := by
      refine slot hg i.val (fun s hs => ?_)
      rw [hu s hs]
      exact (derivatives_valid hb hs).graph_ae i
    have hc : ContinuousOn (fun t => (u t).val) (Icc 0 S) :=
      (PiLp.continuous_toLp 2 (fun _ : H2.Index => Lp ℝ 2 phaseVolume)).comp_continuousOn
        (continuousOn_pi.mpr hi)
    rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
    exact hc.subtype_mk _
  · rw [hu t ht]
    exact derivatives_represents hb ht

end BoltzmannBlowup.Fluid.GapEnergy
