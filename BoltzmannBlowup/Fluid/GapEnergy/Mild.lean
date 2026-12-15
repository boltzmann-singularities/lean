module

public import BoltzmannBlowup.Fluid.GapEnergy.Material

/-!
# Identification with the H² Cauchy theory

The characteristic solution of `sec:regular` is the unique mild trajectory
in H²_x(L²_v) with its initial class. This identifies the differential
estimate for smooth solutions with the same Hilbert space as in the local
existence and continuation theorem `H2.local_existence`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy BoltzmannBlowup.Fluid.Regular

variable {ε S : ℝ} {g g' : Gas} {u : ℝ → H2.X}

/-- The actual collision source in the scaling of `H2.equation`. -/
def collisionSource (ε : ℝ) (g : Gas) : Series := fun t =>
  (2 / ε^2) • linear (jet [] g t) + ε⁻¹ • collision (jet [] g t) (jet [] g t)

private theorem source_strip (hg : Fluctuation ε S g) :
    Strip S (collisionSource ε g) := by
  obtain ⟨_,hf⟩ := hg.controlled
  have h := hf.strip (by decide : ([] : List (Fin 3)).length ≤ 6)
  exact (((maxwell_step S 0).src.collide h).scale (2 / ε^2)).add
    ((h.collide h).scale ε⁻¹)

private theorem source_evolves (hg : Fluctuation ε S g) :
    Evolves ε S (jet [] g) (collisionSource ε g) := by
  intro t ht z
  refine (hg.flow t ht z.1 z.2).congr_deriv ?_
  rw [add_comm,follow,collisionSource,div_eq_mul_inv,inv_pow]
  rfl

/-- Any continuous H² realization of the smooth fluctuation solves the
Hilbert-space integral equation on every closed subinterval. -/
theorem mild_of_trajectory (hg : Fluctuation ε S g) (hu : ContinuousOn u (Icc 0 S))
    (hr : ∀ t ∈ Icc 0 S, H2.Represents (jet [] g t) (u t).val) :
    H2.equation.Mild ε u (Icc 0 S) := by
  let D := H2.equation
  let v := fun t => D.shift (t/ε) (D.source ε (u t))
  have hv : ContinuousOn v (Icc 0 S) := D.free_source_continuous ε hu
  have hq := source_strip hg
  have hb (t) (ht : t ∈ Icc 0 S) :
      value (v t) =ᵐ[phaseVolume] follow ε (collisionSource ε g) t :=
    (H2.X.shift_rep (H2.source_rep (hr t ht) ε) (t/ε)).base_eq
  have hm (t) (ht : t ∈ Icc 0 S) :
      value (D.material ε u t) =ᵐ[phaseVolume] follow ε (jet [] g) t :=
    (H2.X.shift_rep (hr t ht) (t/ε)).base_eq
  refine mild_of_primitive hu fun t ht => integral_eq (hq.following ε) hv hb ht ?_
  rw [map_sub]
  refine (Lp.coeFn_sub _ _).trans (((hm t ht).sub (hm 0 ⟨le_rfl,ht.1.trans ht.2⟩)).trans ?_)
  refine ae_of_all _ fun z => ?_
  rw [Pi.sub_apply,(source_evolves hg).primitive hq t ht,add_sub_cancel_left]

/-- Existence of a mild trajectory in the Hilbert space, representing
the smooth gas on every time slice and with the exact H² norm. -/
theorem mild (hg : Fluctuation ε S g) :
    ∃ u : ℝ → H2.X, H2.equation.Mild ε u (Icc 0 S) ∧
      ∀ t ∈ Icc 0 S, H2.Represents (jet [] g t) (u t).val ∧ ‖u t‖ = E g t := by
  obtain ⟨u,hu,hr⟩ := trajectory hg
  refine ⟨u,mild_of_trajectory hg hu hr,fun t ht => ⟨hr t ht,?_⟩⟩
  obtain ⟨_,hb⟩ := hg.controlled
  obtain ⟨x,_,hx,_,hn,_⟩ := hilbert_norms hb ht
  have he : u t = x := Subtype.ext ((hr t ht).unique hx EventuallyEq.rfl)
  rwa [he]

/-- Uniqueness of regular fluctuations is pointwise. Indeed the H² graphs
are unique and each phase representative is continuous. -/
theorem unique (hg : Fluctuation ε S g) (hg' : Fluctuation ε S g') (hi : g 0 = g' 0) :
    EqOn g g' (Icc 0 S) := by
  obtain ⟨u,hu,hr⟩ := mild hg
  obtain ⟨u',hu',hr'⟩ := mild hg'
  intro t ht
  have h₀ : 0 ∈ Icc 0 S := ⟨le_rfl,ht.1.trans ht.2⟩
  have hbase : u 0 = u' 0 := by
    refine Subtype.ext ((hr 0 h₀).1.unique (hr' 0 h₀).1 (EventuallyEq.of_eq ?_))
    funext z
    simp only [jet,hi]
  have h : u t = u' t := H2.uniqueness hu hu' hbase ht
  have he : jet [] g t =ᵐ[phaseVolume] jet [] g' t := by
    have hrep := (hr t ht).1.base_eq
    rw [h] at hrep
    exact hrep.symm.trans (hr' t ht).1.base_eq
  have hpt : jet [] g t = jet [] g' t :=
    Measure.eq_of_ae_eq he (hg.smooth t ht).continuous (hg'.smooth t ht).continuous
  exact funext fun x => funext fun v => congrFun hpt (x,v)

end BoltzmannBlowup.Fluid.GapEnergy
