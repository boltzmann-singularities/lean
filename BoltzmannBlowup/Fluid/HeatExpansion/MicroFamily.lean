module

public import BoltzmannBlowup.Fluid.HeatExpansion.Residual
public import BoltzmannBlowup.Fluid.Expansion.Control

/-!
# Spatially varying microscopic collision modes

The leading error in §2 (`sec:regular`, `eq:approx`) is a finite sum of
collision modes times smooth spatial coefficients. `MicroFamily`
keeps both the uniform phase-space estimate and the vanishing of all
five velocity moments of every spatial derivative.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.Thermal.Profile

open Expansion Energy BoltzmannBlowup.Fluid.Regular

/-- Uniform control in the comparison norm and orthogonality to the five modes
for each spatial derivative, including the undifferentiated family. -/
structure MicroFamily {ι : Type*} (S : ℝ) (F : ι → Gas) : Prop where
  /-- All coefficients admit one common energy bound. -/
  controlled : ∃ B, 0 ≤ B ∧ ∀ a, Controlled S (F a) B
  /-- Every spatial derivative remains microscopic. -/
  null : ∀ a, ∀ t ∈ Icc 0 S, ∀ l : List Idx, ∀ x i,
    Mean volume (Spectral.basis i) (xJet l (F a t) x) 0

namespace MicroFamily

variable {ι : Type*} {S : ℝ} {F G : ι → Gas}

/-- Equal families on the actual time slab have the same bounds and moments. -/
theorem congr (h : MicroFamily S F)
    (he : ∀ a, ∀ t ∈ Icc 0 S, ∀ x v, F a t x v = G a t x v) :
    MicroFamily S G := by
  have eq (a : ι) {t : ℝ} (ht : t ∈ Icc 0 S) : G a t = F a t :=
    (funext fun x => funext fun v => he a t ht x v).symm
  obtain ⟨B,hB,hb⟩ := h.controlled
  refine ⟨⟨B,hB,fun a => ?_⟩,fun a t ht l x i => by rw [eq a ht]; exact h.null a t ht l x i⟩
  constructor
  · intro t ht v
    rw [eq a ht]
    exact (hb a).smooth t ht v
  · intro l hl
    exact ((hb a).xcont l hl).congr fun p hp => by rw [eq a hp.1]
  · intro l hl
    obtain ⟨K,hK,hk⟩ := (hb a).bound l hl
    exact ⟨K,hK,fun t ht => by rw [eq a ht]; exact hk t ht⟩
  · intro l hl t ht
    rw [eq a ht]
    exact (hb a).slice l hl t ht
  · intro l hl t ht
    rw [eq a ht]
    exact (hb a).phase l hl t ht

/-- Scalar multiples of a microscopic family. -/
theorem scale (h : MicroFamily S F) (c : ℝ) :
    MicroFamily S (fun a t x v => c * F a t x v) := by
  obtain ⟨B,hB,hb⟩ := h.controlled
  refine ⟨⟨c^2*B,by positivity,fun a => controlled_scale (hb a) c⟩,?_⟩
  intro a t ht l x i
  exact ((h.null a t ht l x i).scale c).congr
    (fun v => (congrFun (coordinate_scale ((hb a).smooth t ht v) l c) x).symm) (mul_zero _)

/-- Addition preserves both the estimates and the cancellations. -/
theorem add (h : MicroFamily S F) (k : MicroFamily S G) :
    MicroFamily S (fun a t x v => F a t x v + G a t x v) := by
  obtain ⟨A,hA,ha⟩ := h.controlled
  obtain ⟨B,hB,hb⟩ := k.controlled
  refine ⟨⟨2*(A+B),by positivity,fun a => controlled_add (ha a) (hb a)⟩,?_⟩
  intro a t ht l x i
  refine ((h.null a t ht l x i).add (k.null a t ht l x i)).congr (fun v => ?_) (add_zero _)
  exact (congrFun (coordinate_add ((ha a).smooth t ht v) ((hb a).smooth t ht v) l) x).symm

/-- Vanishing of the whole orthogonal projection onto the collision invariants. -/
theorem projection (h : MicroFamily S F) (a : ι) {t : ℝ} (ht : t ∈ Icc 0 S)
    (l : List Idx) (x : Vel) : Spectral.P (xJet l (F a t) x) = 0 := by
  funext v
  simp only [Spectral.P,Pi.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by
    simp_rw [mul_comm (Spectral.basis i _) (xJet _ _ _ _),(h.null a t ht l x i).integral,
      zero_mul]

/-- A tensor product of a smooth spatial family and a microscopic velocity mode.
The velocity mode only needs square integrability, continuity and boundedness. -/
theorem tensor {u : ι → Scalar} {f : Vel → ℝ} {K D : ℝ} (hu : Spatial S u)
    (hc : Continuous f) (hk : ∀ v, |f v| ≤ K) (hf : SquareBound volume f D)
    (hm : ∀ i, Mean volume (Spectral.basis i) f 0) :
    MicroFamily S (fun a t x v => u a t x * f v) := by
  let Q (a : ι) : Gas := fun t x v => u a t x * f v
  have he (a : ι) (l : List Idx) {t : ℝ} (ht : t ∈ Icc 0 S) (x v : Vel) :
      xJet l (Q a t) x v = spatialJet l u a t x * f v := by
    unfold xJet Q spatialJet
    simp_rw [mul_comm _ (f v)]
    exact congrFun (coordinate_scale (hu.smooth a t ht) l _) x
  choose B hB hb using fun l => (hu.bound l).square
  change MicroFamily S Q
  refine ⟨⟨(∑ l ∈ words 6, B l) * D,
    mul_nonneg (Finset.sum_nonneg fun _ _ => hB _) hf.nonneg,fun a => ?_⟩,?_⟩
  · constructor
    · exact fun t ht _ => (hu.smooth a t ht).mul contDiff_const
    · intro l _
      have h₁ := ((hu.bound l).cont a).comp
        (f := fun p : ℝ × Phase => (p.1,p.2.1)) (s := Icc 0 S ×ˢ (univ : Set Phase))
        (by fun_prop) (fun _ hp => ⟨hp.1,trivial⟩)
      have h₂ : Continuous (fun p : ℝ × Phase => f p.2.2) :=
        hc.comp (continuous_snd.comp continuous_snd)
      exact (h₁.mul h₂.continuousOn).congr fun p hp => he a l hp.1 _ _
    · intro l _
      obtain ⟨H,hH,hh⟩ := (hu.bound l).sup
      have hK := (abs_nonneg _).trans (hk 0)
      refine ⟨H*K,by positivity,fun t ht x v => ?_⟩
      rw [he a l ht,abs_mul]
      exact mul_le_mul (hh a t ht x) (hk v) (abs_nonneg _) hH
    · intro l _ t ht x
      simp_rw [he a l ht]
      exact (hf.scale _).int
    · intro l hl t ht
      have hq := (hb l a t ht).tensor hf
      unfold jetSquare
      simp_rw [he a l ht]
      exact ⟨hq.int,hq.le.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := B) (fun i _ => hB i) (mem_words.mpr hl)) hf.nonneg)⟩
  · intro a t ht l x i
    exact ((hm i).scale (spatialJet l u a t x)).congr
      (fun v => (he a l ht x v).symm) (mul_zero _)

end MicroFamily

end BoltzmannBlowup.Fluid.Thermal.Profile
