module

public import Boltzmann.Passage.Solves
public import Boltzmann.Fast.Smooth
public import Boltzmann.Uniqueness.Main
public import Boltzmann.Data.Consequences
public import Boltzmann.Main

/-!
# The classical equation through the focus

The paragraph following Theorem 1 states that the equation is
classical also at time one if k ≥ 1. In this range the complete
velocity kernel is integrable at order zero. We get a continuous
source on the slab, and differentiate the characteristic identity.
The scattering value at the focus itself is justified by the order
zero Carleman estimate of §4.

Theorem 1 (`theo:main`). See `UniformPhaseLimit.source_joint` and
`UniformPhaseLimit.classical_through`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann
open Set Filter MeasureTheory
open scoped ContDiff

namespace UniformPhaseLimit
variable {p γ s : ℝ} {N : Bool} {α : Type*} {ε : α → ℝ} {F : α → ℕ → Gas}
    {G f : α → Gas} {φ : α → ℕ → ℕ}
    (h : UniformPhaseLimit p ε F G φ f)

include h

/-- The two pieces of the limiting estimate used in §6. -/
theorem wordEstimates : Uniqueness.WordEstimates p ε f :=
  ⟨h.phase_smooth, h.words⟩

/-- Joint continuity of the nonlinear source up to and through t = 1. -/
theorem source_joint (hp : Parameters p γ s N) (L : AngularLaw s N)
    (he : ∀ a, 0 < ε a) (hk : 1 ≤ k p γ s) (a : α) :
    Fast.Joint (Icc 0 2) (source γ L.μ (f a)) := by
  have hj := Fast.jets_slabD (h.regular a) le_rfl
  rw [slabD_zero] at hj
  have hd : Fast.JetDecay (Icc 0 2) (Fast.residue p γ s) (f a) := by
    obtain ⟨C,hC,hb⟩ := h.tensor_bounds he
    refine Fast.jetDecay_of_tensor hj fun j t _ x =>
      ⟨C j * ε a,mul_nonneg (hC _) (he _).le,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz v
    refine (hb a j z.1 hz.1 z.2 v).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (hC _) (he _).le))
    refine (W_le_tail (by linarith [hp.p_gt] : 0 ≤ p) _ _ _).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (one_le_bracket _) (by
      unfold Fast.residue
      linarith [show (1 : ℝ) ≤ (k p γ s : ℝ) by exact_mod_cast hk])
  exact Fast.joint_pair L hp hd hd

/-- The equation at the singular time whenever k is positive. -/
theorem classical_through (hp : Parameters p γ s N) (L : AngularLaw s N)
    (he : ∀ a, 0 < ε a) (a : α) (hid : CharacteristicIdentity (f a) (source γ L.μ (f a)))
    (hk : 1 ≤ k p γ s) (x v : Vel) :
    ClassicalAt γ L.μ (f a) 2 1 x v := by
  have ht : (1 : ℝ) ∈ Icc 0 2 := by norm_num
  have hC : ContinuousOn (fun z : ℝ × Vel × Vel =>
      source γ L.μ (f a) z.1 z.2.1 z.2.2) (Icc 0 2 ×ˢ univ) :=
    h.source_joint hp L he hk a
  have hc : ContinuousOn (fun r => source γ L.μ (f a) r (x - v + r • v) v) (Icc 0 2) :=
    hC.comp' (f := fun r : ℝ => (r,x - v + r • v,v)) (by fun_prop) fun _ hr => ⟨hr,mem_univ _⟩
  constructor
  · obtain ⟨C,hb,hg⟩ := h.words []
    have hs : ContDiff ℝ 2 (f a 1 x) :=
      ((h.phase_smooth a 1 ht).comp (show ContDiff ℝ ∞ (fun w : Vel => (x,w)) by
        fun_prop)).of_le (by simp)
    have hv : Uniqueness.Profile p 1 x (C * ε a) (f a 1 x) := by
      refine ⟨mul_nonneg hb (he _).le,hs.continuous,fun w => ?_⟩
      rw [mul_assoc]
      exact hg a 1 ht x w
    have hi := hv.integrable_at hp L ht (by omega) (fun _ => hs) v
    exact hasCollision_of_integrable hp L hv.continuous.measurable hv.nonneg
      (hv.tail (by linarith [hp.p_gt])) hi
  · have hd := Passage.derivative_of_identity hid
      ((hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self) :
        IntegrableOn (fun r => source γ L.μ (f a) r (x - v + r • v) v) (Ioo (0 : ℝ) 2))
      ht (hc 1 ht)
    rw [one_smul, sub_add_cancel] at hd
    apply hd.congr_of_mem _ ht
    intro r _
    rw [show x + (r - 1) • v = x - v + r • v by module]

end UniformPhaseLimit
end Boltzmann
