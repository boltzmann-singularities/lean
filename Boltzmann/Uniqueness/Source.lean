module

public import Boltzmann.Uniqueness.Sign
public import Boltzmann.Construction.Weight

/-!
# Source estimate at comparison times in §6

At any signed contact, the small bound on f transfers to the competitor.
For (N) the first mixed term uses the barrier itself. For (C) the second
factor needs no derivatives and we may use the signed difference at each
earlier time, which allows integration along a characteristic.

Section 6 (`sec:consequences`). See `Uniqueness.Contact.replacement` and
`Uniqueness.Contact.source_le`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Uniqueness
open Geometry Set MeasureTheory

/-- The order-zero consequence of `eq:bilin` needed by both comparisons. -/
def Bilinear {N : Bool} (q γ s : ℝ) (A : AngularLaw s N) (C : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 2, t ≠ 1 → ∀ (x v : Vel) {Cg Ch : ℝ} {g h : Vel → ℝ},
    Profile q t x Cg g → RegularProfile N q t x v Ch h → ∀ b : ℝ, 0 < b →
      |carleman (fun r => r ^ γ) (A.μ.restrict (Icc b 1)) g h v| ≤
        C * Cg * Ch * collisionWeight q γ s A t x v * W q t x v

/-- The common coefficient for the two mixed terms after comparison. -/
def comparisonConstant (q A C : ℝ) : ℝ :=
  C * (A + barrierFactor q) * barrierFactor q + C * barrierFactor q * A

variable {p q A C γ s η K M ε t u ι T : ℝ} {x v y : Vel}
    {N : Bool} {L : AngularLaw s N} {f g : Gas} {d : Vel → Vel → ℝ}

/-- Positivity of the coefficient, independently of the competitor. -/
theorem comparisonConstant_pos (q : ℝ) (hA : 0 ≤ A) (hC : 0 < C) :
    0 < comparisonConstant q A C := by
  have := barrierFactor_pos q
  unfold comparisonConstant
  positivity

/-- The signed difference retains the small amplitude of the barrier. -/
theorem Contact.signed_profile (hc : Contact (g - f) q η K ε T M t x v ι)
    (hη : η < 1) (hK : 0 ≤ K) (hε : 0 < ε) (hs : K * ε ≤ 1)
    (hT : T ≤ 2) (hf : OnSlab f 0 2) (hg : OnSlab g 0 T)
    (hu : u ∈ Icc (0 : ℝ) t) (y : Vel) :
    Profile q u y (barrierFactor q * M * ε) (signed ι (g u y) (f u y)) := by
  have huT := Icc_subset_Icc le_rfl hc.interior.2.le hu
  have hu' := Icc_subset_Icc le_rfl hT huT
  have hbf := barrierFactor_pos q
  have hm := hc.amplitude.1
  refine ⟨by positivity, continuous_const.mul
    ((hg.velocity huT y).sub (hf.velocity hu' y)), fun w => ?_⟩
  rw [signed, abs_mul, hc.unit, one_mul]
  exact (hc.bound u hu y w).trans (barrier_le_factor hη hm hε hK hs hu' _ _ _)

/-- At and prior to contact g is small in the relaxed weight W'. -/
theorem Contact.competitor_profile (hc : Contact (g - f) q η K ε T M t x v ι)
    (hη : η < 1) (hK : 0 ≤ K) (hε : 0 < ε) (hs : K * ε ≤ 1)
    (hT : T ≤ 2) (hg : OnSlab g 0 T) (hu : u ∈ Icc (0 : ℝ) t)
    (hA : 0 ≤ A) (hf : Profile q u y (A * ε) (f u y)) :
    Profile q u y ((A + barrierFactor q) * ε) (g u y) := by
  have huT := Icc_subset_Icc le_rfl hc.interior.2.le hu
  have hu' := Icc_subset_Icc le_rfl hT huT
  have hbf := barrierFactor_pos q
  refine ⟨by positivity, hg.velocity huT y, fun w => ?_⟩
  have hd := (hc.bound u hu y w).trans
    (barrier_le_factor hη hc.amplitude.1 hε hK hs hu' _ _ _)
  have hm := mul_le_of_le_one_right hbf.le hc.amplitude.2
  have hd' := hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hm hε.le) (W_pos _ _ _ _).le)
  simp only [Pi.sub_apply] at hd'
  have h := abs_add_le (g u y w - f u y w) (f u y w)
  rw [sub_add_cancel] at h
  exact (h.trans (add_le_add hd' (hf.bound w))).trans_eq (by ring)

/-- Admissible second argument at ordinary comparison times. In (N) we
only ask for it at the contact, while (C) allows any earlier time. -/
theorem Contact.replacement (hc : Contact (g - f) q η K ε T M t x v ι)
    (hη₀ : 0 ≤ η) (hη : η < 1) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (hε : 0 < ε) (hs : K * ε ≤ 1) (hT : T ≤ 2)
    (hu : u ∈ Icc (0 : ℝ) t) (hN : N = true → u = t ∧ y = x)
    (hd : Profile q u y (barrierFactor q * M * ε) (signed ι (g u y) (f u y))) :
    ∃ H : Vel → ℝ, RegularProfile N q u y v (barrierFactor q * M * ε) H ∧
      signed ι (g u y) (f u y) v = H v ∧ ∀ w, signed ι (g u y) (f u y) w ≤ H w := by
  cases N with
  | false =>
    exact ⟨_, ⟨hd, fun h => False.elim (Bool.false_ne_true h)⟩, rfl, fun _ => le_rfl⟩
  | true =>
    obtain ⟨rfl, rfl⟩ := hN rfl
    have hu' := Icc_subset_Icc le_rfl hT (Ioo_subset_Icc_self hc.interior)
    refine ⟨_, barrier_regular_profile true hq hη₀ hη hc.amplitude.1 hε hK hs hu' y v,
      hc.eq, fun w => ?_⟩
    apply (le_abs_self _).trans
    rw [signed, abs_mul, hc.unit, one_mul]
    exact hc.current y w

/-- The source difference is bounded independently of the original decay
constant of the competing solution. -/
theorem Contact.source_le (hc : Contact (g - f) q η K ε T M t x v ι)
    (hp : Parameters q γ s N) (hbil : Bilinear q γ s L C)
    (hη₀ : 0 ≤ η) (hη : η < 1) (hK : 0 ≤ K)
    (hε : 0 < ε) (hs : K * ε ≤ 1) (hT : T ≤ 2)
    (hf : Solves γ L.μ d f) (hg : Competitor p γ L.μ N d T g)
    (hu : u ∈ Ioc (0 : ℝ) t) (hu' : u ≠ 1) (hN : N = true → u = t ∧ y = x)
    (hA : 0 ≤ A) (hreg : RegularProfile N q u y v (A * ε) (f u y)) :
    ι * (source γ L.μ g u y v - source γ L.μ f u y v) ≤
      comparisonConstant q A C * ε * collisionWeight q γ s L u y v *
        (M * ε * W q u y v) := by
  have huT : u ∈ Ioo (0 : ℝ) T := ⟨hu.1, hu.2.trans_lt hc.interior.2⟩
  have hu₂ := Icc_subset_Icc le_rfl hT (Ioo_subset_Icc_self huT)
  have hu₀ := Ioc_subset_Icc_self hu
  have hd := hc.signed_profile hη hK hε hs hT hf.continuous hg.continuous hu₀ y
  have hgp := hc.competitor_profile hη hK hε hs hT hg.continuous hu₀ hA hreg.toProfile
  obtain ⟨H, hH, he, hle⟩ := hc.replacement hη₀ hη (by linarith [hp.p_gt]) hK hε hs hT hu₀ hN hd
  have h₁ := hbil u hu₂ hu' y v hgp hH
  have h₂ := hbil u hu₂ hu' y v hd hreg
  exact (collision_comparison hp hreg.toProfile hgp hH.toProfile hd
    (hg.nonneg u (Ioo_subset_Icc_self huT) y) he hle
    (hg.classical u huT hu' y v).collision (hf.classical u hu₂ hu' y v).collision
    h₁ h₂).trans_eq (by unfold comparisonConstant; ring)

end Boltzmann.Uniqueness
