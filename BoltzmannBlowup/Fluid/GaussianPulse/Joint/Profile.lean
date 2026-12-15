module

public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Transverse
public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Axial
public import BoltzmannBlowup.Fluid.GaussianPulse.Joint.Signed
public import BoltzmannBlowup.Fluid.GaussianPulse.Jets.Return

/-!
# Uniform estimates for the moving Gaussian packet

For §5 (`eq:control`), multiply the four smooth local estimates.
The powers of the physical position are absorbed into half the
Gaussian. The velocity support and the angular profile of the
packet are preserved for every fixed derivative order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.GaussianPulse.Joint

open Pulse Lift
open BoltzmannBlowup.Fluid.Classical (Motion)

variable {M d : ℝ}

/-- All commuting derivatives vanish off the annulus, with no restriction
on the size of the spatial arguments. -/
theorem outside {S : Packets} {n : ℕ} {p : Phase} (hn : (S.P n).K₀ ≤ speed n)
    (h : ¬ (speed n/2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4 * speed n))
    (ε d : ℝ) (a : Motion) : profile S d n ∘ move ε n p a =ᶠ[𝓝 0] 0 := by
  let s := {q : Phase | ‖q.2‖ ∈ Icc (speed n/2) (4*speed n)}
  have hc : IsClosed s := isClosed_Icc.preimage continuous_snd.norm
  have hu : move ε n p a 0 ∈ sᶜ := by rw [move_zero]; exact h
  filter_upwards [((move_smooth ε n p a).continuous.tendsto _).eventually
    (hc.isOpen_compl.mem_nhds hu)] with q hq
  exact not_ne_iff.mp fun h' => hq (profile_support hn (d := d) (p := move ε n p a q) h')

/-- Product estimate for the Gaussian, annular cutoff and both inverse
brackets on the support of a positive packet. -/
theorem positive_bound (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ d n (p : Phase),
      speed n / 2 ≤ ‖p.2‖ → ‖p.2‖ ≤ 4 * speed n →
      Jets.Bound m (positivePart d n ∘ move ε n p a)
        (C * (loss m n p)^4 * gaussian n p.1 * Jets.envelope d n p) := by
  obtain ⟨A,hA,ha⟩ := Across.bound ε m hM
  obtain ⟨B,hB,hb⟩ := Along.bound ε m hM
  obtain ⟨C,hC,hc⟩ := cutoff_bound ε m hM
  obtain ⟨D,hD,hd⟩ := gaussian_bound ε m hM
  refine ⟨(2:ℝ)^m * D * (2^m * C * (2^m * A * B)), by positivity,
    fun {a} ht d n p hl hu => ?_⟩
  have hs := speed_pos n
  have hr := sc_pos n (-d)
  have hv := (hc ht n p hl hu).scale (by positivity : 0 ≤ sc n (-d) * (speed n ^ 3)⁻¹)
  have hw := (ha ht n p hl).mul (hb ht n p hl)
  refine ((hd ht n p).mul (hv.mul hw)).mono ?_
  rw [Jets.envelope,show shape n p.1 p.2 = Jets.radialWeight p * Jets.axialWeight n p from rfl]
  exact le_of_eq (by ring)

/-- Common bound on the actual moving profile with the Gaussian at
the original exponent, before absorbing the position factors. -/
theorem profile_bound (S : Packets) (hd : d ≤ 1/128) (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n, (S.P n).K₀ ≤ speed n →
      ∀ p, Jets.Bound m (profile S d n ∘ move ε n p a)
        (C * (loss m n p)^4 * gaussian n p.1 * Jets.envelope d n p) := by
  obtain ⟨A,hA,ha⟩ := signed_bound S hd ε m hM
  obtain ⟨B,hB,hb⟩ := positive_bound ε m hM
  refine ⟨A+B, by positivity, fun {a} ht n hn p => ?_⟩
  have hG : 0 < gaussian n p.1 := Real.exp_pos _
  have hP := Jets.envelope_pos d n p
  have hL := one_le_loss m n p
  by_cases h : speed n/2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 4*speed n
  · have h₁ := (ha ht n hn p).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide : 4 ≠ 0)) hA.le) hG.le) hP.le)
    exact (h₁.add (hb ht d n p h.1 h.2)).mono (le_of_eq (by ring))
  exact Jets.Bound.zero (outside hn h ε d a) (by positivity)

/-- Absorption of the full polynomial cost into half the Gaussian. -/
theorem packet_bound (S : Packets) (hd : d ≤ 1/128) (ε : ℝ) (m : ℕ) (hM : 1 ≤ M) :
    ∃ C > (0:ℝ), ∀ {a : Motion}, a.Tame m M → ∀ n, (S.P n).K₀ ≤ speed n →
      ∀ p, Jets.Bound m (profile S d n ∘ move ε n p a)
        (C * Real.exp (-‖radius n • p.1‖^2/2) * Jets.envelope d n p) := by
  obtain ⟨C,hC,h⟩ := profile_bound S hd ε m hM
  let k := 2*(m*4)
  refine ⟨C * Real.exp ((k:ℝ)^2/2), by positivity, fun {a} ht n hn p => ?_⟩
  refine (h ht n hn p).mono (mul_le_mul_of_nonneg_right ?_ (Jets.envelope_pos d n p).le)
  have he : (loss m n p)^4 = Jets.size n p ^ k := by
    rw [loss,cost,← pow_mul,← pow_mul]
    rfl
  rw [he, mul_assoc, mul_comm (_ ^ k), mul_assoc]
  exact mul_le_mul_of_nonneg_left (Jets.absorb _ _ _) hC.le

end BoltzmannBlowup.Fluid.GaussianPulse.Joint
