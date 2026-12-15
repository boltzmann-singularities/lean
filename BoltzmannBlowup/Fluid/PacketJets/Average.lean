module

public import BoltzmannBlowup.Fluid.PacketJets.Generator
public import BoltzmannBlowup.Fluid.JointLift.Packet
public import BoltzmannBlowup.Fluid.Lift.Decay

/-!
# Mixed derivative estimates for the explicit right inverse

The operators in `eq:liftdecay` (3.2) can act in any order. The same
line integral proof works for the full joint spectrum and for separated
terms. The main statements are `average_mixed` for a general joint
amplitude and `separated_mixed` for a separated amplitude.
-/

@[expose] public section
noncomputable section

open SchwartzMap
open scoped ContDiff

namespace BoltzmannBlowup.Fluid.PacketJets

/-- All mixed parameter derivatives of a free-line average have the
anisotropic decay of the ordinary derivatives. -/
theorem average_controlled {H : JointLift.Amplitude} (hH : JointLift.Shell H) :
    Controlled (JointLift.average H) 1 := by
  intro j L
  obtain ⟨C,hC,h⟩ := JointLift.average_estimate (E := Param) H hH j L
  refine ⟨C,hC,fun K hK p => ?_⟩
  exact (h K hK p.1 p.2 (variation p) (variation_shear hK p)).trans_eq
    (by simp only [weight,mul_assoc])

/-- The full estimate after arbitrary products of joint generators and
translations for a general time-dependent Schwartz amplitude. -/
theorem average_mixed {H : JointLift.Amplitude} (hH : JointLift.Shell H) :
    Mixed (JointLift.average H) 1 :=
  (average_controlled hH).mixed one_pos (fun _ hK => JointLift.average_smooth _ hK)

/-- The same full parameter estimate for a separated amplitude. -/
theorem separated_controlled (φ : 𝓢(ℝ,ℝ)) {H : 𝓢(Phase,ℝ)} (hH : Lift.Shell H) :
    Controlled (Lift.average φ H) 1 := by
  intro j L
  obtain ⟨C,hC,h⟩ := Lift.average_estimate (E := Param) φ H hH j L
  refine ⟨C,hC,fun K hK p => ?_⟩
  exact (h K hK p.1 p.2 (variation p) (variation_shear hK p)).trans_eq
    (by simp only [weight,mul_assoc])

/-- The mixed estimate also holds on the separated products used in
the construction of finite approximation nets. -/
theorem separated_mixed (φ : 𝓢(ℝ,ℝ)) {H : 𝓢(Phase,ℝ)} (hH : Lift.Shell H) :
    Mixed (Lift.average φ H) 1 :=
  (separated_controlled φ hH).mixed one_pos (fun _ hK => Lift.average_smooth _ _ hK)

/-- Raising the support threshold does not affect any of the estimates. -/
theorem Mixed.mono {A : ℝ → Phase → ℝ} {K₀ K₁ : ℝ} (h : Mixed A K₀)
    (hle : K₀ ≤ K₁) : Mixed A K₁ := by
  intro Xs j L
  obtain ⟨C,hC,hb⟩ := h Xs j L
  exact ⟨C,hC,fun K hK => hb K (hle.trans hK)⟩

/-- The radial packet of an arbitrary joint spectrum satisfies (3.2)
also after all the simultaneous infinitesimal generators. -/
theorem spectrum_mixed (u : JointLift.Spectrum) : Mixed u.packet.A u.packet.K₀ :=
  (average_mixed (JointLift.kernel_shell u.weighted)).mono u.one_le

end BoltzmannBlowup.Fluid.PacketJets
