module

public import BoltzmannBlowup.Fluid.LerayFlight.Pair

/-!
# Local production bound for the regularised source

In the flight estimate for Remark 4 (`sec:conclude`), integration in
the partner velocity and scattering direction controls the absolute
source by the L² collision rate and the L² fluctuation at the same
position. The multiplier can depend on both ends of a flight.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.LerayFlight

open Metric LerayEntropy Energy
open scoped ENNReal

variable {R κ B E ε W t : ℝ} {F : Gas}

/-- Squared fluctuation integrated only in the velocity. -/
def fluctColumn (ε : ℝ) (F : Gas) (t : ℝ) (x : Vel) :=
  ∫ w, fluct ε F t x w ^ 2

/-- Squared collision rate integrated over the partner and scattering angle. -/
def rateColumn (ε : ℝ) (F : Gas) (t : ℝ) (z : Phase) :=
  ∫ p, rate ε F t z.1 (z.2,p) ^ 2 ∂collisionMeasure

/-- Integral of the squared collision rate on a time slice. -/
def rateEnergy (ε : ℝ) (F : Gas) (t : ℝ) :=
  ∫ z : Vel × Pair, rate ε F t z.1 z.2 ^ 2 ∂volume.prod collisionVolume

/-- Integrability of the squared rate on a time slice. -/
def RateInt (ε : ℝ) (F : Gas) (t : ℝ) :=
  Integrable (fun z : Vel × Pair => rate ε F t z.1 z.2 ^ 2) (volume.prod collisionVolume)

/-- Integrate the gain at almost every position-velocity pair. The
measurable integral of its absolute value over the partner variables
allows us to remove a nested exceptional set. -/
theorem gain_ae (h : Renormalized ε 0 W F) (ht : t ∈ Icc 0 W) :
    ∀ᵐ z : Phase ∂volume.prod volume, Integrable
      (QplusTerm (F t z.1) (F t z.1) z.2) collisionMeasure := by
  let g (p : Phase × CollisionSpace) :=
    QplusTerm (F t p.1.1) (F t p.1.1) p.1.2 p.2
  have hm := h.slice_measurable ht
  have hv : Measurable (fun p : Phase × CollisionSpace => afterPair (p.1.2,p.2)) :=
    after_preserving.measurable.comp (measurable_fst.snd.prodMk measurable_snd)
  have hg : Measurable g :=
    (hm.comp (measurable_fst.fst.prodMk hv.fst)).mul
      (hm.comp (measurable_fst.fst.prodMk hv.snd))
  have hi : ∀ᵐ z : Phase ∂volume.prod volume,
      (∫⁻ p, ‖g (z,p)‖ₑ ∂collisionMeasure) < ⊤ := by
    refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_lt hg.eNorm.lintegral_prod_right' measurable_const)).mpr ?_
    filter_upwards [h.collision t ht] with x hx
    filter_upwards [hx.2] with v hv'
    exact hv'.2
  filter_upwards [hi] with z hz
  exact ⟨(hg.comp (measurable_const.prodMk measurable_id')).aestronglyMeasurable,hz⟩

/-- All parameters in this bound are fixed independently of a solution.
The velocity restriction concerns only the velocity of the observed particle. -/
def ForceEstimate (R κ B E K : ℝ) : Prop :=
  ∀ {ε W t : ℝ} {F : Gas}, Renormalized ε 0 W F → ε ≤ E → t ∈ Icc 0 W →
    RateInt ε F t → ∀ᵐ z : Phase ∂volume.prod volume,
      z.2 ∈ closedBall (0 : Vel) R → ∀ D ∈ Icc 0 (B/ε),
        D * |force ε κ F t z| ≤ D^2/2 + K *
          (rateColumn ε F t z + fluctColumn ε F t z.1)

/-- The entropy-production estimate with an arbitrary bounded multiplier
can be applied on almost every time slice. -/
theorem force_estimate (hR : 0 ≤ R) (hκ : 0 < κ) (hB : 0 < B) (hE : 0 < E) :
    ∃ K > (0:ℝ), ForceEstimate R κ B E K := by
  obtain ⟨K,hK,hk⟩ := pair_bound hR hκ hB hE
  refine ⟨K,hK,fun {ε W t F} h he ht hr => ?_⟩
  have ha := measurePreserving_prodAssoc (volume : Measure Vel) (volume : Measure Vel)
    collisionMeasure
  have hq := ha.integrable_comp_of_integrable hr
  have hf := (fluct_slice h ht).int
  have hn := h.nonnegative t ht
  have hn' := Measure.ae_ae_of_ae_prod hn
  have hp := Measure.ae_ae_of_ae_prod
    (ha.quasiMeasurePreserving.ae (product_nonneg hn after_preserving))
  filter_upwards [hn,gain_ae h ht,hp,hq.prod_right_ae,
    Measure.quasiMeasurePreserving_fst.ae (h.collision t ht),
    Measure.quasiMeasurePreserving_fst.ae hn',
    Measure.quasiMeasurePreserving_fst.ae hf.prod_right_ae]
    with z hv hg hpos hi hx hw hh
  intro hvR D hD
  let f := F t z.1
  let g (p : CollisionSpace) :=
    (QplusTerm f f z.2 p - f z.2 * f p.1) / (ε^2 * (2 * smoothed κ z.2 (f z.2)))
  have ig : Integrable g collisionMeasure :=
    (hg.sub ((hx.1.comp_fst scattering).const_mul _)).div_const _
  have heq : force ε κ F t z = ∫ p, g p ∂collisionMeasure := by
    unfold g f
    rw [force_eq,Renormalized.collision_signed hx.1 hg,integral_div]
  have iq : Integrable (fun p => rate ε F t z.1 (z.2,p) ^ 2) collisionMeasure := hi
  have ih : Integrable (fun w => fluct ε F t z.1 w ^ 2) := hh
  have ih' : Integrable (fun p : CollisionSpace => fluct ε F t z.1 p.1 ^ 2)
      collisionMeasure := ih.comp_fst scattering
  have im : Integrable (fun p : CollisionSpace => M p.1) collisionMeasure :=
    integrable_M.comp_fst scattering
  rw [heq,← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm g) hD.1).trans ?_
  rw [← integral_const_mul]
  refine (integral_mono_ae (ig.norm.const_mul D)
    ((im.const_mul (D^2/2)).add ((iq.add ih').const_mul K)) ?_).trans ?_
  · filter_upwards [hpos,Measure.quasiMeasurePreserving_fst.ae hw] with p hA hb
    rw [Real.norm_eq_abs]
    exact hk p.1 h.knudsen he hD hvR hv hb hA rfl
  · rw [integral_add' (im.const_mul _) ((iq.add ih').const_mul K),
      integral_const_mul,integral_const_mul,integral_add' iq ih',
      Renormalized.partner_mass integrable_M,Renormalized.partner_mass ih,
      Fluid.mass,integral_M,mul_one]
    exact le_rfl


end BoltzmannBlowup.Fluid.LerayFlight
