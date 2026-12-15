module

public import BoltzmannBlowup.Fluid.Classical.Matrix
public import BoltzmannBlowup.Fluid.Classical.Moving

/-!
# Similarity coordinates for an exterior point

Section 5, `eq:control`. We scale the phase perturbation by the length
of the transported position, keeping the other parameters in a compact
set. A compensating velocity translation then realises the desired change
of physical phase variables exactly near the identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

namespace Chart

/-- Unit direction, free-flight coefficient and rescaled base velocity. -/
abbrev Data := Vel × ℝ × Vel

/-- Perturbation of the transported position in rescaled coordinates. -/
def delta (z : Data) (p : Phase) : Vel := p.1 + z.2.1 • p.2

/-- The linear part of the transformation in rescaled coordinates. -/
def linear (z : Data) (p : Phase) := matrix z.1 (delta z p)

/-- Scale of the linear transformation. -/
def radius (z : Data) (p : Phase) := size z.1 (delta z p)

/-- Rescaled compensating velocity translation. -/
def offset (z : Data) (p : Phase) := z.2.2 + p.2 - linear z p z.2.2

private theorem delta_smooth :
    ContDiff ℝ ∞ (fun p : Data × Phase => (p.1.1, delta p.1 p.2)) := by
  have hx : ContDiff ℝ ∞ (fun p : Data × Phase => p.2.1) := contDiff_snd.fst
  have hv : ContDiff ℝ ∞ (fun p : Data × Phase => p.2.2) := contDiff_snd.snd
  have hl : ContDiff ℝ ∞ (fun p : Data × Phase => p.1.2.1) := contDiff_fst.snd.fst
  have hd : ContDiff ℝ ∞ (fun p : Data × Phase => p.1.2.1 • p.2.2) := hl.smul hv
  exact contDiff_fst.fst.prodMk (hx.add hd)

/-- Smoothness of the rescaled matrix. -/
theorem linear_smooth : ContDiff ℝ ∞ (Function.uncurry linear) :=
  ContDiff.comp (g := Function.uncurry matrix)
    (f := fun p : Data × Phase => (p.1.1, delta p.1 p.2)) matrix_smooth delta_smooth

/-- Smoothness of the rescaled radius. -/
theorem radius_smooth : ContDiff ℝ ∞ (Function.uncurry radius) :=
  ContDiff.comp (g := Function.uncurry size)
    (f := fun p : Data × Phase => (p.1.1, delta p.1 p.2)) size_smooth delta_smooth

/-- Smoothness of the compensating velocity translation. -/
theorem offset_smooth : ContDiff ℝ ∞ (Function.uncurry offset) :=
  (contDiff_fst.snd.snd.add contDiff_snd.snd).sub
    (linear_smooth.clm_apply contDiff_fst.snd.snd)

/-- Smoothness of all rescaled parameters at fixed auxiliary data. -/
theorem fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Data → Phase → E}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (z : Data) : ContDiff ℝ ∞ (f z) :=
  hf.comp (show ContDiff ℝ ∞ (fun p : Phase => (z,p)) by fun_prop)

variable {z : Data}

/-- A motion carrying the desired displacement at base radius `R`. -/
def family (z : Data) (he : ‖z.1‖ = 1) (R : ℝ) : Motion where
  A p := linear z (R⁻¹ • p)
  b p := R • offset z (R⁻¹ • p)
  r p := radius z (R⁻¹ • p)
  smoothA := (fixed linear_smooth z).comp (contDiff_id.const_smul R⁻¹)
  smoothb := ((fixed offset_smooth z).comp (contDiff_id.const_smul R⁻¹)).const_smul R
  smoothr := (fixed radius_smooth z).comp (contDiff_id.const_smul R⁻¹)
  pos _ := size_pos _ _
  similar _ := similar he _
  A_zero := by simp [linear,delta,matrix_zero he]
  b_zero := by simp [offset,linear,delta,matrix_zero he]
  r_zero := by simp [radius,delta,size_zero he]

variable {R : ℝ} (he : ‖z.1‖ = 1) (hR : 0 < R)

include hR

/-- The velocity shift is exact for every parameter. -/
theorem vel_shift (p : Phase) :
    (family z he R).vel (R • z.2.2) p = R • z.2.2 + p.2 := by
  change linear z (R⁻¹ • p) (R • z.2.2) + R • offset z (R⁻¹ • p) = _
  rw [offset, map_smul, smul_sub, smul_add, show (R⁻¹ • p).2 = R⁻¹ • p.2 by rfl,
    smul_inv_smul₀ hR.ne']
  abel

/-- Near zero the linear part moves the transported position by the desired amount. -/
theorem position_shift :
    ∀ᶠ p in 𝓝 (0 : Phase), (family z he R).A p (R • z.1) = R • z.1 + delta z p := by
  have hc : Tendsto (fun p : Phase => delta z (R⁻¹ • p)) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun p : Phase => delta z (R⁻¹ • p)) := by unfold delta; fun_prop
    simpa [delta] using (hh.tendsto (0 : Phase))
  filter_upwards [hc.eventually step_eq] with p hp
  change matrix z.1 (delta z (R⁻¹ • p)) (R • z.1) = _
  change step (delta z (R⁻¹ • p)) = delta z (R⁻¹ • p) at hp
  rw [map_smul, move he, hp, smul_add]
  have hh : delta z (R⁻¹ • p) = R⁻¹ • delta z p := by
    unfold delta
    rw [smul_add, show (R⁻¹ • p).2 = R⁻¹ • p.2 by rfl, show (R⁻¹ • p).1 = R⁻¹ • p.1 by rfl]
    rw [smul_comm z.2.1]
  rw [hh, smul_inv_smul₀ hR.ne']

/-- The moving-frame pullback near the identity is an ordinary
translation up to the cubic Jacobian. -/
theorem exact_shift {ε T t : ℝ} {x v : Vel} (hY : Y ε T t x v = R • z.1)
    (hv : v = R • z.2.2) (hl : z.2.1 = (T-t)/ε) :
    (fun p => (moving (family z he R) ε T t x).point v p) =ᶠ[𝓝 0]
      (fun p => (x,v) + p) := by
  let a := family z he R
  let L := (T-t)/ε
  filter_upwards [position_shift he hR] with p hp
  have hv' : a.A p v + a.b p = v + p.2 := by rw [hv]; exact vel_shift he hR p
  rw [← hY] at hp
  change a.A p (x + L • v) = x + L • v + (p.1 + z.2.1 • p.2) at hp
  rw [map_add, map_smul, hl] at hp
  refine Prod.ext ?_ hv'
  change a.A p x - L • a.b p = x + p.1
  calc
    _ = a.A p x + L • a.A p v - L • (a.A p v + a.b p) := by rw [smul_add]; abel
    _ = x + p.1 := by rw [hp, hv', smul_add]; unfold L; abel

end Chart
end BoltzmannBlowup.Fluid.Classical
