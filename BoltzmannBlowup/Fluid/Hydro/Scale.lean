module

public import BoltzmannBlowup.Fluid.Hydro
public import BoltzmannBlowup.Fluid.Space.Dilation

/-!
# Change of scales in the strong fluid equations

Two changes of scales are needed in `eq:NS`. Multiplying time and
velocity by two converts the viscosity-one solution to viscosity two.
Parabolic dilations preserve the viscosity and give comparison fields
smooth beyond the prescribed terminal time.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace BoltzmannBlowup.Fluid

open Regular

variable {A b c S T ν : ℝ} {f g : ℝ → Vel → ℝ}

/-- Simultaneous amplitude, space and time scaling of a scalar field. -/
def changeScale (A b c : ℝ) (f : ℝ → Vel → ℝ) (t : ℝ) (x : Vel) : ℝ :=
  A * f (c*t) (b • x)

/-- Scaling of a velocity with time factor equal to amplitude times spatial scale. -/
def changeVelocity (a b : ℝ) (u : Field) (t : ℝ) (x : Vel) : Vel :=
  a • u (a*b*t) (b • x)

/-- A smooth scalar function has smooth derivatives in coordinate directions. -/
theorem smooth_xDeriv {φ : Vel → ℝ} (h : ContDiff ℝ ∞ φ) (l : List (Fin 3)) :
    ContDiff ℝ ∞ (xDeriv l φ) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

/-- Dilation factors in an arbitrary spatial jet. -/
theorem xDeriv_scale {φ : Vel → ℝ} (h : ContDiff ℝ ∞ φ) (l : List (Fin 3)) (A b : ℝ) :
    xDeriv l (fun x => A * φ (b • x)) = fun x => A * b^l.length * xDeriv l φ (b • x) := by
  induction l with
  | nil => simp [xDeriv]
  | cons i l ih =>
    funext x
    rw [xDeriv, ih]
    have hd := (smooth_xDeriv h l).differentiable (by simp) (b • x)
    have h' := (hd.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul b)).const_smul
      (A * b ^ l.length)
    change fderiv ℝ ((A * b ^ l.length) • (xDeriv l φ ∘ (fun y : Vel => b • y))) x (axis i) = _
    rw [h'.fderiv]
    simp [xDeriv, pow_succ]
    ring

/-- Transfer regularity across a change that is invisible on the time interval. -/
theorem HydroRegular.congr (h : HydroRegular S f) (he : EqOn g f (Icc 0 S)) :
    HydroRegular S g where
  smooth t ht := he ht ▸ h.smooth t ht
  continuous l := (h.continuous l).congr fun z hz => by simp only [he hz.1]
  bounds l := by
    obtain ⟨C, hc, hC⟩ := h.bounds l
    exact ⟨C, hc, fun t ht => by rw [he ht]; exact hC t ht⟩

/-- The rescaled time runs inside the original interval. -/
theorem mapsTo_scale (hc : 0 < c) (hs : c*S ≤ T) :
    MapsTo (fun t => c*t) (Icc 0 S) (Icc 0 T) :=
  fun _ ht => ⟨mul_nonneg hc.le ht.1, (mul_le_mul_of_nonneg_left ht.2 hc.le).trans hs⟩

/-- Spatial regularity is stable under constant changes of scale. -/
theorem HydroRegular.scale (h : HydroRegular T f) (A : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hs : c*S ≤ T) : HydroRegular S (changeScale A b c f) := by
  have ht := mapsTo_scale hc hs
  have hjet (l : List (Fin 3)) {t : ℝ} (ht' : t ∈ Icc 0 S) :
      xDeriv l (changeScale A b c f t) =
        fun x => A * b^l.length * xDeriv l (f (c*t)) (b • x) :=
    xDeriv_scale (h.smooth _ (ht ht')) l _ _
  constructor
  · intro t ht'
    have h' := h.smooth _ (ht ht')
    exact contDiff_const.mul (h'.comp (contDiff_id.const_smul b))
  · intro l
    have hz := (h.continuous l).comp (f := fun z : ℝ × Vel => (c*z.1, b • z.2))
      (by fun_prop) (s := Icc 0 S ×ˢ (univ : Set Vel)) (fun _ hx => ⟨ht hx.1, trivial⟩)
    exact ((continuousOn_const (c := A * b^l.length)).mul hz).congr fun z hz' => by
      rw [hjet l hz'.1]; rfl
  · intro l
    obtain ⟨C, hc', hC⟩ := h.bounds l
    let d := A * b ^ l.length
    refine ⟨max (|d| * C) (d^2 * ((b ^ 3)⁻¹ * C)), by positivity, fun t ht' => ?_⟩
    rw [hjet l ht']
    obtain ⟨hx, hi, hb'⟩ := hC _ (ht ht')
    constructor
    · intro x
      rw [abs_mul]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_left (hx _) (abs_nonneg d))
    simp only [mul_pow (A * b ^ l.length)]
    refine ⟨(hi.comp_smul hb.ne').const_mul _, le_max_of_le_right ?_⟩
    rw [integral_const_mul,
      Measure.integral_comp_smul_of_nonneg volume (fun x => (xDeriv l (f (c*t)) x)^2) b
        (hR := hb.le), show Module.finrank ℝ Vel = 3 by simp [Vel], smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ (b ^ 3)⁻¹))
      (sq_nonneg d)

private theorem scaled_jet_deriv (h : HydroComponent T f) (A b : ℝ)
    (hc : 0 < c) (hs : c*S ≤ T) (l : List (Fin 3)) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) :
    HasDerivWithinAt
      (fun s => xDeriv l (changeScale A b c f s) x)
      (xDeriv l (changeScale (A*c) b c (hydroTime T f) t) x) (Icc 0 S) t := by
  have hm := mapsTo_scale hc hs
  have hd : HasDerivWithinAt (fun s => c*s) c (Icc 0 S) t := by
    simpa using (hasDerivWithinAt_id t (Icc 0 S)).const_mul c
  have H := ((h.deriv l _ (hm ht) (b • x)).comp t hd hm).const_mul (A*b^l.length)
  have e (s) (hs' : s ∈ Icc 0 S) :
      xDeriv l (changeScale A b c f s) x =
        (A*b^l.length) * xDeriv l (f (c*s)) (b • x) :=
    congrFun (xDeriv_scale (h.smooth _ (hm hs')) l A b) x
  unfold changeScale
  rw [xDeriv_scale (h.time.smooth _ (hm ht))]
  convert H.congr e (e t ht) using 1
  · rfl
  · dsimp only; ring

/-- The derivative in the new time variable gains the time factor. -/
theorem hydroTime_scale (h : HydroComponent T f) (A b : ℝ)
    (hc : 0 < c) (hs : c*S ≤ T) (hS : 0 < S) :
    EqOn (hydroTime S (changeScale A b c f))
      (changeScale (A*c) b c (hydroTime T f)) (Icc 0 S) := by
  intro t ht
  funext x
  exact (scaled_jet_deriv h A b hc hs [] ht x).derivWithin (uniqueDiffOn_Icc hS t ht)

/-- The same scaling preserves the time differentiability of the spatial jets. -/
theorem HydroComponent.scale (h : HydroComponent T f) (A : ℝ) (hb : 0 < b) (hc : 0 < c)
    (hs : c*S ≤ T) (hS : 0 < S) : HydroComponent S (changeScale A b c f) where
  toHydroRegular := h.toHydroRegular.scale A hb hc hs
  time := (h.time.scale (A*c) hb hc hs).congr (hydroTime_scale h _ _ hc hs hS)
  deriv l t ht x := by
    rw [hydroTime_scale h A b hc hs hS ht]
    exact scaled_jet_deriv h A b hc hs l ht x

variable {u : Field} {p : ℝ → Vel → ℝ} {a : ℝ}

/-- The pressure and viscosity factors for a change of space and time. -/
theorem NavierStokes.scale (h : NavierStokes ν T u p) (ha : 0 < a) (hb : 0 < b)
    (hs : a*b*S ≤ T) (hS : 0 < S) :
    NavierStokes (a*ν/b) S (changeVelocity a b u) (changeScale (a^2) b (a*b) p) := by
  have hc := mul_pos ha hb
  have he (i : Fin 3) :
      component (changeVelocity a b u) i = changeScale a b (a*b) (component u i) := by
    funext t x
    simp [component, changeVelocity, changeScale]
  constructor
  · intro i
    rw [he]
    exact (h.velocity i).scale a hb hc hs hS
  · exact h.pressure.scale _ hb hc hs hS
  · have hu := (h.compact.comp_smul hb.ne').smul_left (f := fun _ => a)
    unfold changeVelocity
    rw [mul_zero]
    exact hu
  · intro t ht x
    have ht' := mapsTo_scale hc hs ht
    have hjet (i : Fin 3) := xDeriv_scale ((h.velocity i).smooth _ ht') [i] a b
    simp only [he]
    unfold changeScale
    simp only [hjet,
      List.length_cons, List.length_nil, zero_add, pow_one]
    rw [← Finset.mul_sum, h.div _ ht', mul_zero]
  · intro t ht x i
    have ht' := mapsTo_scale hc hs ht
    rw [he, hydroTime_scale (h.velocity i) _ _ hc hs hS ht]
    unfold changeScale changeVelocity
    simp only [PiLp.smul_apply, smul_eq_mul,
      xDeriv_scale ((h.velocity i).smooth _ ht'), xDeriv_scale (h.pressure.smooth _ ht'),
      List.length_cons, List.length_nil, zero_add, pow_one, one_add_one_eq_two]
    have e (X Y : ℝ) : a * X * (a*b*Y) = (a^2*b) * (X * Y) := by ring
    simp only [e, ← Finset.mul_sum]
    field_simp
    exact h.momentum _ ht' (b • x) i

/-- Smooth solutions on all compact subintervals before the terminal time. -/
def StrongFlow (ν T : ℝ) (u : Field) : Prop :=
  ∃ p : ℝ → Vel → ℝ, ∀ S ∈ Ioo 0 T, NavierStokes ν S u p

/-- The compact-data viscosity-two hypothesis of the fluid theorem. -/
abbrev NS (T : ℝ) (u : Field) := StrongFlow 2 T u

/-- The change of viscosity in the application of the whole-space result. -/
theorem StrongFlow.double (h : StrongFlow 1 1 u) :
    NS (1/2) (fun t x => (2 : ℝ) • u (2*t) x) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨changeScale (2^2) 1 (2*1) p, fun S hS => ?_⟩
  obtain ⟨hS, hS'⟩ := hS
  have H := (hp (2*1*S) ⟨by positivity, by linarith⟩).scale
    (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1) le_rfl hS
  unfold changeVelocity at H
  simpa using H

/-- A parabolic dilation with factor less than one extends past T. -/
theorem StrongFlow.extend (h : StrongFlow ν T u) (hT : 0 < T) (hb : 0 < b) (hb' : b < 1) :
    ∃ S > T, ∃ p, NavierStokes ν S (changeVelocity b b u) p := by
  obtain ⟨p, hp⟩ := h
  have hle : T < T / (b*b) := (lt_div_iff₀ (by positivity)).mpr
    (mul_lt_of_lt_one_right hT ((mul_lt_of_lt_one_right hb hb').trans hb'))
  obtain ⟨S, hS, hS'⟩ := exists_between hle
  refine ⟨S, hS, changeScale (b^2) b (b*b) p, ?_⟩
  have hs := hT.trans hS
  have H := (hp (b*b*S) ⟨by positivity, by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hS'⟩).scale hb hb le_rfl hs
  rwa [show b*ν/b = ν by field_simp] at H

end BoltzmannBlowup.Fluid
