module

public import Boltzmann.Equation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Time derivatives of the transport equation

For `eq:boltz` (1.1) and the last step in the proof of `eq:blow` (1.4),
`timeD_transport` differentiates the equation at fixed phase points by
commuting time and space derivatives, starting from the characteristic
form of the equation. All identities hold on both sides of the focus.
`drift_bound` estimates the transport term by a phase derivative.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast
open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- Interior times strictly away from the focus. -/
def regularTimes : Set ℝ := Ioo 0 2 \ {1}

/-- The regular interior times form an open set. -/
theorem isOpen_regularTimes : IsOpen regularTimes := isOpen_Ioo.sdiff isClosed_singleton

/-- Uncurried time and phase coordinates. -/
def jointGas (f : Gas) (z : ℝ × Vel × Vel) : ℝ := f z.1 z.2.1 z.2.2

/-- The term v · ∇ₓ at a fixed phase point. -/
def drift (f : Gas) : Gas := fun t x v =>
  fderiv ℝ (fun z : Vel × Vel => f t z.1 z.2) (x, v) (v, 0)

variable {f : Gas} {g : Vel → Vel → ℝ} {t γ : ℝ} {μ : Measure ℝ}

/-- Time partial in terms of the full derivative. -/
theorem partial_time {x v : Vel} (hf : DifferentiableAt ℝ (jointGas f) (t, x, v)) :
    HasDerivAt (fun a => f a x v) (fderiv ℝ (jointGas f) (t, x, v) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (x, v))) rfl

/-- The next time derivative is the ambient derivative in direction (1,0). -/
theorem timeD_succ_eq (i : ℕ) {x v : Vel}
    (hf : DifferentiableAt ℝ (jointGas (timeD i f)) (t, x, v)) :
    timeD (i + 1) f t x v = fderiv ℝ (jointGas (timeD i f)) (t, x, v) (1, 0) := by
  unfold timeD
  rw [iteratedDeriv_succ]
  exact (partial_time hf).deriv

/-- At each regular interior point, all time derivatives are jointly smooth. -/
theorem smooth_timeD (hf : SmoothOffFocus f) (i : ℕ) (ht : t ∈ regularTimes)
    (x v : Vel) : ContDiffAt ℝ ∞ (jointGas (timeD i f)) (t, x, v) := by
  have hmem : regularTimes ×ˢ (univ : Set (Vel × Vel)) ∈ 𝓝 (t, x, v) :=
    (isOpen_regularTimes.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩
  induction i generalizing t x v with
  | zero =>
    rw [timeD_zero]
    apply ContDiffOn.contDiffAt hf
    exact mem_of_superset hmem fun z hz => ⟨⟨Ioo_subset_Icc_self hz.1.1, hz.1.2⟩, hz.2⟩
  | succ i ih =>
    have h := (ih ht x v hmem).fderiv_right (m := ∞) (by simp)
    apply (h.clm_apply (contDiffAt_const (c := (1, 0)))).congr_of_eventuallyEq
    filter_upwards [hmem] with z hz
    have hmem' := (isOpen_regularTimes.prod isOpen_univ).mem_nhds hz
    exact timeD_succ_eq i ((ih hz.1 z.2.1 z.2.2 hmem').differentiableAt (by simp))

/-- Actual ordinary derivative relation for every order off the focus. -/
theorem hasDerivAt_timeD (hf : SmoothOffFocus f) (i : ℕ) (ht : t ∈ regularTimes)
    (x v : Vel) :
    HasDerivAt (fun a => timeD i f a x v) (timeD (i + 1) f t x v) t := by
  have h := (smooth_timeD hf i ht x v).differentiableAt (by simp)
  rw [timeD_succ_eq i h]
  exact partial_time h

/-- Restriction to a fixed time gives the spatial directional derivative. -/
theorem drift_eq {x v : Vel} (hf : DifferentiableAt ℝ (jointGas f) (t, x, v)) :
    drift f t x v = fderiv ℝ (jointGas f) (t, x, v) (0, v, 0) := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) t (x, v)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (x, v))
  have he := (hf.hasFDerivAt.comp (x, v) ha).fderiv
  exact congrArg (fun L : (Vel × Vel →L[ℝ] ℝ) => L (v, 0)) he

/-- Spatial transport is controlled by the first phase derivative. -/
theorem drift_bound (f : Gas) (t : ℝ) (x v : Vel) :
    |drift f t x v| ≤ ‖phaseD 1 f t x v‖ * ‖v‖ := by
  rw [drift, phaseD, norm_iteratedFDeriv_one]
  simpa only [Real.norm_eq_abs, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)] using
    (fderiv ℝ (fun z : Vel × Vel => f t z.1 z.2) (x, v)).le_opNorm (v, (0 : Vel))

/-- Directional derivatives commute on a neighbourhood of a regular
point. The phase direction is held fixed while time changes. -/
theorem hasDerivAt_drift (hf : SmoothOffFocus f) (i : ℕ) (ht : t ∈ regularTimes)
    (x v : Vel) :
    HasDerivAt (fun a => drift (timeD i f) a x v) (drift (timeD (i + 1) f) t x v) t := by
  let F := jointGas (timeD i f)
  let e : ℝ × Vel × Vel := (1, 0)
  let w : ℝ × Vel × Vel := (0, v, 0)
  have h : ContDiffAt ℝ ∞ F (t, x, v) := smooth_timeD hf i ht x v
  have hdd := (h.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have he : jointGas (timeD (i + 1) f) =ᶠ[𝓝 (t, x, v)]
      (fun z => fderiv ℝ F z e) := by
    filter_upwards [(isOpen_regularTimes.prod isOpen_univ).mem_nhds
      (show (t, x, v) ∈ regularTimes ×ˢ (univ : Set (Vel × Vel)) from ⟨ht, mem_univ _⟩)] with z hz
    exact timeD_succ_eq i ((smooth_timeD hf i hz.1 z.2.1 z.2.2).differentiableAt (by simp))
  have hF := hdd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e (t, x, v))
  have ha := hdd.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (x, v))) rfl
  have hb : HasDerivAt (fun a => fderiv ℝ F (a, x, v) w)
      (fderiv ℝ (fderiv ℝ F) (t, x, v) e w) t := by
    refine (ha.clm_apply (hasDerivAt_const t w)).congr_deriv ?_
    rw [map_zero, add_zero]
  rw [drift_eq ((smooth_timeD hf (i + 1) ht x v).differentiableAt (by simp)),
    he.fderiv_eq, hF.fderiv]
  refine (hb.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simpa [w] using (h.isSymmSndFDerivAt (by simp)).eq e w
  · filter_upwards [isOpen_regularTimes.mem_nhds ht] with a ha'
    exact drift_eq ((smooth_timeD hf i ha' x v).differentiableAt (by simp))

/-- The defining characteristic derivative is the sum of the temporal
and spatial terms in (1.1). -/
theorem source_eq (hf : SmoothOffFocus f) (hs : Solves γ μ g f)
    (ht : t ∈ regularTimes) (x v : Vel) :
    collision γ μ (f t x) (f t x) v = timeD 1 f t x v + drift f t x v := by
  have hd := (smooth_timeD hf 0 ht x v).differentiableAt (by simp)
  rw [timeD_zero] at hd
  have h₁ := (hs.classical t (Ioo_subset_Icc_self ht.1) ht.2 x v).transport.hasDerivAt
    (Icc_mem_nhds ht.1.1 ht.1.2)
  have h₂ : HasDerivAt (fun a : ℝ => x + (a - t) • v) v t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).sub_const t).smul_const v).const_add x
  have h₃ := hd.hasFDerivAt.comp_hasDerivAt_of_eq t
    ((hasDerivAt_id' t).prodMk (h₂.prodMk (hasDerivAt_const t v))) (by simp)
  have h₄ := (partial_time hd).deriv
  rw [h₁.unique h₃, drift_eq hd, timeD, iteratedDeriv_one, h₄, ← map_add]
  simp

/-- Time differentiation at a fixed point in (1.1). This applies at every
order when t is away from the focus and the slab boundaries. -/
theorem timeD_transport (hf : SmoothOffFocus f) (hs : Solves γ μ g f)
    (i : ℕ) (ht : t ∈ regularTimes) (x v : Vel) :
    iteratedDeriv i (fun a => collision γ μ (f a x) (f a x) v) t =
      timeD (i + 1) f t x v + drift (timeD i f) t x v := by
  induction i generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, timeD_zero]
    exact source_eq hf hs ht x v
  | succ i ih =>
    have he : iteratedDeriv i (fun a => collision γ μ (f a x) (f a x) v) =ᶠ[𝓝 t]
        (fun a => timeD (i + 1) f a x v + drift (timeD i f) a x v) := by
      filter_upwards [isOpen_regularTimes.mem_nhds ht] with a ha
      exact ih ha
    rw [iteratedDeriv_succ, he.deriv_eq]
    exact ((hasDerivAt_timeD hf (i + 1) ht x v).add (hasDerivAt_drift hf i ht x v)).deriv

/-- At v = 0 the characteristic identity alone suffices to remove the drift,
without any further time regularity assumption. -/
theorem timeD_transport_zero (hs : Solves γ μ g f) (i : ℕ)
    (ht : t ∈ regularTimes) (x : Vel) :
    iteratedDeriv i (fun a => collision γ μ (f a x) (f a x) 0) t =
      timeD (i + 1) f t x 0 := by
  have he : (fun a => collision γ μ (f a x) (f a x) 0) =ᶠ[𝓝 t]
      deriv (fun a => f a x 0) := by
    filter_upwards [isOpen_regularTimes.mem_nhds ht] with a ha
    have h := (hs.classical a (Ioo_subset_Icc_self ha.1) ha.2 x 0).transport
    simp only [smul_zero, add_zero] at h
    exact (h.hasDerivAt (Icc_mem_nhds ha.1.1 ha.1.2)).deriv.symm
  rw [timeD, iteratedDeriv_succ']
  exact he.iteratedDeriv_eq i

end Boltzmann.Fast
