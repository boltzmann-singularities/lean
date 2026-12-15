module

public import BoltzmannBlowup.Fluid.Regular.Gamma

/-!
# The equation along free trajectories

In `sec:regular`, write the full density as the product of the square
root Maxwellian and a bounded function of time and the initial phase
point. The quadratic source of that function is `source`. Truncating its
inputs to a fixed positive range gives a globally Lipschitz equation.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Fluid.Regular

/-- Scalar field parametrised by time and initial phase point. -/
abbrev Material := ℝ → Phase → ℝ

/-- Values on the velocity fibre through the current point of a free trajectory. -/
def fibre (ε t : ℝ) (F : Phase → ℝ) (z : Phase) (u : Vel) : ℝ :=
  F (freeX ε (-t) (freeX ε t z.1 z.2) u, u)

/-- Right hand side of the equation for the full density divided by the
square root Maxwellian, in free transport coordinates. -/
def source (ε t : ℝ) (F : Phase → ℝ) (z : Phase) : ℝ :=
  ε⁻¹ ^ 2 * Γ (fibre ε t F z) (fibre ε t F z) z.2

/-- Projection to the nonnegative interval with upper endpoint B. -/
def clip (B r : ℝ) : ℝ := min (max r 0) B

/-- Bound on the source after truncation. -/
def sourceCeiling (ε B : ℝ) := ε⁻¹ ^ 2 * (2*B*B*partnerMass)

/-- Lipschitz constant for the source on a bounded ball. -/
def sourceLip (ε B : ℝ) := ε⁻¹ ^ 2 * (4*B*partnerMass)

variable {ε t B D : ℝ} {F G : Phase → ℝ}

/-- Nonnegativity of the source Lipschitz constant. -/
theorem sourceLip_nonneg (ε : ℝ) (hB : 0 ≤ B) : 0 ≤ sourceLip ε B := by
  have := partnerMass_nonneg
  unfold sourceLip
  positivity

/-- The truncated function takes values in the prescribed interval. -/
theorem clip_mem (hB : 0 ≤ B) (r : ℝ) : clip B r ∈ Icc 0 B :=
  ⟨le_min (le_max_right ..) hB,min_le_right ..⟩

/-- Upper bound on the absolute value of the truncation. -/
theorem clip_abs (hB : 0 ≤ B) (r : ℝ) : |clip B r| ≤ B :=
  (abs_of_nonneg (clip_mem hB r).1).trans_le (clip_mem hB r).2

/-- Projection is nonexpansive. -/
theorem clip_change (B r s : ℝ) : |clip B r - clip B s| ≤ |r-s| := by
  unfold clip
  refine (abs_min_sub_min_le_max ..).trans (max_le (abs_max_sub_max_le_abs ..) ?_)
  simpa only [sub_self,abs_zero] using abs_nonneg (r-s)

/-- No change inside the selected interval. -/
theorem clip_eq {r : ℝ} (hr : r ∈ Icc 0 B) : clip B r = r := by
  rw [clip,max_eq_left hr.1,min_eq_left hr.2]

/-- Pullback of a point on a free line. -/
theorem freeX_undo (ε t : ℝ) (y v : Vel) :
    freeX ε (-t) (freeX ε t y v) v = y := by
  rw [freeX,freeX,neg_div,neg_smul,add_neg_cancel_right]

/-- Evaluation of a phase field on its original characteristic. -/
theorem fibre_self (ε t : ℝ) (F : Phase → ℝ) (z : Phase) :
    fibre ε t F z z.2 = F z := by
  rw [fibre,freeX_undo]

/-- A continuous phase function gives continuous velocity slices. -/
theorem continuous_fibre (hF : Continuous F) (ε t : ℝ) (z : Phase) :
    Continuous (fibre ε t F z) := by
  unfold fibre freeX
  fun_prop

/-- Absolute bound on the source in the uniform norm. -/
theorem source_bound (hF : ∀ z, |F z| ≤ B) (ε t : ℝ) (z : Phase) :
    |source ε t F z| ≤ sourceCeiling ε B := by
  rw [source,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (gamma_bound (fun v => hF _) (fun v => hF _) _) (sq_nonneg _)

/-- Local Lipschitz bound, uniform in the transport shear. -/
theorem source_change (hc : Continuous F) (hd : Continuous G)
    (hF : ∀ z, |F z| ≤ B) (hG : ∀ z, |G z| ≤ B) (h : ∀ z, |F z - G z| ≤ D)
    (ε t : ℝ) (z : Phase) : |source ε t F z - source ε t G z| ≤ sourceLip ε B * D := by
  rw [source,source,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),sourceLip,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (gamma_self_change (continuous_fibre hc ε t z) (continuous_fibre hd ε t z)
      (fun _ => hF _) (fun _ => hG _) (fun _ => h _) _) (sq_nonneg _)

/-- Linear lower bound coming from the loss term. -/
theorem source_lower (hc : Continuous F) (hf : ∀ z, F z ∈ Icc 0 B)
    (ε t : ℝ) (z : Phase) :
    -(ε⁻¹ ^ 2 * (B*partnerMass)) * F z ≤ source ε t F z := by
  have h := mul_le_mul_of_nonneg_left
    (gamma_self_lower (continuous_fibre hc ε t z) (fun _ => hf _) z.2) (sq_nonneg (ε⁻¹))
  rw [fibre_self] at h
  exact (show _ = _ by ring).trans_le h

/-- Joint continuity of the characteristic source, including at the
time endpoints of a compact interval. -/
theorem continuousOn_source {α : Type*} [TopologicalSpace α] [FirstCountableTopology α]
    {S : Set α} {H : α → Phase → ℝ} {u : α → ℝ} {Z : α → Phase} (ε : ℝ)
    (hc : ContinuousOn (Function.uncurry H) (S ×ˢ univ))
    (hu : ContinuousOn u S) (hz : ContinuousOn Z S) (hb : ∀ x ∈ S, ∀ z, |H x z| ≤ B) :
    ContinuousOn (fun x => source ε (u x) (H x) (Z x)) S := by
  refine continuousOn_const.mul (continuousOn_gamma_self
    (F := fun x => fibre ε (u x) (H x) (Z x)) ?_ hz.snd (fun x hx _ => hb x hx _))
  let W : Set (α × Vel) := S ×ˢ univ
  have ht : ContinuousOn (fun p : α × Vel => u p.1) W :=
    hu.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  have hZ : ContinuousOn (fun p : α × Vel => Z p.1) W :=
    hz.comp continuous_fst.continuousOn (fun _ hx => hx.1)
  exact hc.comp (s := W)
    (f := fun p => (p.1,freeX ε (-u p.1) (freeX ε (u p.1) (Z p.1).1 (Z p.1).2) p.2,p.2))
    (continuous_fst.continuousOn.prodMk (((hZ.fst.add ((ht.div_const ε).smul hZ.snd)).add
      ((ht.neg.div_const ε).smul continuous_snd.continuousOn)).prodMk continuous_snd.continuousOn))
    (fun _ hx => ⟨hx.1, mem_univ _⟩)

/-- A time slice is continuous if the material field is jointly continuous. -/
theorem continuous_slice {T : ℝ} {H : Material}
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ)) (ht : t ∈ Icc 0 T) :
    Continuous (H t) :=
  hc.comp_continuous (f := fun z => (t,z)) (by fun_prop) (fun _ => ⟨ht,mem_univ _⟩)

/-- Specialisation to a fixed initial phase point. -/
theorem continuousOn_source_time {T : ℝ} {H : Material} (ε : ℝ) (z : Phase)
    (hc : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ univ))
    (hb : ∀ s ∈ Icc 0 T, ∀ w, |H s w| ≤ B) :
    ContinuousOn (fun s => source ε s (H s) z) (Icc 0 T) :=
  continuousOn_source ε hc continuousOn_id continuousOn_const hb

end BoltzmannBlowup.Fluid.Regular
