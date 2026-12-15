module

public import BoltzmannBlowup.Fluid.GapEnergy.Spatial
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Identifying the spatial derivative graph

The source derivatives in the proof of §2.2 (`sec:regular`) are successive
line derivatives. Integration by parts in phase space identifies them
with weak H² derivatives. This proves that E and Z are exactly the graph
norms of the error and its projection on the microscopic subspace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.GapEnergy

open Energy

/-- Adjacent entries of a spatial derivative family are related by
classical line differentiation in the appropriate coordinate. -/
def Lines (u : Family) : Prop :=
  ∀ {i : Fin 3} {l : List (Fin 3)} (hl : l ∈ words 2) (hi : i :: l ∈ words 2) (z : Phase),
    HasLineDerivAt ℝ (u ⟨l,hl⟩) (u ⟨i :: l,hi⟩ z) z (axis i,0)

variable {S t A : ℝ} {e : Gas} {p q r : Series} {i : Fin 3} {l : List (Fin 3)}
  {u : Family} {φ : Phase → ℝ}

private theorem step_line (h : Step S i p q) (ht : t ∈ Icc 0 S) (z : Phase) :
    HasLineDerivAt ℝ (p t) (q t z) z (axis i,0) := by
  rcases z with ⟨x,v⟩
  have hd := h.deriv t ht x v 0
  simp only [zero_smul,add_zero] at hd
  unfold HasLineDerivAt
  simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,Prod.mk.eta] using hd

private theorem micro_line (h : Step S i p q) (ht : t ∈ Icc 0 S) (z : Phase) :
    HasLineDerivAt ℝ (micro (p t)) (micro (q t) z) z (axis i,0) := by
  rcases z with ⟨x,v⟩
  have hd := project_deriv h ht x v 0
  simp only [zero_smul,add_zero] at hd
  have hh : HasLineDerivAt ℝ (project (p t)) (project (q t) (x,v)) (x,v) (axis i,0) := by
    unfold HasLineDerivAt
    simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,Prod.mk.eta] using hd
  exact (step_line h ht (x,v)).sub hh

private theorem probe_line (hp : H2.Probe φ) (i : Fin 3) (z : Phase) :
    HasLineDerivAt ℝ φ (H2.slot [i] φ z) z (axis i,0) := by
  rcases z with ⟨x,v⟩
  have h := (((hp.spatial v).smooth.differentiable (by simp)) x).hasFDerivAt
  have hd := h.hasLineDerivAt (axis i)
  unfold HasLineDerivAt at *
  simpa only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,Prod.mk.eta,H2.slot,Regular.xDeriv] using hd

/-- Classical line derivatives are valid weak derivatives in the
velocity-valued spatial Sobolev space. -/
theorem Lines.weak (h : Lines u) (hu : Valid u) : H2.WeakData hu.graph := by
  intro i l hl hi ψ hp
  let j : H2.Index := ⟨l,hl⟩
  let k : H2.Index := ⟨i :: l,hi⟩
  have hi₁ := (hu k).memLp.integrable_mul hp.mem
  have hi₂ := (hu j).memLp.integrable_mul (hp.coord i).mem
  have hi₃ := (hu j).memLp.integrable_mul hp.mem
  have he : (∫ z, u j z * H2.slot [i] ψ z ∂phaseVolume) =
      -(∫ z, u k z * ψ z ∂phaseVolume) :=
    integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := u j) (f' := u k) (g := ψ) (g' := H2.slot [i] ψ) (v := (axis i,0))
      hi₁ hi₂ hi₃ (fun z _ => h hl hi z) (fun z _ => probe_line hp i z)
  refine Eq.trans (integral_congr_ae ?_) (he.trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · exact (hu.graph_ae j).mono fun z hz => congrArg (· * H2.slot [i] ψ z) hz
  · exact (hu.graph_ae k).mono fun z hz => congrArg (· * ψ z) hz.symm

/-- Every such family belongs to the H² graph closure. -/
theorem Lines.represents (h : Lines u) (hu : Valid u) :
    H2.Represents (u H2.base) hu.graph :=
  H2.represents_iff.mpr ⟨(hu H2.base).meas,hu.graph_ae H2.base,h.weak hu⟩

/-- The full spatial derivatives of a controlled function form its graph. -/
theorem derivatives_represents (he : Controlled S e A) (ht : t ∈ Icc 0 S) :
    H2.Represents (jet [] e t) (derivatives_valid he ht).graph := by
  refine Lines.represents ?_ (derivatives_valid he ht)
  intro i l hl hi z
  exact step_line (he.step (show l.length < 6 from
    (mem_words.mp hl).trans_lt (by decide)) i) ht z

/-- The microscopic parts of the full spatial derivatives are precisely
the weak derivatives of the microscopic part of the original function. -/
theorem micro_represents (he : Controlled S e A) (ht : t ∈ Icc 0 S) :
    H2.Represents (micro (jet [] e t)) (derivatives_valid he ht).microscopic.graph := by
  refine Lines.represents ?_ (derivatives_valid he ht).microscopic
  intro i l hl hi z
  exact micro_line (he.step (show l.length < 6 from
    (mem_words.mp hl).trans_lt (by decide)) i) ht z

/-- Identification of the two scalar quantities in the differential estimate. -/
theorem norms (he : Controlled S e A) (ht : t ∈ Icc 0 S) :
    ∃ U V : H2.Data, H2.Represents (jet [] e t) U ∧
      H2.Represents (micro (jet [] e t)) V ∧ ‖U‖ = E e t ∧ ‖V‖ = Z e t :=
  ⟨_,_,derivatives_represents he ht,micro_represents he ht,
    (derivatives_valid he ht).graph_norm,(derivatives_valid he ht).microscopic.graph_norm⟩

/-- A derivative obtained by chained differentiation is unique on each
time slice, even if there are different choices of intermediate fields. -/
theorem chain_unique (h : Chain S l p q) (k : Chain S l p r) (ht : t ∈ Icc 0 S) :
    q t = r t := by
  induction l generalizing q r with
  | nil => rw [h.1,k.1]
  | cons i l ih =>
    obtain ⟨a,ha,hq⟩ := h
    obtain ⟨b,hb,hr⟩ := k
    have he := ih ha hb
    funext z
    have hd := step_line hq ht z
    rw [he] at hd
    exact hd.unique (step_line hr ht z)

/-- A family of chain outputs over a common source is exactly the
corresponding weak derivative graph. -/
theorem chain_represents {w : H2.Index → Series} (h : ∀ j, Chain S j.val p (w j))
    (ht : t ∈ Icc 0 S) (hw : Valid (fun j => w j t)) :
    H2.Represents (p t) hw.graph := by
  have hz : w H2.base = p := (h H2.base).1
  have he : Lines (fun j => w j t) := by
    intro i l hl hi z
    obtain ⟨a,ha,hq⟩ := h ⟨_,hi⟩
    have hd := step_line hq ht z
    rw [chain_unique ha (h ⟨l,hl⟩) ht] at hd
    exact hd
  exact hz ▸ he.represents hw

end BoltzmannBlowup.Fluid.GapEnergy
