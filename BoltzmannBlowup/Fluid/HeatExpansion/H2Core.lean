module

public import BoltzmannBlowup.Fluid.HeatExpansion.H2Scalar
public import BoltzmannBlowup.Fluid.Energy.ChainCollision

/-!
# A tensor core for spatial H² with values in velocity L²

Use finite sums of smooth compactly supported spatial factors times
bounded continuous velocity factors of finite energy. This core for
§2 (`sec:regular`, `eq:approx`) is closed under spatial derivatives
and the collision operation. `Core.derivative` and `Core.square`
supply the differentiated representatives and their integrability.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal
open scoped ContDiff RealInnerProductSpace

namespace BoltzmannBlowup.Fluid.H2

open Energy Pressure BoltzmannBlowup.Fluid.Regular

/-- A bounded continuous representative in velocity L². -/
structure Mode (q : Vel → ℝ) : Prop where
  /-- Continuity in velocity. -/
  continuous : Continuous q
  /-- Velocity L² integrability. -/
  mem : MemLp q 2 volume
  /-- A uniform bound. -/
  bounded : ∃ K : ℝ, ∀ v, |q v| ≤ K

namespace Mode

variable {p q : Vel → ℝ}

/-- Sum of two admissible velocity factors. -/
theorem add (hp : Mode p) (hq : Mode q) : Mode (p + q) := by
  obtain ⟨A,ha⟩ := hp.bounded
  obtain ⟨B,hb⟩ := hq.bounded
  exact ⟨hp.continuous.add hq.continuous,hp.mem.add hq.mem,A+B,
    fun v => (abs_add_le _ _).trans (add_le_add (ha v) (hb v))⟩

/-- Constant multiple of a velocity factor. -/
theorem scale (hp : Mode p) (c : ℝ) : Mode (fun v => c * p v) := by
  obtain ⟨A,ha⟩ := hp.bounded
  refine ⟨hp.continuous.const_mul _,hp.mem.const_mul _,|c| * A,fun v => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ha v) (abs_nonneg _)

/-- Square bound for a velocity mode. -/
theorem square (hp : Mode p) : SquareBound volume p (∫ v, p v ^ 2) :=
  SquareBound.of_int hp.continuous.measurable hp.mem.integrable_sq

private theorem strip (hp : Mode p) : Strip 0 (fun _ z => p z.2) := by
  obtain ⟨A,ha⟩ := hp.bounded
  exact ⟨(hp.continuous.comp continuous_snd.snd).continuousOn,A,
    (abs_nonneg _).trans (ha 0),fun _ _ z => ha z.2⟩

/-- Modes remain admissible after collision. -/
theorem gamma (hp : Mode p) (hq : Mode q) : Mode (Γ p q) := by
  have hs := hp.strip.collide hq.strip
  have ht : (0:ℝ) ∈ Icc 0 0 := ⟨le_rfl,le_rfl⟩
  obtain ⟨A,_,ha⟩ := hs.bound
  exact ⟨hs.velocity ht 0,(hp.square.gamma hq.square).memLp,A,fun v => ha 0 ht (0,v)⟩

/-- The collision integral converges absolutely at each tested velocity. -/
theorem integrable (hp : Mode p) (hq : Mode q) (v : Vel) :
    Integrable (gammaTerm p q v) collisionMeasure := by
  obtain ⟨_,ha⟩ := hp.bounded
  obtain ⟨_,hb⟩ := hq.bounded
  exact integrable_gammaTerm hp.continuous hq.continuous ha hb v

end Mode

/-- Finite sums of smooth spatial tests times velocity modes. -/
inductive Core : (Phase → ℝ) → Prop
  | tensor {u q : Vel → ℝ} (hu : Test u) (hq : Mode q) :
      Core (fun z => u z.1 * q z.2)
  | add {f g : Phase → ℝ} (hf : Core f) (hg : Core g) : Core (f + g)

/-- Spatial derivative of a representative on phase space. -/
def slot (l : List Idx) (f : Phase → ℝ) (z : Phase) :=
  xDeriv l (fun y => f (y,z.2)) z.1

/-- The squared H² norm on the tensor core. -/
def coreSq (f : Phase → ℝ) := ∑ l ∈ words 2, ∫ z, slot l f z ^ 2 ∂phaseVolume

/-- Nonnegativity of the squared H² norm. -/
theorem coreSq_nonneg (f : Phase → ℝ) : 0 ≤ coreSq f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

namespace Core

variable {f g : Phase → ℝ}

/-- The core is closed under scalar multiplication. -/
theorem scale (hf : Core f) (c : ℝ) : Core (fun z => c * f z) := by
  induction hf with
  | @tensor u q hu hq =>
    exact (show (fun z : Phase => u z.1 * (c * q z.2)) = (fun z => c * (u z.1 * q z.2))
      from funext fun _ => mul_left_comm _ _ _) ▸ tensor hu (hq.scale c)
  | add _ _ h₁ h₂ =>
    simpa only [Pi.add_apply,mul_add,Pi.add_def] using h₁.add h₂

/-- Differences of core elements. -/
theorem sub (hf : Core f) (hg : Core g) : Core (f - g) := by
  simpa only [neg_one_mul,sub_eq_add_neg,Pi.neg_def] using hf.add (hg.scale (-1))

/-- Core elements are continuous on phase space. -/
theorem continuous (hf : Core f) : Continuous f := by
  induction hf with
  | tensor hu hq =>
    exact (hu.smooth.continuous.comp continuous_fst).mul (hq.continuous.comp continuous_snd)
  | add _ _ h₁ h₂ => exact h₁.add h₂

/-- At every position one has an admissible mode. -/
theorem velocity (hf : Core f) (x : Vel) : Mode (atX f x) := by
  induction hf with
  | @tensor u q _ hq => exact hq.scale (u x)
  | add _ _ h₁ h₂ => exact h₁.add h₂

/-- Each spatial slice is smooth and compactly supported. -/
theorem spatial (hf : Core f) (v : Vel) : Test (fun x => f (x,v)) := by
  induction hf with
  | @tensor u q hu _ =>
    change Test (fun x => u x * q v)
    exact ⟨hu.smooth.mul contDiff_const,hu.compact.mul_right⟩
  | add _ _ h₁ h₂ => exact ⟨h₁.smooth.add h₂.smooth,h₁.compact.add h₂.compact⟩

/-- Coordinate derivatives commute with addition on the core. -/
theorem slot_add (hf : Core f) (hg : Core g) (l : List Idx) :
    slot l (f + g) = slot l f + slot l g :=
  funext fun z => congrFun (Expansion.coordinate_add
    (hf.spatial z.2).smooth (hg.spatial z.2).smooth l) z.1

/-- Differentiate the spatial factor of a tensor. -/
theorem slot_tensor {u : Vel → ℝ} (hu : Test u) (q : Vel → ℝ) (l : List Idx) :
    slot l (fun z => u z.1 * q z.2) = fun z => xDeriv l u z.1 * q z.2 := by
  funext z
  unfold slot
  simp_rw [mul_comm _ (q z.2)]
  exact congrFun (Expansion.coordinate_scale hu.smooth l _) z.1

/-- Closure under all spatial coordinate derivatives. -/
theorem derivative (hf : Core f) (l : List Idx) : Core (slot l f) := by
  induction hf with
  | tensor hu hq =>
    rw [slot_tensor hu]
    exact tensor (test_jet hu l) hq
  | add hf hg h₁ h₂ =>
    rw [hf.slot_add hg]
    exact h₁.add h₂

/-- Square integrability of a core element. -/
theorem mem (hf : Core f) : MemLp f 2 phaseVolume := by
  induction hf with
  | tensor hu hq => exact Spectral.tensor_memLp (test_mem hu) hq.mem
  | add _ _ h₁ h₂ => exact h₁.add h₂

/-- Square bound for every spatial derivative. -/
theorem square (hf : Core f) (l : List Idx) :
    SquareBound phaseVolume (slot l f) (∫ z, slot l f z ^ 2 ∂phaseVolume) :=
  SquareBound.of_int (hf.derivative l).continuous.measurable (hf.derivative l).mem.integrable_sq

end Core

end BoltzmannBlowup.Fluid.H2
