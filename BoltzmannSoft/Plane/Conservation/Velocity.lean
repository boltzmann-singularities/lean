module

public import BoltzmannSoft.Plane.Conservation.Law
public import BoltzmannSoft.Plane.Mild.Characteristic

/-!
# Conservation of mass, momentum and kinetic energy

In the planar version of §2.2, the nonnegative collision identity
extends to signed velocity tests by adding a multiple of the conserved
weight `V²`. Taking each momentum coordinate in turn avoids any
assumption about a vector-valued collision integral in (1.1), `eq:be`.
This extends the argument to the dimension-two remark.

Main declarations `IsMildFixedPoint.conserve_velocity`, `IsMildFixedPoint.conserved_global` and
`IsMildFixedPoint.conservativeMildOn_global`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannSoft.Plane

variable {k : Kernel} {d t C : ℝ} {f : Gas}

private theorem nonnegative_velocity_test (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (hT : inTime k t)
    {W : Vel → ℝ} (hm : Measurable W) (hn : ∀ v, 0 ≤ W v)
    (hb : ∀ v, W v ≤ C * bracket v ^ 2) (hC : 0 ≤ C)
    (hInv : ∀ v w σ : Vel, ‖σ‖ = 1 →
      W (postV v w σ) + W (postW v w σ) = W v + W w) :
    ConservesMoment k d f t W ∧
    Integrable (fun z : Vel × Vel => W z.2 * datum k d z.1 z.2) (volume.prod volume) := by
  have hw : TransportInvariant (fun _ _ v => W v) :=
    ⟨hm.comp (measurable_snd.comp measurable_snd), fun _ _ => hn, fun _ _ _ => rfl,
      fun _ _ => hInv⟩
  have hu (x v : Vel) : W v ≤ C * momentWeight 0 x v :=
    (hb v).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC)
  exact ⟨hf.conserve_invariant hd hs ht hT hw hu, hw.datum_integrable k hd hu⟩

/-- Signed collision invariants with quadratic growth have constant
moments for all times in the interval. -/
theorem IsMildFixedPoint.conserve_velocity (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (hT : inTime k t)
    {W : Vel → ℝ} (hm : Measurable W)
    (hb : ∀ v, |W v| ≤ C * bracket v ^ 2) (hC : 0 ≤ C)
    (hInv : ∀ v w σ : Vel, ‖σ‖ = 1 →
      W (postV v w σ) + W (postW v w σ) = W v + W w) :
    ConservesMoment k d f t W := by
  let V := fun v : Vel => C * bracket v ^ 2
  have hV : Measurable V := by unfold V bracket; fun_prop
  have hVi (v w σ : Vel) (hσ : ‖σ‖ = 1) :
      V (postV v w σ) + V (postW v w σ) = V v + V w := by
    simp only [V, ← mul_add, bracket_sq]
    congr 1
    linarith only [collision_energy v w σ hσ]
  obtain ⟨⟨hi,he⟩,hi₀⟩ := nonnegative_velocity_test hf hd hs ht hT hV
    (fun _ => mul_nonneg hC (sq_nonneg _)) (fun _ => le_rfl) hC hVi
  have hpos (v : Vel) : 0 ≤ W v + V v := by
    have h := (abs_le.mp (hb v)).1
    unfold V
    linarith only [h]
  have hle (v : Vel) : W v + V v ≤ 2 * C * bracket v ^ 2 := by
    have h := (abs_le.mp (hb v)).2
    unfold V
    linarith only [h]
  have hWi (v w σ : Vel) (hσ : ‖σ‖ = 1) :
      W (postV v w σ) + V (postV v w σ) + (W (postW v w σ) + V (postW v w σ)) =
        W v + V v + (W w + V w) := by
    linarith only [hInv v w σ hσ, hVi v w σ hσ]
  obtain ⟨⟨hj,hf'⟩,hj₀⟩ := nonnegative_velocity_test hf hd hs ht hT
    (W := fun v => W v + V v) (hm.add hV) hpos hle (by positivity) hWi
  constructor
  · simpa only [add_mul, add_sub_cancel_right] using hj.sub' hi
  · have heq := congrArg₂ (· - ·) hf' he
    rw [← integral_sub hj hi, ← integral_sub hj₀ hi₀] at heq
    simpa only [add_mul, add_sub_cancel_right] using heq

/-- The fixed point conserves mass, both momentum components and
kinetic energy at every time in the interval. -/
theorem IsMildFixedPoint.conserved_global (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : 0 ≤ t) (hT : inTime k t) :
    Conserved k d f t := by
  refine ⟨hf.conserve_velocity hd hs ht hT (C := 1) measurable_const ?_ zero_le_one
    (fun _ _ _ _ => rfl), ?_, hf.conserve_velocity hd hs ht hT (C := 1) (by fun_prop)
      ?_ zero_le_one collision_energy⟩
  · intro v
    rw [abs_one, one_mul, bracket_sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro i
    refine hf.conserve_velocity hd hs ht hT (C := 1) (PiLp.continuous_apply 2 _ i).measurable
      ?_ zero_le_one ?_
    · intro v
      rw [one_mul, bracket_sq, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le v i).trans (by nlinarith only [sq_nonneg (‖v‖ - 1 / 2)])
    · intro v w σ _
      exact congrArg (fun u : Vel => u i) (collision_momentum v w σ)
  · intro v
    rw [abs_of_nonneg (sq_nonneg _), one_mul, bracket_sq]
    exact le_add_of_nonneg_left zero_le_one

/-- Conservation on the compact interval containing the focus. -/
theorem IsMildFixedPoint.conserved (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) (ht : t ∈ Icc (0 : ℝ) 2) :
    Conserved k d f t :=
  hf.conserved_global hd hs ht.1 ((inTime_two k).mono ht.2)

/-- The same solution satisfies the conservative mild definition of §1.2
on every admissible finite interval starting at zero. -/
theorem IsMildFixedPoint.conservativeMildOn_global (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) {T : ℝ} (hT : inTime k T) :
    ConservativeMildOn k d T f :=
  ⟨hf.1.1, fun s _ => hf.1.nonneg s,
    fun _ ht => hf.conserved_global hd hs ht.1 (hT.mono ht.2),
    ae_of_all _ (fun z => hf.characteristic_global T z hT)⟩

/-- Restriction to an interval ending no later than time two. -/
theorem IsMildFixedPoint.conservativeMildOn (hf : IsMildFixedPoint k d f)
    (hd : 0 < d) (hs : d ≤ SmallData.threshold k) {T : ℝ} (hT : T ≤ 2) :
    ConservativeMildOn k d T f :=
  hf.conservativeMildOn_global hd hs ((inTime_two k).mono hT)

end BoltzmannSoft.Plane
