module

public import BoltzmannBlowup.Fluid.Regular.BoundedDifferences
public import BoltzmannBlowup.Fluid.Regular.Shear

/-!
# Finite difference estimates in physical coordinates

For `sec:regular`, transfer the difference bounds from free transport
coordinates to the physical density and the scaled fluctuation. A large
increment can be removed at the cost of two lower differences, so the
transport shear need not preserve the unit ball of increments.
-/

@[expose] public section
noncomputable section

open Set
open BoltzmannBlowup.Regular (diff diff_const_mul diff_sub)

namespace BoltzmannBlowup.Fluid.Regular

variable {ι : Type*} {ε S : ℝ} {F G : ι → Material}

/-- Stability of phase difference estimates under multiplication by a constant. -/
theorem SmoothBounds.const_mul (hf : SmoothBounds S F) (a : ℝ) :
    SmoothBounds S (fun i t z => a * F i t z) := by
  refine ⟨fun i => continuousOn_const.mul (hf.cont i),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.estimates n
  refine ⟨|a| * A,by positivity,fun i t ht l hl hn z => ?_⟩
  rw [diff_const_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha i t ht l hl hn z) (abs_nonneg _)

/-- Stability under subtraction. -/
theorem SmoothBounds.sub (hf : SmoothBounds S F) (hg : SmoothBounds S G) :
    SmoothBounds S (fun i t z => F i t z - G i t z) := by
  refine ⟨fun i => (hf.cont i).sub (hg.cont i),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.estimates n
  obtain ⟨B,hB,hb⟩ := hg.estimates n
  refine ⟨A+B,by positivity,fun i t ht l hl hn z => ?_⟩
  rw [diff_sub,add_mul]
  exact (abs_sub _ _).trans (add_le_add (ha i t ht l hl hn z) (hb i t ht l hl hn z))

/-- Stability under pointwise multiplication. -/
theorem SmoothBounds.mul (hf : SmoothBounds S F) (hg : SmoothBounds S G) :
    SmoothBounds S (fun i t z => F i t z * G i t z) := by
  refine ⟨fun i => (hf.cont i).mul (hg.cont i),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.through n
  obtain ⟨B,hB,hb⟩ := hg.through n
  refine ⟨2^n * (A*B),by positivity,fun i t ht l hl hn z => ?_⟩
  subst n
  exact diff_product_uniform hA hl (fun m hm hm' => ha _ hm' i t ht m hm rfl)
    (fun m hm hm' => hb _ hm' i t ht m hm rfl) z

private theorem diff_middle (f : Phase → ℝ) (h : Phase) (a b : List Phase) (z : Phase) :
    diff f (a ++ h :: b) z = diff f (a ++ b) (z+h) - diff f (a ++ b) z := by
  induction a generalizing z with
  | nil => rfl
  | cons v a ih =>
    simp only [List.cons_append,diff,ih,add_right_comm z v h]
    ring

private theorem steps_middle {h : Phase} (hh : 1 ≤ ‖h‖) (a b : List Phase) :
    steps (a ++ b) ≤ steps (a ++ h :: b) := by
  simp only [steps,List.map_append,List.prod_append,List.map_cons,List.prod_cons]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (steps_nonneg b) hh) (steps_nonneg a)

/-- The difference bound extends to increments of arbitrary size. -/
theorem SmoothBounds.unrestricted (hf : SmoothBounds S F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i t, t ∈ Icc 0 S → ∀ l : List Phase,
      l.length = n → ∀ z, |diff (F i t) l z| ≤ C * steps l := by
  induction n with
  | zero =>
    obtain ⟨A,hA,ha⟩ := hf.estimates 0
    refine ⟨A,hA,fun i t ht l hn => ha i t ht l ?_ hn⟩
    simp [Short,BoltzmannBlowup.Regular.Small,List.eq_nil_of_length_eq_zero hn]
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := hf.estimates (n+1)
    obtain ⟨B,hB,hb⟩ := ih
    refine ⟨A+2*B,by positivity,fun i t ht l hn z => ?_⟩
    by_cases hl : Short l
    · exact (ha i t ht l hl hn z).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (steps_nonneg _))
    unfold Short BoltzmannBlowup.Regular.Small at hl
    push Not at hl
    obtain ⟨v,hv,hv'⟩ := hl
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hv
    have hr : (a ++ b).length = n := by
      simp only [List.length_append,List.length_cons] at hn ⊢
      omega
    rw [diff_middle]
    refine (abs_sub _ _).trans ((add_le_add (hb i t ht _ hr _) (hb i t ht _ hr _)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left hA) (steps_middle hv'.le a b)
      (steps_nonneg _) (by positivity)

/-- The backward shear acts linearly on increments. -/
theorem back_add (ε t : ℝ) (z w : Phase) :
    back ε t (z+w) = back ε t z + back ε t w := by
  ext1
  · simp only [back,freeX,Prod.fst_add,Prod.snd_add,smul_add]
    abel
  · rfl

private theorem diff_back (ε t : ℝ) (f : Phase → ℝ) (l : List Phase) (z : Phase) :
    diff (fun y => f (back ε t y)) l z = diff f (l.map (back ε t)) (back ε t z) := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih => rw [List.map_cons,diff,diff,ih,ih,back_add]

private theorem steps_back {t : ℝ} (hε : 0 < ε) (ht : t ∈ Icc 0 S) (l : List Phase) :
    steps (l.map (back ε t)) ≤ shearBound ε S ^ l.length * steps l := by
  have := shearBound_pos hε (ht.1.trans ht.2)
  induction l with
  | nil => simp [steps]
  | cons h l ih =>
    rw [List.map_cons,List.length_cons,pow_succ]
    change ‖back ε t h‖ * steps (l.map (back ε t)) ≤ _ * (‖h‖ * steps l)
    refine (mul_le_mul (back_norm hε ht h) ih (steps_nonneg _) (by positivity)).trans_eq ?_
    ring

/-- The phase difference class is stable under the inverse transport shear. -/
theorem SmoothBounds.shear (hf : SmoothBounds S F) (hε : 0 < ε) (hS : 0 ≤ S) :
    SmoothBounds S (fun i t z => F i t (back ε t z)) := by
  refine ⟨fun i => (hf.cont i).comp
      (f := fun p : ℝ × Phase => (p.1, back ε p.1 p.2))
      (by unfold back freeX; fun_prop) (fun _ hp => ⟨hp.1,mem_univ _⟩),fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := hf.unrestricted n
  have := shearBound_pos hε hS
  refine ⟨A * shearBound ε S ^ n,by positivity,fun i t ht l _ hn z => ?_⟩
  subst n
  rw [diff_back,mul_assoc]
  exact (ha i t ht _ (List.length_map ..) _).trans
    (mul_le_mul_of_nonneg_left (steps_back hε ht l) hA)

/-- The phase difference bounds for the equilibrium field. -/
theorem equilibrium_diffs (ι : Type*) (S : ℝ) :
    SmoothBounds S (fun _ : ι => fun _ => equilibrium) := by
  refine ⟨fun _ => (equilibrium_smooth.continuous.comp continuous_snd).continuousOn,fun n => ?_⟩
  obtain ⟨A,hA,ha⟩ := equilibrium_difference n
  refine ⟨A,hA,fun _ _ _ l hl hn z => ?_⟩
  have h := ha l hl hn.le z 0 (by simp)
  rw [add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hA (tail_le_one _)) (steps_nonneg l))

end BoltzmannBlowup.Fluid.Regular
