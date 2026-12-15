module

public import BoltzmannBlowup.Regularity.Data
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mixed finite differences and products

In the proof of `eq:product` (2.7) the difference operators commute with
the collision integral in relative coordinates. The finite-difference
Leibniz estimate `diff_pair_le` bounds all terms at once, keeping track of
which factor is translated. In a term with all differences on one factor
that factor is never translated.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Regular

/-- The step sizes under consideration are at most one. -/
def Small (l : List Phase) : Prop := ∀ h ∈ l, ‖h‖ ≤ 1

/-- Remove the first step. -/
theorem Small.tail {h : Phase} {l : List Phase} (hl : Small (h :: l)) :
    Small l := fun u hu => hl u (List.mem_cons_of_mem _ hu)

/-- The bound on the first step. -/
theorem Small.head {h : Phase} {l : List Phase} (hl : Small (h :: l)) :
    ‖h‖ ≤ 1 := hl _ (List.mem_cons_self ..)

/-- Add a new step. -/
theorem Small.cons {h : Phase} {l : List Phase} (hl : Small l) (hh : ‖h‖ ≤ 1) :
    Small (h :: l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact hh
  · exact hl u hu

/-- Differences commute with simultaneous translation of the phase point. -/
theorem diff_shift (F : Phase → ℝ) (l : List Phase) (z a : Phase) :
    diff (fun w => F (w + a)) l z = diff F l (z + a) := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih => rw [diff, diff, ih, ih, add_right_comm z h a]

/-- Additivity of mixed differences. -/
theorem diff_add (F G : Phase → ℝ) (l : List Phase) (z : Phase) :
    diff (fun w => F w + G w) l z = diff F l z + diff G l z := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih => rw [diff, diff, diff, ih, ih]; ring

/-- Differences of a difference. -/
theorem diff_sub (F G : Phase → ℝ) (l : List Phase) (z : Phase) :
    diff (fun w => F w - G w) l z = diff F l z - diff G l z := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih => rw [diff, diff, diff, ih, ih]; ring

/-- The weight of the collision kernel is unchanged by phase differences. -/
theorem diff_const_mul (A : ℝ) (F : Phase → ℝ) (l : List Phase) (z : Phase) :
    diff (fun w => A * F w) l z = A * diff F l z := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih => rw [diff, diff, ih, ih, mul_sub]

/-- Applying the new increment first or last has the same effect. -/
theorem diff_cons (F : Phase → ℝ) (h : Phase) (l : List Phase) (z : Phase) :
    diff (fun w => F (w + h) - F w) l z = diff F (h :: l) z := by
  rw [diff_sub, diff_shift, diff]

/-- Mixed differences preserve integrability in a separate variable. -/
theorem integrable_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Phase → ℝ} (hi : ∀ z, Integrable (fun p => F p z) μ)
    (l : List Phase) (z : Phase) :
    Integrable (fun p => diff (F p) l z) μ := by
  induction l generalizing z with
  | nil => exact hi z
  | cons h l ih => exact (ih (z+h)).sub (ih z)

/-- Mixed differences pass through absolutely convergent integrals. -/
theorem diff_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → Phase → ℝ} (hi : ∀ z, Integrable (fun p => F p z) μ)
    (l : List Phase) (z : Phase) :
    diff (fun w => ∫ p, F p w ∂μ) l z = ∫ p, diff (F p) l z ∂μ := by
  induction l generalizing z with
  | nil => rfl
  | cons h l ih =>
    rw [diff, ih, ih, ← integral_sub (integrable_diff hi l _) (integrable_diff hi l _)]
    rfl

/-- A preliminary bound that does not use cancellation at small increments. -/
theorem diff_gross (F : Phase → ℝ) (l : List Phase) (hl : Small l) (z : Phase)
    {M : ℝ} (h : ∀ a : Phase, ‖a‖ ≤ (l.length : ℝ) → |F (z+a)| ≤ M) :
    |diff F l z| ≤ 2 ^ l.length * M := by
  induction l generalizing z with
  | nil => simpa only [diff, List.length_nil, pow_zero, one_mul, add_zero] using h 0 (by simp)
  | cons a l ih =>
    have h₁ : |diff F l (z+a)| ≤ 2 ^ l.length * M := by
      refine ih hl.tail (z+a) (fun b hb => ?_)
      rw [add_assoc]
      apply h
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm (l.length : ℝ)]
      exact (norm_add_le a b).trans (add_le_add hl.head hb)
    have h₂ : |diff F l z| ≤ 2 ^ l.length * M :=
      ih hl.tail z (fun b hb => h b (hb.trans (by simp)))
    rw [diff, List.length_cons, pow_succ]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Product rule with all translations made explicit. The bound `M` is a
common bound for the absolute value of a term after distributing the
increments between the two factors. -/
theorem diff_pair_le (F G : Phase → ℝ) (l : List Phase) (hl : Small l)
    (z : Phase) {M : ℝ}
    (h : ∀ a b : List Phase, Small a → Small b → a.length + b.length = l.length →
      (a.map norm).prod * (b.map norm).prod = (l.map norm).prod →
      ∀ s : Phase, ‖s‖ ≤ (b.length : ℝ) →
      |diff F a (z+s) * diff G b z| ≤ M) :
    |diff (fun w => F w * G w) l z| ≤ 2 ^ l.length * M := by
  induction l generalizing F G with
  | nil =>
    have hn : Small [] := by simp [Small]
    simpa only [diff, List.length_nil, pow_zero, one_mul, add_zero] using
      h [] [] hn hn rfl (by simp) 0 (by simp)
  | cons v l ih =>
    let F₁ := fun w => F (w+v) - F w
    let G₁ := fun w => G (w+v) - G w
    let F₂ := fun w => F (w+v)
    have h₁ : |diff (fun w => F₁ w * G w) l z| ≤ 2 ^ l.length * M := by
      apply ih F₁ G hl.tail
      intro a b ha hb hn hp s hs
      unfold F₁
      rw [diff_cons]
      refine h (v::a) b (ha.cons hl.head) hb ?_ ?_ s hs
      · simp only [List.length_cons]
        omega
      · simp only [List.map_cons, List.prod_cons]
        rw [mul_assoc, hp]
    have h₂ : |diff (fun w => F₂ w * G₁ w) l z| ≤ 2 ^ l.length * M := by
      apply ih F₂ G₁ hl.tail
      intro a b ha hb hn hp s hs
      unfold F₂ G₁
      rw [diff_cons, diff_shift, add_assoc]
      refine h a (v::b) ha (hb.cons hl.head) ?_ ?_ (s + v) ?_
      · simp only [List.length_cons]
        omega
      · simp only [List.map_cons, List.prod_cons]
        rw [mul_left_comm, hp]
      · rw [List.length_cons, Nat.cast_add, Nat.cast_one]
        exact (norm_add_le s v).trans (add_le_add hs hl.head)
    have eq (w : Phase) : F (w+v) * G (w+v) - F w * G w = F₁ w * G w + F₂ w * G₁ w := by
      unfold F₁ F₂ G₁
      ring
    rw [← diff_cons, show (fun w => F (w+v) * G (w+v) - F w * G w) =
      (fun w => F₁ w * G w + F₂ w * G₁ w) from funext eq, diff_add, List.length_cons, pow_succ]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end BoltzmannBlowup.Regular
