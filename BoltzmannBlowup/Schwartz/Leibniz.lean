module

public import BoltzmannBlowup.Regularity.Difference

/-!
# The two extreme terms in the finite-difference product rule

For Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`), the coefficient
of the current bound in the induction must be independent of the
order. The finite-difference version `diff_pair_extremes` of Leibniz'
rule keeps both terms carrying all increments with coefficient one.
Only the factor carrying no increments is translated in either term.
-/

@[expose] public section
noncomputable section

namespace BoltzmannBlowup.Schwartz

open Regular

/-- The size of the total translation is controlled by the number
of steps and the maximum step size. -/
theorem sum_norm_le (l : List Phase) {r : ℝ} (h : ∀ v ∈ l, ‖v‖ ≤ r) :
    ‖l.sum‖ ≤ l.length * r := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add (h v (List.mem_cons_self ..))
      (ih (fun w hw => h w (List.mem_cons_of_mem _ hw)))).trans_eq (by ring))

/-- It is immaterial in which order the increments are taken. -/
theorem diff_perm (F : Phase → ℝ) {a b : List Phase} (h : a.Perm b) (z : Phase) :
    diff F a z = diff F b z := by
  induction h generalizing z with
  | nil => rfl
  | cons v _ ih => rw [diff, diff, ih, ih]
  | swap x y l =>
    simp only [diff, add_right_comm z y x]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ z).trans (ih₂ z)

/-- Keep the two extreme terms of the product rule separate. The
constant `M` is only required for strictly lower orders. -/
theorem diff_pair_extremes (F G : Phase → ℝ) (l : List Phase) (hl : Regular.Small l)
    (z : Phase) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ a b : List Phase, Regular.Small a → Regular.Small b →
      0 < a.length → 0 < b.length → a.length + b.length = l.length →
      (a.map norm).prod * (b.map norm).prod = (l.map norm).prod →
      ∀ s : Phase, ‖s‖ ≤ (b.length : ℝ) →
      |diff F a (z+s) * diff G b z| ≤ M) :
    |diff (fun w => F w * G w) l z| ≤
      |diff F l z * G z| + |F (z+l.sum) * diff G l z| + 4 ^ l.length * M := by
  induction l generalizing F G with
  | nil =>
    simp only [diff, List.length_nil, pow_zero, one_mul]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) hm
  | cons v l ih =>
    let F₁ := fun w => F (w+v) - F w
    let G₁ := fun w => G (w+v) - G w
    let F₂ := fun w => F (w+v)
    have eq (w : Phase) : F (w+v) * G (w+v) - F w * G w = F₁ w * G w + F₂ w * G₁ w := by
      unfold F₁ F₂ G₁
      ring
    rw [← diff_cons, funext eq, diff_add]
    refine (abs_add_le _ _).trans ?_
    by_cases hn : l = []
    · subst l
      simp only [diff,F₁,F₂,G₁,List.sum_cons,List.sum_nil,add_zero]
      exact le_add_of_nonneg_right (by positivity)
    have hn' : 0 < l.length := List.length_pos_iff.mpr hn
    have h₁ : |diff (fun w => F₁ w * G w) l z| ≤
        |diff F₁ l z * G z| + |F₁ (z+l.sum) * diff G l z| + 4 ^ l.length * M := by
      apply ih F₁ G hl.tail
      intro a b ha hb _ hb₀ hlen hp s hs
      unfold F₁
      rw [diff_cons]
      refine h (v::a) b (ha.cons hl.head) hb (by simp) hb₀ ?_ ?_ s hs
      · simp only [List.length_cons]; omega
      · simp only [List.map_cons, List.prod_cons]
        rw [mul_assoc,hp]
    have h₂ : |diff (fun w => F₂ w * G₁ w) l z| ≤
        |diff F₂ l z * G₁ z| + |F₂ (z+l.sum) * diff G₁ l z| + 4 ^ l.length * M := by
      apply ih F₂ G₁ hl.tail
      intro a b ha hb ha₀ _ hlen hp s hs
      unfold F₂ G₁
      rw [diff_cons, diff_shift, add_assoc]
      refine h a (v::b) ha (hb.cons hl.head) ha₀ (by simp) ?_ ?_ (s+v) ?_
      · simp only [List.length_cons]; omega
      · simp only [List.map_cons, List.prod_cons]
        rw [mul_left_comm,hp]
      · rw [List.length_cons, Nat.cast_add, Nat.cast_one]
        exact (norm_add_le s v).trans (add_le_add hs hl.head)
    have hv : Regular.Small [v] := by
      simpa only [Regular.Small, List.mem_singleton, forall_eq] using hl.head
    have hs : ‖l.sum‖ ≤ (l.length : ℝ) := by simpa using sum_norm_le l hl.tail
    have h₃ : |F₁ (z+l.sum) * diff G l z| ≤ M :=
      h [v] l hv hl.tail (by simp) hn' (by simp [add_comm]) (by simp) l.sum hs
    have h₄ : |diff F₂ l z * G₁ z| ≤ M := by
      unfold F₂
      rw [diff_shift]
      exact h l [v] hl.tail hv hn' (by simp) (by simp) (by simp [mul_comm]) v
        (by simpa only [List.length_cons, List.length_nil, Nat.zero_add, Nat.cast_one] using hl.head)
    refine (add_le_add h₁ h₂).trans ?_
    rw [show diff F₁ l z = diff F (v::l) z from diff_cons ..,
      show diff G₁ l z = diff G (v::l) z from diff_cons ..,
      show F₂ (z+l.sum) = F (z+(v::l).sum) by
        rw [List.sum_cons,add_comm v,← add_assoc],
      List.length_cons, pow_succ]
    linarith only [h₃, h₄, mul_le_mul_of_nonneg_right
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := l.length)) hm]

end BoltzmannBlowup.Schwartz
