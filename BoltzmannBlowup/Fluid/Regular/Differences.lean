module

public import BoltzmannBlowup.Fluid.Regular.Sample
public import BoltzmannBlowup.Regularity.Difference

/-!
# Mixed differences with the top order retained

To justify phase differentiation in `sec:regular`, we propagate estimates
on finite differences of the material quotient. In the highest order
terms the entire original list of increments must be retained, so the
bootstrap can be made separately for each list, without dividing by the
product of the increments.
-/

@[expose] public section
noncomputable section

open BoltzmannBlowup.Regular (diff diff_cons diff_add diff_shift diff_pair_le prod_nonneg)

namespace BoltzmannBlowup.Fluid.Regular

/-- Every increment has norm at most one. -/
abbrev Short := BoltzmannBlowup.Regular.Small

/-- Product of the lengths of phase increments. -/
def steps (l : List Phase) := (l.map norm).prod

/-- Nonnegativity of the product of the increments. -/
theorem steps_nonneg (l : List Phase) : 0 ≤ steps l := prod_nonneg _

/-- A version of the product estimate which records that a list carrying
all the differences on one factor is the original list. -/
theorem diff_product (F G : Phase → ℝ) (l : List Phase) (hl : Short l)
    (z : Phase) {M : ℝ}
    (h : ∀ a b : List Phase, Short a → Short b → a.length + b.length = l.length →
      steps a * steps b = steps l →
      (a.length = l.length → a = l) → (b.length = l.length → b = l) →
      ∀ s : Phase, ‖s‖ ≤ (b.length : ℝ) →
        |diff F a (z+s) * diff G b z| ≤ M) :
    |diff (fun w => F w * G w) l z| ≤ 2 ^ l.length * M := by
  induction l generalizing F G with
  | nil =>
    have hn : Short [] := by simp [Short,BoltzmannBlowup.Regular.Small]
    simpa only [diff,List.length_nil,pow_zero,one_mul,add_zero] using
      h [] [] hn hn rfl (by simp [steps]) (fun _ => rfl) (fun _ => rfl) 0 (by simp)
  | cons v l ih =>
    let F₁ := fun w => F (w+v) - F w
    let G₁ := fun w => G (w+v) - G w
    let F₂ := fun w => F (w+v)
    have h₁ : |diff (fun w => F₁ w * G w) l z| ≤ 2 ^ l.length * M := by
      apply ih F₁ G hl.tail
      intro a b ha hb hn hp he _ s hs
      unfold F₁
      rw [diff_cons]
      refine h (v::a) b (ha.cons hl.head) hb ?_ ?_ ?_ ?_ s hs
      · simp only [List.length_cons]
        omega
      · unfold steps at hp ⊢
        rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_assoc,hp]
      · intro hlen
        exact congrArg _ (he (by simpa using hlen))
      · simp only [List.length_cons]
        omega
    have h₂ : |diff (fun w => F₂ w * G₁ w) l z| ≤ 2 ^ l.length * M := by
      apply ih F₂ G₁ hl.tail
      intro a b ha hb hn hp _ he s hs
      unfold F₂ G₁
      rw [diff_cons,diff_shift,add_assoc]
      refine h a (v::b) ha (hb.cons hl.head) ?_ ?_ ?_ ?_ (s+v) ?_
      · simp only [List.length_cons]
        omega
      · unfold steps at hp ⊢
        rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,mul_left_comm,hp]
      · simp only [List.length_cons]
        omega
      · intro hlen
        exact congrArg _ (he (by simpa using hlen))
      · rw [List.length_cons,Nat.cast_add,Nat.cast_one]
        exact (norm_add_le s v).trans (add_le_add hs hl.head)
    have he (w : Phase) :
        F (w+v) * G (w+v) - F w * G w = F₁ w * G w + F₂ w * G₁ w := by
      unfold F₁ F₂ G₁
      ring
    rw [← diff_cons,show (fun w => F (w+v) * G (w+v) - F w * G w) =
      (fun w => F₁ w * G w + F₂ w * G₁ w) from funext he,diff_add,List.length_cons,pow_succ]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- A bound for all lower differences and a possibly different bound for
one specified list at top order. -/
structure DiffAt (l : List Phase) (L D : ℝ) (F : Phase → ℝ) : Prop where
  /-- Uniform bound on the undifferentiated field. -/
  value : ∀ z, |F z| ≤ L
  /-- All lower orders in their natural normalisation. -/
  lower : ∀ b : List Phase, Short b → b.length < l.length →
    ∀ z, |diff F b z| ≤ L * steps b
  /-- Bound at the specified list of increments, with no division. -/
  top : ∀ z, |diff F l z| ≤ D

variable {l : List Phase} {F G : Phase → ℝ} {L D : ℝ}

/-- The bounds are invariant under a common phase translation. -/
theorem DiffAt.shift (h : DiffAt l L D F) (s : Phase) :
    DiffAt l L D (fun z => F (z+s)) where
  value z := h.value _
  lower b hb hn z := by rw [diff_shift]; exact h.lower b hb hn _
  top z := by rw [diff_shift]; exact h.top _

/-- Cost of the product rule up to order n. -/
def productCost (n : ℕ) (L : ℝ) := 2^n * (L + L^2)

/-- The cost is nonnegative for a nonnegative bound. -/
theorem productCost_nonneg (n : ℕ) (hL : 0 ≤ L) : 0 ≤ productCost n L := by
  unfold productCost
  positivity

/-- Product estimate when all the required differences are already bounded. -/
theorem diff_product_uniform {A B : ℝ} (hA : 0 ≤ A)
    (hl : Short l) (hf : ∀ m : List Phase, Short m → m.length ≤ l.length →
      ∀ z, |diff F m z| ≤ A * steps m)
    (hg : ∀ m : List Phase, Short m → m.length ≤ l.length →
      ∀ z, |diff G m z| ≤ B * steps m) (z : Phase) :
    |diff (fun y => F y * G y) l z| ≤ 2^l.length * (A*B) * steps l := by
  rw [mul_assoc]
  refine diff_pair_le F G l hl z ?_
  intro a b ha hb hn hp s _
  change steps a * steps b = steps l at hp
  rw [abs_mul]
  refine (mul_le_mul (hf _ ha (by omega) _) (hg _ hb (by omega) _) (abs_nonneg _)
    (mul_nonneg hA (steps_nonneg _))).trans_eq ?_
  rw [← hp]
  ring

private theorem DiffAt.product_top (hF : DiffAt l L D F) (hG : DiffAt l L D G)
    (hl : Short l) (z : Phase) :
    |diff (fun y => F y * G y) l z| ≤ productCost l.length L * (D + steps l) := by
  have hL := (abs_nonneg _).trans (hF.value z)
  have hD := (abs_nonneg _).trans (hF.top z)
  have hp := steps_nonneg l
  have h₁ : L * D ≤ (L + L^2) * (D + steps l) :=
    mul_le_mul (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right hp)
      hD (by positivity)
  unfold productCost
  rw [mul_assoc]
  refine diff_product F G l hl z ?_
  intro a b ha hb hn hprod he hf s _
  rw [abs_mul]
  by_cases h : a.length = l.length
  · have hb₀ : b = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [he h,hb₀,diff,mul_comm]
    exact (mul_le_mul (hG.value _) (hF.top _) (abs_nonneg _) hL).trans h₁
  by_cases h' : b.length = l.length
  · have ha₀ : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hf h',ha₀,diff]
    exact (mul_le_mul (hF.value _) (hG.top _) (abs_nonneg _) hL).trans h₁
  have h₂ : L^2 * steps l ≤ (L + L^2) * (D + steps l) :=
    mul_le_mul (le_add_of_nonneg_left hL) (le_add_of_nonneg_left hD) hp (by positivity)
  refine (mul_le_mul (hF.lower _ ha (by omega) _) (hG.lower _ hb (by omega) _)
    (abs_nonneg _) (mul_nonneg hL (steps_nonneg _))).trans ?_
  rw [mul_mul_mul_comm, hprod,← sq]
  exact h₂

/-- The product still depends linearly on the unknown top difference. -/
theorem DiffAt.mul (hF : DiffAt l L D F) (hG : DiffAt l L D G) (hl : Short l) :
    DiffAt l (productCost l.length L) (productCost l.length L * (D + steps l))
      (fun y => F y * G y) := by
  have hL := (abs_nonneg _).trans (hF.value 0)
  refine ⟨?_,?_,hF.product_top hG hl⟩
  · intro z
    rw [abs_mul]
    refine (mul_le_mul (hF.value z) (hG.value z) (abs_nonneg _) hL).trans ?_
    rw [← sq]
    exact (le_add_of_nonneg_left hL).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  · intro b hb hn z
    refine (diff_product_uniform (F := F) (G := G) (B := L) hL hb
      (fun m hm hm' => hF.lower m hm (hm'.trans_lt hn))
      (fun m hm hm' => hG.lower m hm (hm'.trans_lt hn)) z).trans ?_
    rw [← sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) hn.le) (le_add_of_nonneg_left hL)
        (sq_nonneg _) (by positivity)) (steps_nonneg _)

/-- Multiplication by a smooth kernel, retaining the estimate of its
differences on the set of possible translations of the evaluation point. -/
theorem DiffAt.kernel_mul {A : ℝ} (hF : DiffAt l L D F)
    (hl : Short l) (hA : 0 ≤ A) (z : Phase)
    (hG : ∀ a : List Phase, Short a → a.length ≤ l.length →
      ∀ s : Phase, ‖s‖ ≤ (l.length : ℝ) → |diff G a (z+s)| ≤ A * steps a) :
    |diff (fun y => G y * F y) l z| ≤ 2 ^ l.length * (A * (D + L * steps l)) := by
  have hL := (abs_nonneg _).trans (hF.value z)
  have hD := (abs_nonneg _).trans (hF.top z)
  refine diff_product G F l hl z ?_
  intro a b ha hb hn hp _ he s hs
  have h := hG a ha (by omega) s (hs.trans (by exact_mod_cast show b.length ≤ l.length by omega))
  rw [abs_mul]
  by_cases hlen : b.length = l.length
  · have ha₀ : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [he hlen]
    have ha' : |diff G a (z+s)| ≤ A := by simpa [ha₀,steps] using h
    exact mul_le_mul ha' ((hF.top _).trans
      (le_add_of_nonneg_right (mul_nonneg hL (steps_nonneg _)))) (abs_nonneg _) hA
  refine (mul_le_mul h (hF.lower b hb (by omega) _) (abs_nonneg _)
    (mul_nonneg hA (steps_nonneg _))).trans ?_
  rw [mul_mul_mul_comm,hp,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hD) hA

end BoltzmannBlowup.Fluid.Regular
