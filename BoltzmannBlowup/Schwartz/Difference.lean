module

public import BoltzmannBlowup.Schwartz.Translation
public import BoltzmannBlowup.Schwartz.Leibniz

/-!
# Uniform bounds for phase differences at every order

In Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`) phase differentiation
uses the fields commuting with transport. In moving coordinates these
are ordinary phase derivatives. We work directly with mixed forward
differences. For very small increments the extreme terms can be absorbed
with a uniform coefficient. When one increment is larger, expanding that
difference reduces the order. The result is `Solution.differences`.
-/

@[expose] public section
noncomputable section

open Set

namespace BoltzmannBlowup.Schwartz

open Regular

/-- The bound for differences of one given order, leaving room to
translate the Gaussian in lower-order estimates. -/
def OrderBound (k : Kernel) (F : Field) (n : ℕ) : Prop :=
  ∀ c : ℝ, 1/4 ≤ c → c < 1/2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 0 ≤ t → ∀ l : List Phase, l.length = n → Regular.Small l → ∀ z : Phase,
      |diff (F t) l z| ≤ C * (l.map norm).prod * weight k c z

/-- Lower-order differences with all translations needed in the
finite-difference product rule. -/
def LowerBound (k : Kernel) (F : Field) (n : ℕ) (c B : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ l : List Phase, l.length < n → Regular.Small l → ∀ z s : Phase,
    ‖s‖ ≤ (n : ℝ) → |diff (F t) l (z+s)| ≤ B * (l.map norm).prod * weight k c z

variable {k : Kernel} {d B c : ℝ} {g : Phase → ℝ} {F : Field}
  {l : List Phase} {n : ℕ}

private theorem lower_bound (hc : 1/4 ≤ c) (hc' : c < 1/2)
    (ih : ∀ j : ℕ, j < n → OrderBound k F j) :
    ∃ B : ℝ, 0 ≤ B ∧ LowerBound k F n c B := by
  obtain ⟨b,hcb,hb⟩ := exists_between hc'
  have h (j : ℕ) : ∃ A : ℝ, 0 ≤ A ∧ (j < n → ∀ t : ℝ, 0 ≤ t → ∀ l : List Phase,
      l.length = j → Regular.Small l → ∀ z s : Phase, ‖s‖ ≤ (n : ℝ) →
      |diff (F t) l (z+s)| ≤ A * (l.map norm).prod * weight k c z) := by
    by_cases hj : j < n
    · obtain ⟨U,hU,hu⟩ := ih j hj b (hc.trans hcb.le) hb
      let V := (1+(n : ℝ))^5 * Real.exp ((2*n)^2 + (2*n)^2 / (b-c))
      have hV : 0 ≤ V := by unfold V; positivity
      refine ⟨U*V,by positivity,fun _ t ht l hl hs z s hsz => (hu t ht l hl hs _).trans ?_⟩
      have h₁ : weight k b (z+s) ≤ V * weight k c z :=
        weight_shift k (by linarith only [hc]) (by linarith only [hc']) hcb z s hsz
      exact (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hU (prod_nonneg _))).trans_eq (by ring)
    · exact ⟨0,le_rfl,fun h' => (hj h').elim⟩
  choose A hA ha using h
  obtain ⟨C,hC⟩ := ((Set.finite_Iic n).image A).bddAbove
  have hle (i : ℕ) (hi : i ≤ n) : A i ≤ C := hC ⟨i,hi,rfl⟩
  refine ⟨C,(hA 0).trans (hle 0 (Nat.zero_le _)), fun t ht l hl hs z s hs' => ?_⟩
  refine (ha l.length hl t ht l rfl hs z s hs').trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hle _ hl.le) (prod_nonneg _)) (weight_pos ..).le

private theorem Solution.difference_seed (h : Solution k d g F)
    (hc : 1/4 ≤ c) (hc' : c < 1/2) (hl : Regular.Small l) :
    ∃ D : ℝ, 0 ≤ D ∧ Bound k F l (fun _ => 1) c D := by
  let n := (l.length : ℝ)
  let V := (1+n)^5 * Real.exp ((2*n)^2 + (2*n)^2 / (1-c))
  have hV : 0 ≤ V := by unfold V n; positivity
  have hd := h.positive
  refine ⟨2^l.length * (2*d*V),by positivity, fun t ht z => ?_⟩
  have h₁ (s : Phase) (hs : ‖s‖ ≤ n) : |F t (z+s)| ≤ 2*d * (V * weight k c z) := by
    refine (h.bound t ht _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact weight_shift k (by linarith only [hc]) (by linarith only [hc'])
      (by linarith only [hc']) z s hs
  exact (mul_le_mul_of_nonneg_right (diff_gross _ l hl z h₁) zero_le_one).trans_eq (by ring)

private theorem Solution.difference_product (h : Solution k d g F)
    (hc : c < 1/2) (hn : l.length = n) (hl : Regular.Small l) (hs : ‖l.sum‖ ≤ 1/100)
    (hb : LowerBound k F n c B) {D : ℝ} (he : Bound k F l (fun _ => 1) c D) :
    PairBound k F l (fun _ => 1) c (4^n * B^2 * (l.map norm).prod + 6*d*D) := by
  intro t ht S z p
  let x := shift t z (S.left p)
  let y := shift t z (S.right p)
  let P := weight k c
  let H := fun w => F t (shift t w (S.left p))
  let G := fun w => F t (shift t w (S.right p))
  let M := B^2 * (l.map norm).prod * (P x * P y)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (sq_nonneg _) (prod_nonneg _))
    (mul_nonneg (weight_pos ..).le (weight_pos ..).le)
  have h₁ : |diff (fun w => H w * G w) l z| ≤
      |diff H l z * G z| + |H (z+l.sum) * diff G l z| + 4 ^ l.length * M := by
    refine diff_pair_extremes H G l hl z hM ?_
    intro a b ha hb' ha₀ hb₀ hlen hp s hs'
    have hx : diff H a (z+s) = diff (F t) a (x+s) := by
      unfold H x shift
      rw [diff_shift,add_right_comm]
    have hy : diff G b z = diff (F t) b y := by unfold G y shift; rw [diff_shift]
    have hx' := hb t ht a (by omega) ha x s (hs'.trans (Nat.cast_le.mpr (by omega)))
    have hy' : |diff (F t) b y| ≤ B * (b.map norm).prod * P y := by
      simpa only [add_zero] using hb t ht b (by omega) hb' y 0 (by simp)
    rw [hx,hy,abs_mul]
    refine (mul_le_mul hx' hy' (abs_nonneg _) ((abs_nonneg _).trans hx')).trans_eq ?_
    unfold M P
    rw [← hp]
    ring
  have hx : |diff H l z| ≤ D * P x := by
    unfold H shift
    rw [diff_shift]
    simpa only [P,x,shift,mul_one] using he t ht x
  have hy : |diff G l z| ≤ D * P y := by
    unfold G shift
    rw [diff_shift]
    simpa only [P,y,shift,mul_one] using he t ht y
  have hx₀ : |H (z+l.sum)| ≤ 4*d * P x := by
    unfold H
    rw [shift_add]
    exact h.translated hc.le t ht x l.sum hs
  have hy₀ : |G z| ≤ 2*d * P y := h.weaker (by linarith only [hc]) t ht y
  simp only [mul_one]
  refine h₁.trans ?_
  rw [abs_mul, abs_mul, hn]
  refine (add_le_add (add_le_add (mul_le_mul hx hy₀ (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hx₀ hy (abs_nonneg _) ((abs_nonneg _).trans hx₀))) le_rfl).trans_eq ?_
  change _ = _ * (P x * P y)
  unfold M
  ring

private theorem Solution.short_steps (h : Solution k d g F)
    (hc : 1/4 ≤ c) (hc' : c < 1/2) (hb : LowerBound k F n c B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ∀ l : List Phase, l.length = n →
      Regular.Small l → ‖l.sum‖ ≤ 1/100 → ∀ z : Phase,
      |diff (F t) l z| ≤ C * (l.map norm).prod * weight k c z := by
  obtain ⟨A,hA,ha⟩ := h.initial n 0 c (by linarith only [hc]) hc'
  refine ⟨6*(A+9000*(4^n*B^2)),by positivity, fun t ht l hn hl hs z => ?_⟩
  have h₀ (w : Phase) : |diff g l w| * 1 ≤ A * (l.map norm).prod * weight k c w := by
    simpa only [pow_zero] using ha l hn hl w
  have hB := mul_nonneg (show 0 ≤ 4^n * B^2 by positivity) (prod_nonneg l)
  have he := h.absorb hc (W := fun _ => 1) (fun _ => zero_le_one) h₀ hB
    (h.difference_seed hc hc' hl) (fun _ _ => h.difference_product hc' hn hl hs hb)
  have he' := he t ht z
  simp only [mul_one] at he'
  exact he'.trans_eq (by ring)

private theorem long_steps (hB : 0 ≤ B) (hb : LowerBound k F n c B)
    (t : ℝ) (ht : 0 ≤ t) (l : List Phase) (hn : l.length = n)
    (hl : Regular.Small l) (hs : ¬ ‖l.sum‖ ≤ 1/100) (z : Phase) :
    |diff (F t) l z| ≤ (200*n*B) * (l.map norm).prod * weight k c z := by
  classical
  have hn' : 0 < n := by
    by_contra! h
    have h₀ := List.length_eq_zero_iff.mp (show l.length = 0 by omega)
    simp [h₀] at hs
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hlarge : ¬ ∀ v ∈ l, ‖v‖ ≤ (1/100)/(n : ℝ) := by
    intro hv
    apply hs
    simpa only [hn,mul_div_cancel₀ _ hn₀.ne'] using sum_norm_le l hv
  push Not at hlarge
  obtain ⟨v,hv,hv'⟩ := hlarge
  let a := l.erase v
  have hp : l.Perm (v::a) := List.perm_cons_erase hv
  have hlen : a.length < n := by have h' := hp.length_eq; rw [List.length_cons] at h'; omega
  have ha : Regular.Small a := fun w hw => hl w
    (hp.mem_iff.mpr (List.mem_cons_of_mem _ hw))
  have hv₁ : ‖v‖ ≤ (n : ℝ) := (hl v hv).trans (by exact_mod_cast hn')
  have h₁ : |diff (F t) a z| ≤ B * (a.map norm).prod * weight k c z := by
    simpa only [add_zero] using hb t ht a hlen ha z 0 (by simp)
  rw [diff_perm (F t) hp, diff, (hp.map norm).prod_eq, List.map_cons, List.prod_cons]
  refine (abs_sub _ _).trans ((add_le_add (hb t ht a hlen ha z v hv₁) h₁).trans ?_)
  have h₂ : (2 : ℝ) ≤ 200 * n * ‖v‖ := by linarith only [(div_lt_iff₀ hn₀).mp hv']
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (mul_nonneg (mul_nonneg hB (prod_nonneg a)) (weight_pos k c z).le)
  linarith only [h₃]

/-- All mixed phase differences are bounded, uniformly on the entire
time half-line. -/
theorem Solution.differences (h : Solution k d g F) (n : ℕ) : OrderBound k F n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hc hc'
    obtain ⟨B,hB,hb⟩ := lower_bound hc hc' ih
    obtain ⟨C,hC,h'⟩ := h.short_steps hc hc' hb
    refine ⟨C+200*n*B, by positivity, fun t ht l hn hl z => ?_⟩
    by_cases hs : ‖l.sum‖ ≤ 1/100
    · refine (h' t ht l hn hl hs z).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (prod_nonneg _)) (weight_pos ..).le
    · refine (long_steps hB hb t ht l hn hl hs z).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC) (prod_nonneg _)) (weight_pos ..).le

end BoltzmannBlowup.Schwartz
