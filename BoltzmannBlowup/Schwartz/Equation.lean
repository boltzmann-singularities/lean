module

public import BoltzmannBlowup.Schwartz.Line

/-!
# Absorption on complete characteristics

For Remark 3 (`rem:schwartz`, §2.9 `sec:schwartz`) we apply the
characteristic estimate `eq:line` (2.2) to differences of the solution
itself. We first integrate on the joint space of time and collision
variables. This avoids using pointwise absolute convergence at the focus.
`Solution.absorb` closes both the velocity weight induction and the
difference induction, with a coefficient independent of the order.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace BoltzmannBlowup.Schwartz

open Regular

/-- Initial mixed differences with arbitrary even velocity weights. -/
def Datum (k : Kernel) (g : Phase → ℝ) : Prop :=
  ∀ (n m : ℕ) (c : ℝ), 0 < c → c < 1/2 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ l : List Phase, l.length = n → Small l → ∀ z : Phase,
      |diff g l z| * (bracket z.2 ^ 2)^m ≤ C * (l.map norm).prod * weight k c z

/-- The small global solution in coordinates following free transport.
The assumptions on the datum will follow by Schwartz interpolation. -/
structure Solution (k : Kernel) (d : ℝ) (g : Phase → ℝ) (F : Field) : Prop where
  /-- The amplitude is positive. -/
  positive : 0 < d
  /-- The smallness threshold is independent of all orders. -/
  small : d ≤ SmallData.threshold
  /-- The initial estimates in the weaker weight. -/
  initial : Datum k g
  /-- Joint continuity on the closed time half-space. -/
  cont : ContinuousOn (fun q : ℝ × Phase => F q.1 q.2) (Ici 0 ×ˢ univ)
  /-- The zeroth order bound on the solution. -/
  bound : ∀ t : ℝ, 0 ≤ t → ∀ z, |F t z| ≤ 2 * d * weight k 1 z
  /-- The integrated equation along a free line. -/
  equation : ∀ t : ℝ, 0 ≤ t → ∀ z, F t z = g z + ∫ u in Icc 0 t, collision k F u z

/-- An estimate for one list of phase increments, allowing a further
velocity weight, uniform in time. -/
def Bound (k : Kernel) (F : Field) (l : List Phase) (W : Phase → ℝ) (c D : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ z, |diff (F t) l z| * W z ≤ D * weight k c z

/-- The corresponding estimate for products in the integrand. -/
def PairBound (k : Kernel) (F : Field) (l : List Phase) (W : Phase → ℝ) (c B : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ (S : Split) (z : Phase) (p : CollisionSpace),
    |diff (fun w => pair S F F t w p) l z| * W z ≤
      B * pair S (fun _ => weight k c) (fun _ => weight k c) t z p

variable {k : Kernel} {d c A B : ℝ} {g : Phase → ℝ} {F : Field}
  {l : List Phase} {W : Phase → ℝ}

private theorem line_nonneg (t : ℝ) : ∀ᵐ q ∂lineMeasure t, 0 ≤ q.2 :=
  Measure.quasiMeasurePreserving_snd.ae
    ((ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := t))).mono fun _ h => h.1)

private theorem Solution.term_integrable (h : Solution k d g F) (t : ℝ) (S : Split) (z : Phase)
    (hi : Integrable (term k S (fun _ => weight k 1) z) (lineMeasure t)) :
    Integrable (term k S F z) (lineMeasure t) := by
  let U := fun (s : ℝ) (w : Phase) => F (max 0 s) w
  have hu : Continuous (fun q : ℝ × Phase => U q.1 q.2) :=
    h.cont.comp_continuous (f := fun q : ℝ × Phase => (max 0 q.1, q.2)) (by fun_prop)
      (fun _ => ⟨le_max_left .., mem_univ _⟩)
  have hm : Continuous (term k S U z) := by
    have hl := S.left_cont
    have hr := S.right_cont
    have hm := (poly_multiplier k).cont
    have hshift (b : CollisionSpace → Vel) (hb : Continuous b) :
        Continuous (fun q : CollisionSpace × ℝ => U q.2 (shift q.2 z (b q.1))) :=
      hu.comp (f := fun q : CollisionSpace × ℝ => (q.2, shift q.2 z (b q.1)))
        (by unfold shift; fun_prop)
    exact (hm.comp continuous_fst).mul ((hshift _ hl).mul (hshift _ hr))
  have hmeas : AEStronglyMeasurable (term k S F z) (lineMeasure t) := by
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [line_nonneg t] with q hq
    simp only [term, pair, U, max_eq_right hq]
  refine (hi.const_mul ((2*d) ^ 2)).mono' hmeas ?_
  filter_upwards [line_nonneg t] with q hq
  have h₁ := h.bound q.2 hq (shift q.2 z (S.left q.1))
  have h₂ := h.bound q.2 hq (shift q.2 z (S.right q.1))
  have hk : 0 ≤ multiplier k q.1 := speed_nonneg k _
  rw [Real.norm_eq_abs, term, pair, abs_mul, abs_of_nonneg hk, abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)) hk).trans_eq ?_
  unfold term pair
  ring

private theorem Solution.joint_equation (h : Solution k d g F) (t : ℝ) (ht : 0 ≤ t)
    (z : Phase) :
    F t z = g z + ((∫ q, term k outgoing F z q ∂lineMeasure t) -
      ∫ q, term k incoming F z q ∂lineMeasure t) := by
  have ho := h.term_integrable t outgoing z
    (weight_integral k outgoing (c := 1) (by norm_num) t z (outgoing_integral k z.2)).1
  have hi := h.term_integrable t incoming z
    (weight_integral k incoming (c := 1) (by norm_num) t z (incoming_integral k z.2)).1
  unfold lineMeasure at ho hi ⊢
  rw [h.equation t ht, integral_prod_symm _ ho, integral_prod_symm _ hi,
    ← integral_sub ho.integral_prod_right hi.integral_prod_right]
  rfl

private theorem Solution.term_difference (h : Solution k d g F)
    (hc : 1/4 ≤ c) (hB : 0 ≤ B) (hp : PairBound k F l W c B)
    (hW : ∀ z, 0 ≤ W z) (t : ℝ) (z : Phase) (S : Split)
    (hA : ∀ v, Integrable (angular k S v) collisionMeasure ∧
      (∫ p, angular k S v p ∂collisionMeasure) ≤ A) :
    |diff (fun w => ∫ q, term k S F w q ∂lineMeasure t) l z| * W z ≤
      B * (4 * A * weight k c z) := by
  obtain ⟨hi,hb⟩ := weight_integral k S hc t z (hA z.2)
  have hI (w : Phase) : Integrable (term k S F w) (lineMeasure t) :=
    h.term_integrable t S w
      (weight_integral k S (c := 1) (by norm_num) t w (hA w.2)).1
  rw [diff_integral (F := fun q w => term k S F w q) hI, ← abs_of_nonneg (hW z),
    ← abs_mul, ← integral_mul_const, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (hi.const_mul B) ?_) ?_
  · filter_upwards [line_nonneg t] with q hq
    have hk : 0 ≤ multiplier k q.1 := speed_nonneg k _
    simp only [term, diff_const_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk,
      abs_of_nonneg (hW z)]
    rw [mul_assoc, mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (hp q.2 hq S z q.1) hk
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb hB

/-- The difference of each collision contributes its characteristic bound
times the same constant. Both contributions together cost less than 9000. -/
theorem Solution.step (h : Solution k d g F) (hc : 1/4 ≤ c)
    (hW : ∀ z, 0 ≤ W z) (ha : ∀ z, |diff g l z| * W z ≤ A * weight k c z)
    (hB : 0 ≤ B) (hp : PairBound k F l W c B) :
    Bound k F l W c (A + 9000 * B) := by
  intro t ht z
  rw [funext (h.joint_equation t ht), diff_add, diff_sub]
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (hW z)).trans ?_
  rw [add_mul]
  refine (add_le_add (ha z)
    (mul_le_mul_of_nonneg_right (abs_sub _ _) (hW z))).trans ?_
  rw [add_mul (|_|) (|_|)]
  refine (add_le_add (le_refl _) (add_le_add
    (h.term_difference hc hB hp hW t z outgoing (outgoing_integral k))
    (h.term_difference hc hB hp hW t z incoming (incoming_integral k)))).trans ?_
  linarith only [mul_nonneg hB (weight_pos k c z).le]

/-- Absorb the two terms in which all differences or all velocity weight
land on a single factor. The input bound may be arbitrarily large. -/
theorem Solution.absorb (h : Solution k d g F) (hc : 1/4 ≤ c)
    (hW : ∀ z, 0 ≤ W z) (ha : ∀ z, |diff g l z| * W z ≤ A * weight k c z)
    (hB : 0 ≤ B) (seed : ∃ D : ℝ, 0 ≤ D ∧ Bound k F l W c D)
    (hp : ∀ D : ℝ, 0 ≤ D → Bound k F l W c D → PairBound k F l W c (B + 6*d*D)) :
    Bound k F l W c (6 * (A + 9000 * B)) := by
  let S := {D : ℝ | 0 ≤ D ∧ Bound k F l W c D}
  have hn : S.Nonempty := seed
  have hs : 0 ≤ sInf S := le_csInf hn (fun _ hD => hD.1)
  have hb : Bound k F l W c (sInf S) := by
    intro t ht z
    rw [← div_le_iff₀ (weight_pos ..)]
    exact le_csInf hn fun D hD => (div_le_iff₀ (weight_pos ..)).mpr (hD.2 t ht z)
  have hd := h.positive
  have hi := h.step hc hW ha (show 0 ≤ B + 6*d*sInf S by positivity) (hp _ hs hb)
  have hA : 0 ≤ A := by
    have h₀ := (mul_nonneg (abs_nonneg _) (hW 0)).trans (ha 0)
    exact nonneg_of_mul_nonneg_left h₀ (weight_pos ..)
  have he : sInf S ≤ A + 9000 * (B + 6*d*sInf S) :=
    csInf_le ⟨0,fun _ hD => hD.1⟩ ⟨by positivity,hi⟩
  have hs' := h.small
  unfold SmallData.threshold at hs'
  have hle : sInf S ≤ 6 * (A + 9000 * B) := by
    linarith only [he, hs, mul_le_mul_of_nonneg_right hs' hs]
  exact fun t ht z => (hb t ht z).trans (mul_le_mul_of_nonneg_right hle (weight_pos ..).le)

end BoltzmannBlowup.Schwartz
