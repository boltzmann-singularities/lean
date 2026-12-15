module

public import BoltzmannBlowup.Regularity.SharpDerivative

/-!
# Differentiating the relative-velocity integral

In §2.5 after `eq:product` (2.7) the phase derivative of the collision
operator is controlled by distributing the directions over both inputs.
`PhaseJets.bilinear_deriv` gives the product rule under the integral.
`PhaseJets.collision_le` applies a common bound to all possible splittings
without the choice of a coordinate basis. The factor is at most twice
the number of terms in the Leibniz expansion.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter

namespace BoltzmannBlowup.Regular

variable {T t : ℝ} {F U V : Field} {k : Kernel}

/-- In relative variables the velocity derivative translates both inputs.
The two terms on the right are absolutely convergent on each slab. -/
theorem PhaseJets.bilinear_deriv (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (S : Split) (k : Kernel) (a b : List Phase) (v z : Phase) :
    HasLineDerivAt ℝ (bilinear S (multiplier k) (jet F a) (jet F b) t)
      (bilinear S (multiplier k) (jet F (v::a)) (jet F b) t z +
       bilinear S (multiplier k) (jet F a) (jet F (v::b)) t z) z v := by
  have rep (l m : List Phase) := hj.represent hT S (poly_multiplier k) (.base l) (.base m)
  have hd := (rep (v::a) b).add (rep a (v::b)) (hj.linear hT)
  have h := (rep a b).differentiate hd (fun _ => t) (fun r => z + r • v)
    (x := 0) (Eventually.of_forall fun _ => ht) (by fun_prop)
    (Eventually.of_forall fun s =>
      pair_phase (hj.deriv a v t ht) (hj.deriv b v t ht) S (multiplier k) z s)
  have hi (l m : List Phase) := (hj.tame l).integrable (hj.tame m) hT S (poly_multiplier k) ht z
  rw [zero_smul,add_zero, integral_add (hi _ _) (hi _ _)] at h
  exact h

/-- The jets of a linear combination on the slab are given by
the same linear combination of the individual jets. -/
theorem Cascade.jet_linear (hu : Cascade F U) (hv : Cascade F V)
    (hj : PhaseJets T F) (hT : T < 1) (ht : t ∈ Icc 0 T) (b : ℝ)
    (l : List Phase) :
    jet (fun s w => U s w + b * V s w) l t =
      fun z => jet U l t z + b * jet V l t z := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    funext z
    change lineDeriv ℝ (jet (fun s w => U s w + b * V s w) l t) z v = _
    rw [ih]
    have hu' := hu.jet_deriv hj hT ht l v z
    have hv' := hv.jet_deriv hj hT ht l v z
    unfold HasLineDerivAt at hu' hv'
    exact (hu'.add (hv'.const_mul b)).deriv

private theorem jet_concat (U : Field) (l : List Phase) (v : Phase) :
    jet U (l ++ [v]) = jet (jet U [v]) l := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    simp only [List.cons_append]
    change (fun s z => lineDeriv ℝ (jet U (l ++ [v]) s) z w) = _
    rw [ih]
    rfl

private theorem jet_bilinear_step (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (S : Split) (k : Kernel) (a b l : List Phase) (v : Phase) (z : Phase) :
    jet (bilinear S (multiplier k) (jet F a) (jet F b)) (l ++ [v]) t z =
      jet (bilinear S (multiplier k) (jet F (v::a)) (jet F b)) l t z +
      jet (bilinear S (multiplier k) (jet F a) (jet F (v::b))) l t z := by
  let G := fun A B => bilinear S (multiplier k) (jet F A) (jet F B)
  have hG (A B : List Phase) : Cascade F (G A B) :=
    .collide S (poly_multiplier k) (.base A) (.base B)
  have h : jet (G a b) [v] t = (fun w => G (v::a) b t w + 1 * G a (v::b) t w) := by
    funext w
    rw [one_mul]
    exact (hj.bilinear_deriv hT ht S k a b v w).lineDeriv
  rw [jet_concat]
  change InitialChain.mixed (jet (G a b) [v] t) l z = _
  rw [h]
  simpa only [jet, one_mul] using
    congrFun ((hG (v::a) b).jet_linear (hG a (v::b)) hj hT ht 1 l) z

private theorem jet_bilinear_bound (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (S : Split) (k : Kernel) (a b l : List Phase)
    (z : Phase) (M : ℝ)
    (h : ∀ u w : List Phase, u.length + w.length = a.length + b.length + l.length →
      (u.map norm).prod * (w.map norm).prod =
        (a.map norm).prod * (b.map norm).prod * (l.map norm).prod →
      |bilinear S (multiplier k) (jet F u) (jet F w) t z| ≤ M) :
    |jet (bilinear S (multiplier k) (jet F a) (jet F b)) l t z| ≤ 2 ^ l.length * M := by
  induction l using List.reverseRecOn generalizing a b with
  | nil =>
    simpa only [List.length_nil, pow_zero, one_mul,jet,InitialChain.mixed] using
      h a b (by simp) (by simp)
  | append_singleton l v ih =>
    rw [jet_bilinear_step hj hT ht S k a b l v z]
    simp only [List.length_append, List.length_singleton, List.map_append, List.prod_append,
      List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one] at h ⊢
    refine (abs_add_le ..).trans ?_
    rw [show (2 : ℝ) ^ (l.length + 1) * M =
      2 ^ l.length * M + 2 ^ l.length * M by ring]
    apply add_le_add
    · refine ih (v::a) b fun u w he hp => h u w ?_ ?_
      · simp only [List.length_cons] at he
        omega
      · simp only [List.map_cons,List.prod_cons] at hp
        exact hp.trans (by ring)
    · refine ih a (v::b) fun u w he hp => h u w ?_ ?_
      · simp only [List.length_cons] at he
        omega
      · simp only [List.map_cons,List.prod_cons] at hp
        exact hp.trans (by ring)

/-- A majorant valid for every distribution of the listed directions
bounds the corresponding derivative of the full collision operator. -/
theorem PhaseJets.collision_le (hj : PhaseJets T F) (hT : T < 1)
    (ht : t ∈ Icc 0 T) (k : Kernel) (l : List Phase) (z : Phase) (M : ℝ)
    (h : ∀ S : Split, ∀ a b : List Phase, a.length + b.length = l.length →
      (a.map norm).prod * (b.map norm).prod = (l.map norm).prod →
      |bilinear S (multiplier k) (jet F a) (jet F b) t z| ≤ M) :
    |jet (collision k F) l t z| ≤ 2 ^ (l.length + 1) * M := by
  have hc (S : Split) := Cascade.collide S (poly_multiplier k) (cascade_self F) (cascade_self F)
  have he : jet (collision k F) l t z =
      jet (bilinear outgoing (multiplier k) F F) l t z -
      jet (bilinear incoming (multiplier k) F F) l t z := by
    simpa only [jet,collision,Pi.sub_def,sub_eq_add_neg,Pi.add_def,Pi.neg_def,neg_one_mul] using
      congrFun ((hc outgoing).jet_linear (hc incoming) hj hT ht (-1) l) z
  have hb (S : Split) := jet_bilinear_bound hj hT ht S k [] [] l z M
    (by simpa only [List.length_nil,zero_add,List.map_nil,List.prod_nil,one_mul] using h S)
  rw [he]
  exact (abs_sub ..).trans ((add_le_add (hb outgoing) (hb incoming)).trans_eq (by ring))

end BoltzmannBlowup.Regular
