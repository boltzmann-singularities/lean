module

public import BoltzmannBlowup.Fluid.Classical.Geometry

/-!
# Ordinary phase derivatives on the inner cone

Section 5, `eq:control`. One step of the differentiated Picard iteration
in the spatially weighted norm. At the collision point the product of
the spatial powers is the power for the sum of the derivative orders.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped RealInnerProductSpace ContDiff Topology

namespace BoltzmannBlowup.Fluid.Classical

/-- Bound on an ordinary phase derivative at one time. -/
def Ordinary (ε T t : ℝ) (F : Gas) (m : ℕ) (D : ℝ) : Prop :=
  ∀ x v, ‖jet m F t (x,v)‖ ≤ D * bracket x ^ m * weight ε T t x v

variable {ε T S C c t A D K : ℝ} {F : Gas} {m : ℕ} {x v : Vel}

/-- Monotonicity in the estimated constant. -/
theorem Ordinary.enlarge (h : Ordinary ε T t F m A) (had : A ≤ D) :
    Ordinary ε T t F m D := fun x v =>
  (h x v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right had (pow_nonneg (bracket_pos _).le _)) (weight_pos ..).le)

/-- Formulation in the coordinates of the product lemma. -/
theorem Ordinary.control (h : Ordinary ε T t F m D) (x : Vel) :
    Controlled (ordinary x) (Function.uncurry (F t)) (weight ε T t x) m D (bracket x) := by
  intro v
  rw [ordinary_jet]
  exact h x v

/-- The time-integrated estimate with the costs for both shears included
in the coefficient. -/
theorem ordinary_budget (hT : 0 ≤ T) (h : Slab S F) (ht : t ∈ Icc 0 S)
    (ε : ℝ) (x v : Vel) (m : ℕ) (D K : ℝ)
    (he : ∀ s ∈ Icc 0 t, cost ε S ^ m *
      (cost ε S ^ m * ‖jet m F s (freeX ε (s-t) x v,v)‖) ≤ D * increment T K s) :
    ‖jet m (Mild.transportIntegral ε F) t (x,v)‖ ≤ D * (Mild.clock T K t - 1) := by
  let L := cost ε S ^ m
  have hL : 0 < L := pow_pos (zero_lt_one.trans_le (cost_one ε S)) _
  refine (ordinary_bound h ht ε x v m
    (budget_integrable ht.1 (D / (L*L)) T K) ?_).trans_eq ?_
  · intro s hs
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by unfold L; ring)) (he s hs)
  · rw [integral_budget hT ht.1]
    change L * (L * _) = _
    field_simp

/-- Exponential rate covering the linear collision constant, spatial
weight on a free flight, and the two transport shears. -/
def ordinaryRate (ε S C c : ℝ) (m : ℕ) (A : ℝ) : ℝ :=
  cost ε S ^ m * (cost ε S ^ m * (multiplier ε C m A * interiorFactor ε S c ^ m))

namespace Scheme

variable (q : Scheme ε T S F)

/-- The differential inequality in the interior. -/
private theorem inside_source (hε : 0 < ε) (ht : t ∈ Icc 0 S) (h : Estimates ε T S C)
    (hc : 0 < c) (hgap : 2*c ≤ (T-S)/ε) (hy : ‖Y ε T t x v‖ ≤ c * bracket v)
    (hm : 0 < m) (hA : 0 ≤ A) (hD : A ≤ D)
    (n : ℕ) (ha : ∀ i < m, ∀ s ∈ Icc 0 S, Ordinary ε T s (q.P n) i A)
    (hK : K = ordinaryRate ε S C c m A) (hK' : 0 ≤ K)
    (hi : ∀ s ∈ Icc 0 S, Ordinary ε T s (q.P n) m (D * Mild.clock T K s))
    (s : ℝ) (hs : s ∈ Icc 0 t) :
    cost ε S ^ m * (cost ε S ^ m * ‖jet m (q.rhs n) s (freeX ε (s-t) x v,v)‖) ≤
      D * bracket x ^ m * weight ε T t x v * increment T K s := by
  have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
  let y := freeX ε (s-t) x v
  have hd := hD.trans (le_mul_of_one_le_right (hA.trans hD) (Mild.clock_one hK' T s))
  have hh := q.rhs_derivative h hs' n hm hA hd (bracket_pos y).le
    (fun i hil => (ha i hil s hs').control y) ((hi s hs').control y) v
  rw [ordinary_jet] at hh
  have hp := pow_le_pow_left₀ (bracket_pos y).le
    (inside_flight hε ht hc hgap hy hs) m
  have hL := multiplier_nonneg ε m hA h.pos.le
  have hk := Gain.timeWeight_nonneg T s
  have hw := weight_pos ε T s y v
  have hcost := pow_nonneg (zero_le_one.trans (cost_one ε S)) m
  have hw' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (mul_nonneg hL (hA.trans hd))) hk) hw.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hh.trans hw') hcost)
    hcost).trans_eq ?_
  unfold y increment
  rw [weight_flight,hK,ordinaryRate,mul_pow]
  ring

private theorem inside_free (hε : 0 < ε) (ht : t ∈ Icc 0 S)
    (hc : 0 < c) (hgap : 2*c ≤ (T-S)/ε) (hy : ‖Y ε T t x v‖ ≤ c * bracket v)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j, Ordinary ε T 0 (q.g j) m B)
    (hd : cost ε S ^ m * (B * interiorFactor ε S c ^ m) ≤ D) (j : ℕ) :
    ‖jet m (free ε (q.g j)) t (x,v)‖ ≤ D * bracket x ^ m * weight ε T t x v := by
  let y := freeX ε (-t) x v
  have hh : bracket y ≤ interiorFactor ε S c * bracket x := by
    have hh' := inside_flight hε ht hc hgap hy (show (0:ℝ) ∈ Icc 0 t from ⟨le_rfl,ht.1⟩)
    rw [zero_sub] at hh'
    exact hh'
  have hcost := pow_nonneg (zero_le_one.trans (cost_one ε S)) m
  have ha := hg j y v
  have hw := weight_pos ε T 0 y v
  have hp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (bracket_pos y).le hh m) hB) hw.le
  refine (shear_jet (q.data.rapid j).smooth ε
    (show |-t| ≤ S by rw [abs_neg,abs_of_nonneg ht.1]; exact ht.2) m (x,v)).trans
    ((mul_le_mul_of_nonneg_left (ha.trans hp) hcost).trans ?_)
  unfold y
  rw [weight_initial,mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (pow_nonneg (bracket_pos _).le _)) (weight_pos ..).le)
  exact le_of_eq (by ring)

/-- One iteration in the spatially weighted norm on the interior. -/
theorem inside_step (hε : 0 < ε) (hT : 0 ≤ T) (ht : t ∈ Icc 0 S) (h : Estimates ε T S C)
    (hc : 0 < c) (hgap : 2*c ≤ (T-S)/ε) (hy : ‖Y ε T t x v‖ ≤ c * bracket v)
    (hm : 0 < m) (hA : 0 ≤ A) (hD : A ≤ D)
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ j, Ordinary ε T 0 (q.g j) m B)
    (hd : cost ε S ^ m * (B * interiorFactor ε S c ^ m) ≤ D)
    (n : ℕ) (ha : ∀ i < m, ∀ s ∈ Icc 0 S, Ordinary ε T s (q.P n) i A)
    (hK : K = ordinaryRate ε S C c m A) (hK' : 0 ≤ K)
    (hi : ∀ s ∈ Icc 0 S, Ordinary ε T s (q.P n) m (D * Mild.clock T K s)) :
    ‖jet m (q.P (n+1)) t (x,v)‖ ≤ D * Mild.clock T K t * bracket x ^ m * weight ε T t x v := by
  have hh := q.derivative_add n m ht (ordinary x) v
  simp only [ordinary_jet] at hh
  have hg' := q.inside_free hε ht hc hgap hy hB hg hd (q.index n)
  have hs := q.inside_source hε ht h hc hgap hy hm hA hD n ha hK hK' hi
  have hi' := ordinary_budget hT (q.rhs_slab n) ht ε x v m _ K hs
  exact hh.trans ((add_le_add hg' hi').trans_eq (by ring))

end Scheme
end BoltzmannBlowup.Fluid.Classical
