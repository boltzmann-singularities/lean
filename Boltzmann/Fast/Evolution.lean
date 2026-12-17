module

public import Boltzmann.Fast.Slide
public import Boltzmann.Fast.Differentiate

/-!
# The differentiated equation through time one

The recurrence at the end of §5 has the same nonlinear term for f and
for f minus the free profile. `Evolution` represents either equation.
Each induction step uses only bounds for the preceding time orders.

Equation (1.3) (`eq:approx`).
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory

/-- The time derivative within a general time domain. -/
def withinD (S : Set ℝ) (i : ℕ) (f : Gas) : Gas :=
  fun t x v => iteratedDerivWithin i (fun u => f u x v) S t

/-- At order zero the derivative is the profile itself. -/
@[simp] theorem withinD_zero (S : Set ℝ) (f : Gas) : withinD S 0 f = f := by
  funext t x v
  simp [withinD]

/-- Specialisation to the time domain in the main theorem. -/
theorem withinD_slab (i : ℕ) (f : Gas) : withinD (Icc 0 2) i f = slabD i f := rfl

/-- The Leibniz sum of collision terms at time order n, including the
boundary points of S. -/
def nonlinear (S : Set ℝ) (γ : ℝ) (μ : Measure ℝ) (F : Gas) (n : ℕ) : Gas :=
  ∑ i ∈ Finset.range (n + 1),
    (n.choose i : ℝ) • pair γ μ (withinD S (n - i) F) (withinD S i F)

/-- Zeroth term in the recursion. -/
@[simp] theorem nonlinear_zero (S : Set ℝ) (γ : ℝ) (μ : Measure ℝ) (F : Gas) :
    nonlinear S γ μ F 0 = pair γ μ F F := by simp [nonlinear]

/-- The pure time derivative recurrence through order n. F is the input
in both factors of Q, and f is the profile being differentiated. -/
structure Evolution (S : Set ℝ) (γ : ℝ) (μ : Measure ℝ) (F f : Gas) (n : ℕ) : Prop where
  /-- Joint phase regularity at every time order up to n. -/
  jets : ∀ i ≤ n, Jets S (withinD S i f)
  /-- All these time derivatives exist. -/
  time : ∀ i < n, TimeOn S (withinD S i f) (withinD S (i + 1) f)
  /-- The differentiated equation. -/
  equation : ∀ i < n, ∀ t ∈ S,
    withinD S (i + 1) f t = (nonlinear S γ μ F i - drift (withinD S i f)) t

variable {a b p γ s t : ℝ} {S : Set ℝ} {N : Bool} {μ : Measure ℝ}
  {F f g f' g' : Gas} {n : ℕ}

/-- Starting point for the time induction. -/
theorem evolution_zero (F : Gas) (γ : ℝ) (μ : Measure ℝ) (h : Jets S f) :
    Evolution S γ μ F f 0 := by
  refine ⟨fun i hi => ?_, fun i h => by omega, fun i h => by omega⟩
  obtain rfl : i = 0 := by omega
  rwa [withinD_zero]

/-- The regularity needed on the closed slab for the estimate and the
subsequent analysis of the singular derivative. -/
theorem Evolution.phaseRegular (hf : Evolution (Icc 0 2) γ μ F f n) :
    PhaseRegular n f := by
  refine ⟨fun x v => ?_, fun i hi => (hf.jets i hi).smooth,
    fun i hi => (hf.jets i hi).tensor⟩
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiffOn_Icc (by norm_num))]
  exact ⟨fun i hi => (hf.jets i hi).continuous.time x v,
    fun i hi t ht => (hf.time i hi t ht x v).differentiableWithinAt⟩

variable (L : AngularLaw s N)

/-- Product rule for a pair, extending to both endpoints. -/
theorem time_pair (hp : Parameters p γ s N)
    (hf : JetDecay (Icc a b) (residue p γ s) f)
    (hg : JetDecay (Icc a b) (residue p γ s) g)
    (hf' : JetDecay (Icc a b) (residue p γ s) f')
    (hg' : JetDecay (Icc a b) (residue p γ s) g')
    (h₁ : TimeOn (Icc a b) f f') (h₂ : TimeOn (Icc a b) g g') :
    TimeOn (Icc a b) (pair γ L.μ f g) (pair γ L.μ f' g + pair γ L.μ f g') := by
  refine timeOn_across_one (joint_pair L hp hf hg)
    (ContinuousOn.add (joint_pair L hp hf' hg) (joint_pair L hp hf hg')) ?_
  intro t ht _ x v
  let z := fun u : ℝ => (u, x, v)
  have hz : Tendsto z (𝓝 t) (𝓝[Icc a b ×ˢ univ] (z t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(show Continuous z by unfold z; fun_prop).continuousAt, ?_⟩
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact ⟨hu, mem_univ _⟩
  refine hasDerivAt_pair_path (z := z) (a := t) L hp hf hg hf' hg'
    ⟨Ioo_subset_Icc_self ht, mem_univ _⟩ hz ?_ ?_
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu w
    exact h₁.interior hu x (v + w)
  · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu w
    exact h₂.interior hu x (v + w)

/-- Joint continuity of all phase derivatives of the binomial sum. -/
theorem jets_nonlinear (hp : Parameters p γ s N)
    (hD : ∀ i ≤ n, JetDecay S (residue p γ s) (withinD S i F)) :
    Jets S (nonlinear S γ L.μ F n) := by
  refine jets_sum fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact (jets_pair L hp (hD _ (Nat.sub_le _ _)) (hD i (by omega))).smul _

/-- One step of the binomial product rule, including the time boundaries. -/
theorem time_nonlinear (hp : Parameters p γ s N)
    (hD : ∀ i ≤ n + 1, JetDecay (Icc a b) (residue p γ s) (withinD (Icc a b) i F))
    (hT : ∀ i < n + 1, TimeOn (Icc a b) (withinD (Icc a b) i F) (withinD (Icc a b) (i + 1) F)) :
    TimeOn (Icc a b) (nonlinear (Icc a b) γ L.μ F n)
      (nonlinear (Icc a b) γ L.μ F (n + 1)) := by
  intro t ht x v
  let D (i : ℕ) := withinD (Icc a b) i F
  let φ (i : ℕ) := pair γ L.μ (D (n + 1 - i)) (D i) t x v
  simp only [nonlinear, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← binomial_succ n φ]
  refine HasDerivWithinAt.fun_sum
    (A := fun i u => (n.choose i : ℝ) * pair γ L.μ (D (n - i)) (D i) u x v) ?_
  intro i hi
  rw [Finset.mem_range] at hi
  unfold φ
  rw [show n + 1 - i = n - i + 1 by omega, Nat.add_sub_add_right]
  exact (time_pair L hp (hD (n - i) (by omega)) (hD i (by omega))
    (hD _ (by omega)) (hD _ (by omega)) (hT _ (by omega)) (hT i hi) t ht x v).const_mul _

/-- The next derivative is exactly the expression prescribed by the
transport equation. No prior time differentiability of that order is used. -/
theorem Evolution.next (hp : Parameters p γ s N)
    (h : Evolution (Icc a b) γ L.μ F f n)
    (hE : Evolution (Icc a b) γ L.μ F F n)
    (hD : ∀ i ≤ n, JetDecay (Icc a b) (residue p γ s) (withinD (Icc a b) i F))
    (h₀ : Along a b γ L.μ F f) :
    TimeOn (Icc a b) (withinD (Icc a b) n f)
      (nonlinear (Icc a b) γ L.μ F n - drift (withinD (Icc a b) n f)) := by
  cases n with
  | zero =>
    have hf := h.jets 0 le_rfl
    have hq := (jets_nonlinear L hp hD).continuous
    rw [withinD_zero] at hf
    rw [nonlinear_zero] at hq
    rw [nonlinear_zero, withinD_zero]
    exact h₀.time hf hq
  | succ n =>
    have hd := time_nonlinear L hp hD hE.time
    have hv := (h.time n (by omega)).drift (h.jets n (by omega)) (h.jets (n + 1) le_rfl)
    intro t ht x v
    have he (u) (hu : u ∈ Icc a b) := congrFun (congrFun
      (h.equation n (by omega) u hu) x) v
    exact ((hd t ht x v).sub (hv t ht x v)).congr he (he t ht)

/-- The step in the regularity induction on every nondegenerate closed
subinterval. It applies both to the solution and to its nonlinear error. -/
theorem Evolution.succ (hp : Parameters p γ s N) (hab : a < b)
    (h : Evolution (Icc a b) γ L.μ F f n)
    (hE : Evolution (Icc a b) γ L.μ F F n)
    (hD : ∀ i ≤ n, JetDecay (Icc a b) (residue p γ s) (withinD (Icc a b) i F))
    (h₀ : Along a b γ L.μ F f) :
    Evolution (Icc a b) γ L.μ F f (n + 1) := by
  have hd := h.next L hp hE hD h₀
  have he (t) (ht : t ∈ Icc a b) : withinD (Icc a b) (n + 1) f t =
      (nonlinear (Icc a b) γ L.μ F n - drift (withinD (Icc a b) n f)) t := by
    funext x v
    rw [withinD, iteratedDerivWithin_succ]
    exact (hd t ht x v).derivWithin (uniqueDiffOn_Icc hab t ht)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact ((jets_nonlinear L hp hD).sub (h.jets n le_rfl).drift).congr
        fun t ht => (he t ht).symm
    · exact h.jets i (by omega)
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
    · intro t ht x v
      rw [he t ht]
      exact hd t ht x v
    · exact h.time i hi
  · intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi
    · exact he
    · exact h.equation i hi

end Boltzmann.Fast
