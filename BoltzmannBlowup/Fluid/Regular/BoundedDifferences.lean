module

public import BoltzmannBlowup.Fluid.Regular.DifferenceSource

/-!
# Uniform mixed differences of the regular solution

The estimate on the source in `sec:regular` is linear in the highest
mixed difference. Fixing an arbitrary list of increments lets us apply
the integral bound to this single difference, including when some
increments vanish. Strong induction yields all orders uniformly over the
prepared family.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open BoltzmannBlowup.Regular (diff diff_add diff_integral diff_gross)

namespace BoltzmannBlowup.Fluid.Regular

/-- A bound on the mixed differences of order n, uniform in the index
and time, for all increments in the unit ball. -/
def DifferenceBound {ι : Type*} (S : ℝ) (F : ι → Material) (n : ℕ) (C : ℝ) : Prop :=
  ∀ i t, t ∈ Icc 0 S → ∀ l : List Phase, Short l → l.length = n →
    ∀ z, |diff (F i t) l z| ≤ C * steps l

/-- Uniform regularity class expressed in terms of mixed differences. -/
structure SmoothBounds {ι : Type*} (S : ℝ) (F : ι → Material) : Prop where
  /-- Joint continuity in time and the initial phase point. -/
  cont : ∀ i, ContinuousOn (Function.uncurry (F i)) (Icc 0 S ×ˢ univ)
  /-- All orders of finite differences with their natural scaling. -/
  estimates : ∀ n, ∃ C : ℝ, 0 ≤ C ∧ DifferenceBound S F n C

variable {ι : Type*} {S : ℝ} {F : ι → Material}

/-- Increasing the constant preserves the mixed difference estimate. -/
theorem differenceBound_monotone (S : ℝ) (F : ι → Material) (n : ℕ) :
    Monotone (DifferenceBound S F n) :=
  fun _ _ h ha i t ht l hl hn z =>
    (ha i t ht l hl hn z).trans (mul_le_mul_of_nonneg_right h (steps_nonneg l))

/-- Uniform estimate up to any fixed order. -/
theorem SmoothBounds.through (hf : SmoothBounds S F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ n, DifferenceBound S F m C := by
  obtain ⟨A,hA,h⟩ := finite_bound (n := n+1) (differenceBound_monotone S F)
    (fun m _ => hf.estimates m)
  exact ⟨A,hA,fun m hm => h _ (Nat.lt_succ_of_le hm)⟩

variable {ε B : ℝ} {d : Gas}

private theorem Sample.propagate_difference (q : Sample ε S B d)
    {n : ℕ} {L K A : ℝ} (hB : 0 ≤ B) (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hL : B ≤ L)
    (hn : ∀ j < n, DifferenceBound S (fun q : Sample ε S B d => q.H) j L)
    (hsrc : ∀ (t : ℝ) (F : Phase → ℝ) (l : List Phase) (D : ℝ),
      Short l → l.length = n → Continuous F → DiffAt l L D F →
      ∀ z, |diff (source ε t F) l z| ≤ K * (D + steps l))
    (l : List Phase) (hl : Short l) (hlen : l.length = n)
    (h₀ : ∀ z, |diff (start ε (d q.a)) l z| ≤ A * steps l) :
    ∀ t ∈ Icc 0 S, ∀ z,
      |diff (q.H t) l z| ≤ (2*(A * steps l)+steps l) * Real.exp (2*K*S) := by
  have hsteps := steps_nonneg l
  refine absorb_bound (F := fun t z => |diff (q.H t) l z|) (mul_nonneg hA hsteps)
    hsteps hK ⟨2^l.length * B,by positivity,?_⟩ ?_
  · intro t ht z
    exact diff_gross _ _ hl _ (fun _ _ => q.mild.bound t ht _)
  intro D hD hd t ht z
  have hi (w : Phase) : IntegrableOn (fun s => source ε s (q.H s) w) (Icc 0 t) :=
    ((continuousOn_source_time ε w q.mild.cont q.mild.bound).mono
      (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc
  rw [funext (q.mild.equation t ht),diff_add,
    diff_integral (F := fun s => source ε s (q.H s)) hi]
  refine (abs_add_le _ _).trans (add_le_add (h₀ _) (integral_exp_bound
    (add_nonneg hD hsteps) ht.1 ?_))
  intro s hs
  have hs' : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
  have hb : DiffAt l L (D * Real.exp (2*K*s)) (q.H s) := by
    refine ⟨fun w => (q.mild.bound s hs' w).trans hL,?_,hd s hs'⟩
    intro b hb hn'
    exact hn b.length (hn'.trans_eq hlen) q s hs' b hb rfl
  refine (hsrc s _ _ _ hl hlen (continuous_slice q.mild.cont hs') hb z).trans ?_
  rw [add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (le_mul_of_one_le_right hsteps (Real.one_le_exp_iff.mpr
      (mul_nonneg (by positivity) hs.1))) _) hK

/-- All finite differences of the material field at the expected order,
with constants independent of the scalar parameter. -/
theorem DataCore.material_diffs (hp : DataCore ε d) (hB : 0 ≤ B) (S : ℝ) :
    SmoothBounds S (fun q : Sample ε S B d => q.H) := by
  refine ⟨fun q => q.mild.cont,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨D,hD,hd⟩ := finite_bound (differenceBound_monotone S
      (fun q : Sample ε S B d => q.H)) ih
    obtain ⟨A,hA,ha⟩ := hp.start_difference n
    obtain ⟨K,hK,hk⟩ := source_difference ε (B+D) n (add_nonneg hB hD)
    refine ⟨(2*A+1) * Real.exp (2*K*S),by positivity,fun q t ht l hl hn z => ?_⟩
    refine (q.propagate_difference hB hA hK (le_add_of_nonneg_right hD)
      (fun j hj => differenceBound_monotone _ _ j (le_add_of_nonneg_left hB)
        (hd _ hj)) hk l hl hn (ha q.a q.parameter l hl hn) t ht z).trans_eq ?_
    ring

/-- Propagation of differences with a Maxwellian lower bound on the data. -/
theorem Prepared.material_diffs (hp : Prepared ε d) (hB : 0 ≤ B) (S : ℝ) :
    SmoothBounds S (fun q : Sample ε S B d => q.H) :=
  hp.core.material_diffs hB S

end BoltzmannBlowup.Fluid.Regular
