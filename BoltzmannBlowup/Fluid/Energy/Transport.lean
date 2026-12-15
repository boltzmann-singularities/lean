module

public import BoltzmannBlowup.Fluid.Energy.Chain
public import BoltzmannBlowup.Fluid.Regular.Primitive
public import BoltzmannBlowup.Regularity.TimeFTC

/-!
# Commuting spatial derivatives through free transport

Section 2, `sec:regular`, takes the scalar product in free transport
coordinates. We first commute the spatial derivatives through the
characteristic primitive. This gives `Evolves.jet` with one-sided time
derivatives allowed at both endpoints.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

open BoltzmannBlowup.Fluid.Regular

/-- Pullback to free coordinates. -/
def follow (ε : ℝ) (q : Series) : Series :=
  fun t z => q t (freeX ε t z.1 z.2, z.2)

/-- A source equation along free trajectories. -/
def Evolves (ε S : ℝ) (f q : Series) : Prop :=
  ∀ t ∈ Icc 0 S, ∀ z,
    HasDerivWithinAt (fun s => follow ε f s z) (follow ε q t z) (Icc 0 S) t

variable {ε S : ℝ} {f g p q : Series} {i : Fin 3} {l : List (Fin 3)}

/-- Free coordinates preserve boundedness and continuity. -/
theorem Strip.following (h : Strip S f) (ε : ℝ) : Strip S (follow ε f) := by
  obtain ⟨K, hK, hb⟩ := h.bound
  refine ⟨?_, K, hK, fun t ht z => hb t ht _⟩
  exact h.cont.comp (s := Icc 0 S ×ˢ univ)
    (f := fun z : ℝ × Phase => (z.1, freeX ε z.1 z.2.1 z.2.2, z.2.2))
    (by unfold freeX; fun_prop) (fun _ hz => ⟨hz.1, mem_univ _⟩)

/-- Time continuity at a fixed phase point. -/
theorem Strip.time (h : Strip S f) (z : Phase) : ContinuousOn (fun s => f s z) (Icc 0 S) :=
  h.cont.comp (s := Icc 0 S) (f := fun s => (s, z)) (by fun_prop)
    (fun _ hs => ⟨hs, mem_univ _⟩)

/-- On a free line a spatial derivative remains a spatial derivative. -/
theorem Step.following (h : Step S i f g) (ε : ℝ) (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) :
    HasLineDerivAt ℝ (follow ε f t) (follow ε g t z) z (axis i, 0) := by
  have hd := h.deriv t ht (freeX ε t z.1 z.2) z.2 0
  simp only [zero_smul, add_zero] at hd
  unfold HasLineDerivAt follow
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero]
  have he (s : ℝ) : freeX ε t (z.1 + s • axis i) z.2 =
      freeX ε t z.1 z.2 + s • axis i := add_right_comm _ _ _
  simp only [he]
  exact hd

/-- Integral version of the source equation. -/
theorem Evolves.primitive (h : Evolves ε S f q) (hc : Strip S q)
    (t : ℝ) (ht : t ∈ Icc 0 S) (z : Phase) :
    follow ε f t z = follow ε f 0 z + ∫ u in Icc 0 t, follow ε q u z :=
  timeIntegral_of_derivWithin (f := fun s => follow ε f s z)
    ((hc.following ε).time z) (fun s hs => h s hs z) ht

/-- Recover an evolution from its primitive, including at the endpoints. -/
theorem evolves_of_primitive (hc : Strip S q)
    (h : ∀ t ∈ Icc 0 S, ∀ z, follow ε f t z =
      follow ε f 0 z + ∫ u in Icc 0 t, follow ε q u z) :
    Evolves ε S f q := by
  intro t ht z
  exact ((derivWithin_timeIntegral ((hc.following ε).time z) ht).const_add
    (follow ε f 0 z)).congr (fun s hs => h s hs z) (h t ht z)

/-- Differentiate a source equation in space, using the compact-line
domination for the time integral. -/
theorem Evolves.step (h : Evolves ε S f q) (hf : Step S i f g) (hq : Step S i q p) :
    Evolves ε S g p := by
  refine evolves_of_primitive hq.tgt ?_
  by_cases hs : 0 < S
  · exact BoltzmannBlowup.Regular.integral_phase_swap
      (F := follow ε f) (G := follow ε g) (U := follow ε q) (V := follow ε p)
      (h := (axis i, 0)) hs (hq.src.following ε).cont (hq.tgt.following ε).cont
      (h.primitive hq.src) (hf.following ε) (hq.following ε)
  · intro t ht z
    have ht' : t = 0 := le_antisymm (ht.2.trans (not_lt.mp hs)) ht.1
    rw [ht', integral_Icc_eq_integral_Ioc]
    simp

/-- Commutation of a spatial derivative chain with the full transport
equation. -/
theorem Evolves.jet {a : Gas} {A : ℝ} (h : Evolves ε S (Energy.jet [] a) q)
    (ha : Controlled S a A) (hl : l.length ≤ 6) (hc : Chain S l q p) :
    Evolves ε S (Energy.jet l a) p := by
  induction l generalizing p with
  | nil =>
    obtain ⟨rfl, _⟩ := hc
    exact h
  | cons i l ih =>
    obtain ⟨r, hr, hp⟩ := hc
    have h' : l.length < 6 := hl
    exact (ih h'.le hr).step (ha.step h' i) hp

end BoltzmannBlowup.Fluid.Energy
