module

public import BoltzmannBlowup.Fluid.Energy.Jets

/-!
# Successive differentiation of phase fields

For `sec:regular` we will commute spatial derivatives through the
collision operator and through the primitive in free transport
coordinates. `Step` records one axial derivative and `Chain` records
successive derivatives. Only these one-dimensional derivatives are
required of an under-the-integral source.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BoltzmannBlowup.Fluid.Energy

/-- Scalar field on time and phase space. -/
abbrev Series := ℝ → Phase → ℝ

/-- Bounded and jointly continuous on the time strip. -/
structure Strip (S : ℝ) (q : Series) : Prop where
  /-- Joint continuity up to the endpoints. -/
  cont : ContinuousOn (Function.uncurry q) (Icc 0 S ×ˢ univ)
  /-- A uniform bound, used for dominated convergence. -/
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Icc 0 S, ∀ z, |q t z| ≤ K

/-- An axial derivative, including the two regularity assertions. -/
structure Step (S : ℝ) (i : Fin 3) (q r : Series) : Prop where
  /-- Regularity of the function. -/
  src : Strip S q
  /-- Regularity of the derivative. -/
  tgt : Strip S r
  /-- Derivative on an arbitrary line parallel to the chosen axis. -/
  deriv : ∀ t ∈ Icc 0 S, ∀ x v : Vel, ∀ s : ℝ,
    HasDerivAt (fun u : ℝ => q t (x + u • axis i, v)) (r t (x + s • axis i, v)) s

/-- Differentiation in a list of coordinate directions, read from right
to left as in `xJet`. -/
def Chain (S : ℝ) : List (Fin 3) → Series → Series → Prop
  | [], q, r => r = q ∧ Strip S q
  | i :: l, q, r => ∃ p, Chain S l q p ∧ Step S i p r

variable {S T c : ℝ} {p q r u v : Series} {i : Fin 3} {l : List (Fin 3)}
  {f : Gas} {A : ℝ}

/-- Continuity of each phase slice. -/
theorem Strip.slice (hq : Strip S q) {t : ℝ} (ht : t ∈ Icc 0 S) : Continuous (q t) :=
  hq.cont.comp_continuous (f := fun z : Phase => (t, z)) (by fun_prop)
    (fun _ => ⟨ht, mem_univ _⟩)

/-- Continuity of each velocity slice. -/
theorem Strip.velocity (hq : Strip S q) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Vel) :
    Continuous (atX (q t) x) :=
  (hq.slice ht).comp (show Continuous (fun v : Vel => (x, v)) by fun_prop)

/-- Scaling a bounded field. -/
theorem Strip.scale (hq : Strip S q) (c : ℝ) : Strip S (fun t z => c * q t z) := by
  obtain ⟨K, hK, hb⟩ := hq.bound
  refine ⟨hq.cont.const_mul _, |c| * K, by positivity, fun t ht z => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb t ht z) (abs_nonneg _)

/-- Sum of bounded fields. -/
theorem Strip.add (hq : Strip S q) (hr : Strip S r) : Strip S (fun t z => q t z + r t z) := by
  obtain ⟨K, hK, hb⟩ := hq.bound
  obtain ⟨L, hL, hc⟩ := hr.bound
  exact ⟨hq.cont.add hr.cont, K + L, add_nonneg hK hL,
    fun t ht z => (abs_add_le _ _).trans (add_le_add (hb t ht z) (hc t ht z))⟩

/-- Scaling commutes with axial differentiation. -/
theorem Step.scale (h : Step S i q r) (c : ℝ) :
    Step S i (fun t z => c * q t z) (fun t z => c * r t z) :=
  ⟨h.src.scale c, h.tgt.scale c, fun t ht x v s => (h.deriv t ht x v s).const_mul c⟩

/-- Addition commutes with axial differentiation. -/
theorem Step.add (h : Step S i q r) (k : Step S i u v) :
    Step S i (fun t z => q t z + u t z) (fun t z => r t z + v t z) :=
  ⟨h.src.add k.src, h.tgt.add k.tgt,
    fun t ht x w s => (h.deriv t ht x w s).add (k.deriv t ht x w s)⟩

/-- The empty chain is available for any bounded continuous field. -/
theorem Strip.nil (h : Strip S q) : Chain S [] q q := ⟨rfl, h⟩

/-- The source of every derivative chain is regular. -/
theorem Chain.src (h : Chain S l q r) : Strip S q := by
  induction l generalizing r with
  | nil => exact h.2
  | cons i l ih =>
    obtain ⟨p, hp, _⟩ := h
    exact ih hp

/-- The target of every derivative chain is regular. -/
theorem Chain.tgt (h : Chain S l q r) : Strip S r := by
  cases l with
  | nil => exact h.1.symm ▸ h.2
  | cons i l =>
    obtain ⟨_, _, hp⟩ := h
    exact hp.tgt

/-- Precompose a chain with one more derivative. -/
theorem Chain.snoc (hl : Chain S l p r) (h : Step S i q p) :
    Chain S (l ++ [i]) q r := by
  induction l generalizing r with
  | nil =>
    obtain ⟨rfl, _⟩ := hl
    exact ⟨q, h.src.nil, h⟩
  | cons j l ih =>
    obtain ⟨u, hu, hv⟩ := hl
    exact ⟨u, ih hu, hv⟩

/-- Scaling a chain of derivatives. -/
theorem Chain.scale (h : Chain S l q r) (c : ℝ) :
    Chain S l (fun t z => c * q t z) (fun t z => c * r t z) := by
  induction l generalizing r with
  | nil =>
    obtain ⟨rfl, hq⟩ := h
    exact (hq.scale c).nil
  | cons i l ih =>
    obtain ⟨p, hp, hr⟩ := h
    exact ⟨_, ih hp, hr.scale c⟩

/-- Sum of derivative chains of equal order. -/
theorem Chain.add (h : Chain S l q r) (k : Chain S l u v) :
    Chain S l (fun t z => q t z + u t z) (fun t z => r t z + v t z) := by
  induction l generalizing r v with
  | nil =>
    obtain ⟨rfl, hq⟩ := h
    obtain ⟨rfl, hu⟩ := k
    exact (hq.add hu).nil
  | cons i l ih =>
    obtain ⟨p, hp, hr⟩ := h
    obtain ⟨w, hw, hv⟩ := k
    exact ⟨_, ih hp hw, hr.add hv⟩

/-- Difference of derivative chains of equal order. -/
theorem Chain.sub (h : Chain S l q r) (k : Chain S l u v) :
    Chain S l (fun t z => q t z - u t z) (fun t z => r t z - v t z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (k.scale (-1))

/-- Control of the derivatives entails boundedness and joint continuity. -/
theorem Controlled.strip (hf : Controlled S f A) (hl : l.length ≤ 6) : Strip S (jet l f) := by
  obtain ⟨K, hK, hb⟩ := hf.bound l hl
  exact ⟨hf.xcont l hl, K, hK, fun t ht z => hb t ht z.1 z.2⟩

/-- Adding one spatial derivative to a jet. -/
theorem Controlled.step (hf : Controlled S f A) (hl : l.length < 6) (i : Fin 3) :
    Step S i (jet l f) (jet (i :: l) f) :=
  ⟨hf.strip hl.le, hf.strip hl, fun _ ht x v => jet_line (hf.regularSlice ht) l x v i⟩

/-- Each word of derivatives gives a chain from the zeroth jet. -/
theorem Controlled.chain (hf : Controlled S f A) (hl : l.length ≤ 6) :
    Chain S l (jet [] f) (jet l f) := by
  induction l with
  | nil => exact (hf.strip hl).nil
  | cons i l ih =>
    have h : l.length < 6 := hl
    exact ⟨_, ih h.le, hf.step h i⟩

end BoltzmannBlowup.Fluid.Energy
