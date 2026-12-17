module

public import Boltzmann.Fast.Decay

/-!
# Joint regularity and translation derivatives of the collision operator

For §5 we use a Galilean translation to fix the output velocity at zero,
then apply the common integrable majorant. The result covers both time
derivatives and ordinary phase translations at all six coordinates.

Section 5 (`sec:limit`). See `Fast.Pairs.jets` and `Fast.jets_pair`.
-/

@[expose] public section
noncomputable section
namespace Boltzmann.Fast

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- The collision operator acting on two space-time profiles. -/
def pair (γ : ℝ) (μ : Measure ℝ) (f g : Gas) : Gas :=
  fun t x v => collision γ μ (f t x) (g t x) v

/-- A formula with fixed output velocity. -/
theorem pair_eq (γ : ℝ) (μ : Measure ℝ) (f g : Gas) (z : ℝ × Vel × Vel) :
    jointGas (pair γ μ f g) z = collision γ μ (view f z) (view g z) 0 :=
  collision_shift _ _ _ _ _

variable {S : Set ℝ} {p γ s : ℝ} {N : Bool} {f g f' g' : Gas}
variable (L : AngularLaw s N)

/-- Continuity of the collision term in all three variables. -/
theorem joint_pair (hp : Parameters p γ s N)
    (hf : JetDecay S (residue p γ s) f) (hg : JetDecay S (residue p γ s) g) :
    Joint S (pair γ L.μ f g) := by
  intro z hz
  obtain ⟨M, hM⟩ := hf.shifted (residue_pos hp).le hz
  obtain ⟨D, hD⟩ := hg.shifted (residue_pos hp).le hz
  change Tendsto _ _ _
  simp only [show jointGas (pair γ L.μ f g) = _ from funext (pair_eq γ L.μ f g)]
  exact tendsto_pair L hp hM hD (fun w => hf.continuous.view w z hz)
    (fun w => hg.continuous.view w z hz)

/-- Differentiation for any fixed path whose translated inputs have
derivatives with the indicated regularity. -/
theorem hasDerivAt_pair_path (hp : Parameters p γ s N)
    (hf : JetDecay S (residue p γ s) f) (hg : JetDecay S (residue p γ s) g)
    (hf' : JetDecay S (residue p γ s) f') (hg' : JetDecay S (residue p γ s) g')
    {z : ℝ → ℝ × Vel × Vel} {a : ℝ} (ha : z a ∈ S ×ˢ univ)
    (hz : Tendsto z (𝓝 a) (𝓝[S ×ˢ univ] (z a)))
    (hdf : ∀ᶠ b in 𝓝 a, ∀ w, HasDerivAt (fun u => view f (z u) w) (view f' (z b) w) b)
    (hdg : ∀ᶠ b in 𝓝 a, ∀ w, HasDerivAt (fun u => view g (z u) w) (view g' (z b) w) b) :
    HasDerivAt (fun b => jointGas (pair γ L.μ f g) (z b))
      (jointGas (pair γ L.μ f' g) (z a) + jointGas (pair γ L.μ f g') (z a)) a := by
  obtain ⟨M, hM⟩ := hf.shifted (residue_pos hp).le ha
  obtain ⟨D, hD⟩ := hg.shifted (residue_pos hp).le ha
  obtain ⟨M', hM'⟩ := hf'.shifted (residue_pos hp).le ha
  obtain ⟨D', hD'⟩ := hg'.shifted (residue_pos hp).le ha
  have h₁ := (hz.eventually hM).and ((hz.eventually hM').and hdf)
  have h₂ := (hz.eventually hD).and ((hz.eventually hD').and hdg)
  obtain ⟨I, hI, ho, ha'⟩ := mem_nhds_iff.mp (h₁.and h₂)
  simp only [pair_eq]
  exact hasDerivAt_pair L hp
    (show Path _ M M' I (fun u => view f (z u)) (fun u => view f' (z u)) from
      ⟨fun _ hu => (hI hu).1.1, fun _ hu => (hI hu).1.2.1, fun _ hu => (hI hu).1.2.2⟩)
    (show Path _ D D' I (fun u => view g (z u)) (fun u => view g' (z u)) from
      ⟨fun _ hu => (hI hu).2.1, fun _ hu => (hI hu).2.2.1, fun _ hu => (hI hu).2.2.2⟩)
    ho ha'

/-- A phase translation of the reference point translates both velocity inputs. -/
theorem Jets.hasDerivAt_view (hf : Jets S f) {t : ℝ} (ht : t ∈ S)
    (i : PhaseIndex) (z : Vel × Vel) (a : ℝ) (w : Vel) :
    HasDerivAt (fun b => view f (t, z + b • phaseAxis i) w)
      (view (Fast.axis i f) (t, z + a • phaseAxis i) w) a := by
  have h := hasDerivAt_axis ((hf.smooth _ ht).differentiable (by simp))
    i (z.1, z.2 + w) a
  simpa only [view, atTime, Prod.fst_add, Prod.snd_add, Prod.snd_smul, Prod.fst_smul,
    add_right_comm z.2 w] using h

/-- Leibniz formula for a Cartesian phase direction. -/
theorem hasDerivAt_pair_axis (hp : Parameters p γ s N)
    (hf : JetDecay S (residue p γ s) f) (hg : JetDecay S (residue p γ s) g)
    (i : PhaseIndex) {t : ℝ} (ht : t ∈ S) (z : Vel × Vel) (a : ℝ) :
    HasDerivAt (fun b => atTime (pair γ L.μ f g) t (z + b • phaseAxis i))
      (atTime (pair γ L.μ (axis i f) g + pair γ L.μ f (axis i g)) t
        (z + a • phaseAxis i)) a := by
  let y : ℝ → ℝ × Vel × Vel := fun b => (t, z + b • phaseAxis i)
  have hy : Tendsto y (𝓝 a) (𝓝[S ×ˢ univ] (y a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(show Continuous y by unfold y; fun_prop).continuousAt,
      Eventually.of_forall fun _ => ⟨ht, mem_univ _⟩⟩
  have H := hasDerivAt_pair_path (z := y) (a := a) L hp hf hg (hf.axis i) (hg.axis i)
    ⟨ht, mem_univ _⟩ hy (Eventually.of_forall (hf.hasDerivAt_view ht i z))
      (Eventually.of_forall (hg.hasDerivAt_view ht i z))
  exact H

/-- Finite sums of pairs with a prescribed class of inputs. -/
inductive Pairs (γ : ℝ) (μ : Measure ℝ) (S : Set ℝ) (A : Gas → Prop) : Gas → Prop where
  /-- A single bilinear term. -/
  | one {f g : Gas} : A f → A g → Pairs γ μ S A (pair γ μ f g)
  /-- The two terms in the product rule. -/
  | add {f g : Gas} : Pairs γ μ S A f → Pairs γ μ S A g → Pairs γ μ S A (f + g)
  /-- An arbitrary extension off the time domain. -/
  | congr {f g : Gas} : Pairs γ μ S A f → (∀ t ∈ S, f t = g t) → Pairs γ μ S A g

/-- Continuity of all phase derivatives, with the finite-sum identities
kept so that stronger velocity weights can be recovered afterwards. -/
theorem Pairs.jets (hp : Parameters p γ s N) {A : Gas → Prop}
    (hA : ∀ {g}, A g → JetDecay S (residue p γ s) g)
    (hd : ∀ {g}, A g → ∀ i, A (axis i g)) (hf : Pairs γ L.μ S A f) :
    Jets S f ∧ ∀ I, Pairs γ L.μ S A (chain I f) := by
  refine jets_from_lines (Pairs γ L.μ S A) ?_ (fun h => h.congr) ?_ hf
  · intro g hg
    induction hg with
    | one h k => exact joint_pair L hp (hA h) (hA k)
    | add _ _ ih ik => exact ContinuousOn.add ih ik
    | congr _ he ih =>
      exact ContinuousOn.congr ih fun z hz =>
        congrFun (congrFun (he z.1 hz.1).symm z.2.1) z.2.2
  · intro g hg i
    induction hg with
    | one h k =>
      exact ⟨_, (Pairs.one (hd h i) k).add (.one h (hd k i)),
        fun _ ht => hasDerivAt_pair_axis L hp (hA h) (hA k) i ht⟩
    | add _ _ ih ik =>
      obtain ⟨u, hu, hd₁⟩ := ih
      obtain ⟨v, hv, hd₂⟩ := ik
      exact ⟨u + v, hu.add hv, fun t ht z a => (hd₁ t ht z a).add (hd₂ t ht z a)⟩
    | congr _ he ih =>
      obtain ⟨u, hu, hd₁⟩ := ih
      refine ⟨u, hu, fun t ht z a => ?_⟩
      simpa only [atTime, he t ht] using hd₁ t ht z a

/-- Every derivative of Q is smooth in phase and jointly continuous. -/
theorem jets_pair (hp : Parameters p γ s N)
    (hf : JetDecay S (residue p γ s) f) (hg : JetDecay S (residue p γ s) g) :
    Jets S (pair γ L.μ f g) :=
  (Pairs.jets L hp (A := JetDecay S (residue p γ s)) (fun h => h)
    (fun h => h.axis) (.one hf hg)).1

end Boltzmann.Fast
