import MarkedMinimum
import MarkedFactor

/-!
A marked operation can be swept over all placements. Across a restriction,
terms either match retained terms individually, or disappear. The sweep
condition below is about the lists of placements, not their invertibility.
-/
namespace Logic.Marked

variable {A B : Type}

inductive Trace (ρ : A → B) : List (A → A) → List (B → B) → Prop
  | nil : Trace ρ [] []
  | retain {f g fs gs} : (∀ x, ρ (f x) = g (ρ x)) →
      Trace ρ fs gs → Trace ρ (f::fs) (g::gs)
  | eraseTerm {f fs gs} : (∀ x, ρ (f x) = ρ x) →
      Trace ρ fs gs → Trace ρ (f::fs) gs

def run : List (A → A) → A → A
  | [], x => x
  | f::fs, x => f (run fs x)

theorem run_append (fs gs : List (A → A)) (x : A) :
    run (fs ++ gs) x = run fs (run gs x) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.cons_append, run, ih]

theorem run_cut {ρ : A → B} {fs gs} (h : Trace ρ fs gs) (x : A) :
    ρ (run fs x) = run gs (ρ x) := by
  induction h with
  | nil => rfl
  | retain e _ ih => rw [run, e, ih, run]
  | eraseTerm e _ ih => rw [run, e, ih]

variable {I : Type} {P K : I → Type} {S : Tables P} {r : Table S}
  (G : Geometry (Image r) K)

structure Sweep where
  cut : ∀ {i j}, (Image r i → Image r j) → Prop
  lift : ∀ F : Endos (Image r), (∀ i x, G.eqv i x (F i x)) →
    (∀ {i j} {ρ : Image r i → Image r j}, cut ρ → ∀ x, ρ (F i x) = F j (ρ x)) →
    S.valid (fun i x => (F i (project r i x)).val)
  placements : ∀ F, Local G F → ∀ i (c : K i),
    ∃ w : ∀ j, List (Image r j → Image r j),
      F i c ∈ w i ∧
      (∀ j f, f ∈ w j → ∀ x, G.eqv j x (f x)) ∧
      ∀ {j k} {ρ : Image r j → Image r k}, cut ρ → Trace ρ (w j) (w k)

variable {G}

theorem all_moves {i} (fs : List (Image r i → Image r i))
    (m : ∀ f, f ∈ fs → ∀ x, G.eqv i x (f x)) (x : Image r i) :
    G.eqv i x (run fs x) := by
  induction fs with
  | nil => exact G.refl _ _
  | cons f fs ih =>
    have a := ih (fun g h => m g (List.mem_cons_of_mem f h))
    exact G.trans _ _ _ _ a (m f (by simp) _)

theorem supported_units (m : minimal r) (sweep : Sweep G) : Units G := by
  intro F h i c
  obtain ⟨w, occurs, moves, cuts⟩ := sweep.placements F h i c
  have ht := sweep.lift (fun j => run (w j)) (fun j x => all_moves (w j) (moves j) x)
    (fun hρ x => run_cut (cuts hρ) x)
  have onto := reduced_surj m (fun j => run (w j)) ht i
  obtain ⟨a, b, e⟩ := List.append_of_mem occurs
  apply finite_factor (listed_image (S.small i) (r.val i)) (run a) (F i c) (run b)
  intro x
  obtain ⟨y, hy⟩ := onto x
  refine ⟨y, ?_⟩
  change run (w i) y = x at hy
  rw [e, run_append, run] at hy
  exact hy

theorem factor_of_sweep (m : minimal r) (sweep : Sweep G) (faces : Faces G)
    (p : Partial G) :
    ∃ F, Local G F ∧ ∀ i (c : K i) x, p.guard c x →
        word F (full G c) x = p.val i c x :=
  factorisation p faces (supported_units m sweep)

end Logic.Marked
