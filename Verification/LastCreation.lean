import Std

/-! The abstract component argument for Embeddings/paths.tex.

A state records the labelled components still present. An elementary
addition is authorised on its old state. Monotonicity is needed only
in the downward direction. Reverse steps may discard any components
at once provided the old protected part stays present. -/
namespace Logic.LastCreation

variable {α : Type}
abbrev Family (α : Type) := α → Prop
abbrev Rule (α : Type) := Family α → α → Prop

def Sub (s t : Family α) := ∀ i, s i → t i
def put (s : Family α) (x : α) : Family α := fun y => y = x ∨ s y
def dropOne (s : Family α) (x : α) : Family α := fun y => y ≠ x ∧ s y
def Down (ok : Rule α) :=
  ∀ ⦃s t : Family α⦄, Sub s t → ∀ x, ok t x → ok s x

inductive Moves (ok : Rule α) (base : Family α) : Family α → Prop
  | start : Moves ok base base
  | add {s : Family α} {x : α} :
      Moves ok base s → ¬s x → ok s x → Moves ok base (put s x)
  | back {s t : Family α} :
      Moves ok base s → Sub base t → Sub t s → Moves ok base t

inductive Additions (ok : Rule α) (base : Family α) : Family α → Prop
  | start : Additions ok base base
  | add {s : Family α} {x : α} :
      Additions ok base s → ¬s x → ok s x → Additions ok base (put s x)

variable {ok : Rule α} {base s t : Family α} {x : α}

theorem Moves.keeps (p : Moves ok base s) : Sub base s := by
  induction p with
  | start => exact fun _ e => e
  | add _ _ _ ih => exact fun i e => Or.inr (ih i e)
  | back _ le _ _ => exact le

theorem Additions.moves (p : Additions ok base s) : Moves ok base s := by
  induction p with
  | start => exact .start
  | add _ h g ih => exact .add ih h g

theorem restore (h : s x) : put (dropOne s x) x = s := by
  funext y
  apply propext
  simp only [put,dropOne]
  by_cases hy : y = x
  · subst y
    simp [h]
  · simp [hy]

/-- The reverse scan can ask for any subfamily of the last state
that contains the protected initial family. -/
theorem trim (mono : Down ok) (p : Moves ok base s) (lo : Sub base t) (hi : Sub t s) :
    Additions ok base t := by
  induction p generalizing t with
  | start =>
    have eq : t = base := funext fun i => propext ⟨hi i,lo i⟩
    rw [eq]
    exact .start
  | back _ _ le ih =>
    exact ih lo (fun i h => le i (hi i h))
  | @add s x p fresh yes ih =>
    by_cases h : t x
    · have old : Sub base (dropOne t x) := by
        intro i mem
        refine ⟨?_,lo i mem⟩
        rintro rfl
        exact fresh (p.keeps _ mem)
      have sub : Sub (dropOne t x) s :=
        fun i a => (hi i a.2).resolve_left a.1
      have last := Additions.add (ih old sub) (x := x)
        (fun g => g.1 rfl) (mono sub _ yes)
      rw [restore h] at last
      exact last
    · apply ih lo
      intro i a
      rcases hi i a with rfl|b
      · exact False.elim (h a)
      · exact b

theorem last_creation (mono : Down ok) : Moves ok base s ↔ Additions ok base s :=
  ⟨fun p => trim mono p p.keeps (fun _ h => h), Additions.moves⟩

/-- If the reverse algorithm has an eligible component, taking that
choice preserves feasibility in both directions. -/
theorem greedy (mono : Down ok) (extra : s x) (outside : ¬base x)
    (eligible : ok (dropOne s x) x) :
    Additions ok base s ↔ Additions ok base (dropOne s x) := by
  constructor
  · intro p
    refine trim mono p.moves ?_ (fun _ a => a.2)
    intro i a
    refine ⟨?_,p.moves.keeps i a⟩
    rintro rfl
    exact outside a
  · intro p
    have last := Additions.add p (x := x) (fun h => h.1 rfl) eligible
    rw [restore extra] at last
    exact last

theorem cannot_stall (p : Additions ok base s) (ne : s ≠ base) :
    ∃ x, s x ∧ ¬base x ∧ ok (dropOne s x) x := by
  cases p with
  | start => exact False.elim (ne rfl)
  | @add s x p fresh yes =>
    have eq : dropOne (put s x) x = s := by
      funext y
      apply propext
      by_cases h : y = x
      · subst y
        simp [dropOne,put,fresh]
      · simp [dropOne,put,h]
    refine ⟨x,.inl rfl,fun h => fresh (p.moves.keeps _ h),?_⟩
    rw [eq]
    exact yes

end Logic.LastCreation
