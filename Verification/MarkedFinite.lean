import MarkedWords

/-!
Finite-table retractions and pointwise inverses. Finite does not assume
that only finitely many sizes are allowed. The set of natural maps is
finite, and each individual domain is finite.
-/
namespace Logic.Marked

def Listed (X : Type) : Prop := ∃ l : List X, ∀ x, x ∈ l

variable {A B : Type}

theorem count_le {l k : List A} (nd : l.Nodup) (e : ∀ x ∈ l, x ∈ k) :
    l.length ≤ k.length := by
  classical
  induction l generalizing k with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    obtain ⟨nx, nl⟩ := List.nodup_cons.mp nd
    have hx := e x (by simp)
    have a : ∀ y ∈ l, y ∈ k.erase x := by
      intro y hy
      have ne : y ≠ x := by intro h; subst y; contradiction
      exact (List.mem_erase_of_ne ne).mpr (e y (List.mem_cons_of_mem _ hy))
    have h := ih nl a
    have pos := List.length_pos_of_mem hx
    rw [List.length_erase_of_mem hx] at h
    rw [List.length_cons]
    omega

theorem missing (f : A → A) (h : Function.Injective f)
    (a : A) (miss : ∀ y, f y ≠ a) (n : Nat) :
    ∃ l : List A, l.Nodup ∧ l.length = n := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨l, nd, le⟩ := ih
    refine ⟨a :: l.map f, List.nodup_cons.mpr ⟨?_, ?_⟩, by simp [le]⟩
    · intro ha
      obtain ⟨y, _, hy⟩ := List.mem_map.mp ha
      exact miss y hy
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hn he => hn (h he)) nd

theorem finite_onto (small : Listed A) {f : A → A} (h : Function.Injective f) :
    Function.Surjective f := by
  intro x
  obtain ⟨l, hl⟩ := small
  apply Classical.byContradiction
  intro he
  obtain ⟨w, nd, e⟩ := missing f h x (fun y hy => he ⟨y, hy⟩) (l.length+1)
  have le := count_le nd (k := l) (fun y _ => hl y)
  omega

theorem inverse_of_onto (small : Listed A) {f : A → A} (h : Function.Surjective f) :
    ∃ g, pairwiseInv f g := by
  let g := fun x => Classical.choose (h x)
  have ri : ∀ x, f (g x) = x := fun x => Classical.choose_spec (h x)
  have gi : Function.Injective g := by
    intro x y e
    exact (ri x).symm.trans ((congrArg f e).trans (ri y))
  refine ⟨g, ri, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := finite_onto small gi x
  rw [ri]

theorem finite_injective (small : Listed A) {f : A → A} (h : Function.Surjective f) :
    Function.Injective f := by
  obtain ⟨g, _, e⟩ := inverse_of_onto small h
  intro x y eq
  exact (e x).symm.trans ((congrArg g eq).trans (e y))

theorem finite_factor (small : Listed A) (f g b : A → A)
    (h : Function.Surjective (fun x => f (g (b x)))) :
    ∃ k, pairwiseInv g k := by
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := h x
    exact ⟨g (b y), hy⟩
  apply inverse_of_onto small
  intro x
  obtain ⟨y, hy⟩ := h (f x)
  exact ⟨b y, finite_injective small hf hy⟩

theorem listed_subset (small : Listed A) (p : A → Prop) : Listed {x // p x} := by
  classical
  obtain ⟨l, e⟩ := small
  let select := fun x => if h : p x then some (⟨x,h⟩ : {x // p x}) else none
  refine ⟨l.filterMap select, ?_⟩
  intro x
  exact List.mem_filterMap.mpr ⟨x.val, e _, by simp [select, x.property]⟩

theorem listed_image (small : Listed A) (f : A → B) :
    Listed {y : B // ∃ x, f x = y} := by
  obtain ⟨l, h⟩ := small
  refine ⟨l.map (fun x => ⟨f x, x, rfl⟩), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := y.property
  exact List.mem_map.mpr ⟨x, h x, Subtype.ext hx⟩

theorem minimal_list (below : A → A → Prop)
    (refl : ∀ a, below a a) (trans : ∀ a b c, below a b → below b c → below a c)
    (l : List A) (start : A) :
    ∃ a, below a start ∧ ∀ x ∈ l, below x a → below a x := by
  classical
  induction l generalizing start with
  | nil => exact ⟨start, refl _, by simp⟩
  | cons b l ih =>
    by_cases h : below b start
    · obtain ⟨a, ha, hmin⟩ := ih b
      refine ⟨a, trans _ _ _ ha h, fun x hx e => ?_⟩
      rcases List.mem_cons.mp hx with rfl | h'
      · exact ha
      · exact hmin x h' e
    · obtain ⟨a, ha, hmin⟩ := ih start
      refine ⟨a, ha, fun x hx e => ?_⟩
      rcases List.mem_cons.mp hx with rfl | h'
      · exact False.elim (h (trans _ _ _ e ha))
      · exact hmin x h' e

end Logic.Marked
