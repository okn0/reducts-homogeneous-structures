import MarkedFinite

/-!
Minimal image for a finite monoid of natural maps. The sizes I range
over an arbitrary type. Evaluation at i is on a finite set P i.
-/
namespace Logic.Marked

variable {I : Type}

abbrev Endos (P : I → Type) := ∀ i, P i → P i

structure Tables (P : I → Type) where
  small : ∀ i, Listed (P i)
  valid : Endos P → Prop
  one : valid (fun _ x => x)
  mul : ∀ f g, valid f → valid g → valid (fun i x => f i (g i x))
  finite : Listed {f // valid f}

variable {P : I → Type} (S : Tables P)

abbrev Table := {f // S.valid f}

variable {S}

def comp (f g : Table S) : Table S :=
  ⟨_, S.mul f.val g.val f.property g.property⟩

def below (f g : Table S) : Prop := ∀ i x, ∃ y, g.val i y = f.val i x

theorem reflBelow (f : Table S) : below f f := fun _ x => ⟨x, rfl⟩

theorem transBelow (f g h : Table S) (x : below f g) (y : below g h) : below f h := by
  intro i z
  obtain ⟨t, ht⟩ := x i z
  obtain ⟨u, hu⟩ := y i t
  exact ⟨u, hu.trans ht⟩

theorem leftBelow (f g : Table S) : below (comp f g) f :=
  fun i x => ⟨g.val i x, rfl⟩

abbrev Image (f : Table S) (i : I) := {y : P i // ∃ x, f.val i x = y}

def project (f : Table S) (i) (x : P i) : Image f i := ⟨f.val i x, x, rfl⟩

def minimal (f : Table S) : Prop := ∀ g : Table S, below g f → below f g

theorem find_minimal (S : Tables P) : ∃ f : Table S, minimal f := by
  obtain ⟨l, hl⟩ := S.finite
  have start : Table S := ⟨_, S.one⟩
  obtain ⟨a, _, e⟩ := minimal_list below reflBelow transBelow l start
  exact ⟨a, fun x => e x (hl x)⟩

def within {a f : Table S} (h : below f a) (i) (y : Image a i) : Image a i :=
  ⟨f.val i y.val, h i y.val⟩

theorem onto_image {a f : Table S} (m : minimal a) (b : below f a) (i) :
    Function.Surjective (within b i) := by
  intro y
  obtain ⟨x, hx⟩ := y.property
  have c := m (comp f a) (transBelow _ _ _ (leftBelow _ _) b)
  obtain ⟨z, hz⟩ := c i x
  exact ⟨project a i z, Subtype.ext (hz.trans hx)⟩

theorem image_cancel {a : Table S} (m : minimal a) (i) (x y : P i)
    (hx : ∃ u, a.val i u = x) (hy : ∃ v, a.val i v = y)
    (e : a.val i x = a.val i y) : x = y := by
  have inj := finite_injective (listed_image (S.small i) (a.val i))
    (onto_image m (reflBelow a) i)
  have eq : (⟨x, hx⟩ : Image a i) = ⟨y, hy⟩ := inj (Subtype.ext e)
  exact congrArg Subtype.val eq

theorem retract (S : Tables P) :
    ∃ r : Table S, minimal r ∧ ∀ i x, r.val i (r.val i x) = r.val i x := by
  obtain ⟨a, m⟩ := find_minimal S
  let U := {f : Table S // below f a}
  let L : U → U := fun f => ⟨comp a f.val, leftBelow _ _⟩
  have mono : Function.Injective L := by
    intro f g e
    apply Subtype.ext
    apply Subtype.ext
    funext i x
    apply image_cancel m i _ _ (f.property i x) (g.property i x)
    exact congrArg (fun z : U => z.val.val i x) e
  have all := finite_onto (listed_subset S.finite (fun f => below f a)) mono
  obtain ⟨r, hr⟩ := all ⟨a, reflBelow a⟩
  have h (i) (x : P i) : a.val i (r.val.val i x) = a.val i x :=
    congrArg (fun z : U => z.val.val i x) hr
  refine ⟨r.val, ?_, ?_⟩
  · intro g hg
    exact transBelow _ _ _ r.property (m g (transBelow _ _ _ hg r.property))
  · intro i x
    exact image_cancel m i _ _ (r.property i _) (r.property i _) (h i (r.val.val i x))

theorem reduced_surj {r : Table S} (m : minimal r)
    (F : Endos (Image r))
    (natural : S.valid (fun i x => (F i (project r i x)).val)) (i) :
    Function.Surjective (F i) := by
  let t : Table S := ⟨_, natural⟩
  have sb : below t r := fun j x => (F j (project r j x)).property
  intro y
  obtain ⟨x, hx⟩ := y.property
  obtain ⟨z, hz⟩ := m t sb i x
  exact ⟨project r i z, Subtype.ext (hz.trans hx)⟩

theorem reduced_unit {r : Table S} (m : minimal r)
    (F : Endos (Image r))
    (natural : S.valid (fun i x => (F i (project r i x)).val)) (i) :
    ∃ g, pairwiseInv (F i) g :=
  inverse_of_onto (listed_image (S.small i) (r.val i)) (reduced_surj m F natural i)

end Logic.Marked
