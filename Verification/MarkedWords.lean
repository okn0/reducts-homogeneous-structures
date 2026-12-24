import Std

/-!
Ordered products under restriction. Each arena i has a type of diagrams X i
and a type K i of templates (the input v together with the chosen W). A cut
is a restriction map. It may keep a template, clip W to a proper subset,
or drop one of the required D marks.
-/
namespace Logic.Marked

variable {I : Type} {X K : I → Type}

structure Geometry (X K : I → Type) where
  eqv : ∀ i, X i → X i → Prop
  refl : ∀ i x, eqv i x x
  symm : ∀ i x y, eqv i x y → eqv i y x
  trans : ∀ i x y z, eqv i x y → eqv i y z → eqv i x z
  rank : ∀ {i}, K i → Nat
  proper : ∀ {i}, K i → List (K i)
  lower : ∀ {i} {c d : K i}, d ∈ proper c → rank d < rank c
  keep : ∀ {i j}, (X i → X j) → K i → K j → Prop
  clip : ∀ {i j}, (X i → X j) → K i → K j → Prop
  drop : ∀ {i j}, (X i → X j) → K i → Prop
  same : ∀ {i j} {ρ : X i → X j} {c d}, keep ρ c d → rank c = rank d
  less : ∀ {i j} {ρ : X i → X j} {c d}, clip ρ c d → rank d < rank c

abbrev Maps (X K : I → Type) := ∀ i, K i → X i → X i

def pairwiseInv {Z : Type} (f g : Z → Z) : Prop :=
  (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x)

variable (G : Geometry X K)

def full {i : I} (c : K i) : List (K i) := G.proper c ++ [c]

structure Local (F : Maps X K) : Prop where
  moves : ∀ {i} (c : K i) x, G.eqv i x (F i c x)
  natural : ∀ {i j} {ρ : X i → X j} {c d}, G.keep ρ c d →
    ∀ x, ρ (F i c x) = F j d (ρ x)
  clipped : ∀ {i j} {ρ : X i → X j} {c d}, G.clip ρ c d →
    ∀ x, ρ (F i c x) = ρ x
  dropped : ∀ {i j} {ρ : X i → X j} {c}, G.drop ρ c →
    ∀ x, ρ (F i c x) = ρ x

def Units : Prop := ∀ F : Maps X K, Local G F →
    ∀ i (c : K i), ∃ g, pairwiseInv (F i c) g

inductive Trim {i j : I} (ρ : X i → X j) : List (K i) → List (K j) → Prop
  | nil : Trim ρ [] []
  | keep {c d cs ds} : G.keep ρ c d → Trim ρ cs ds → Trim ρ (c::cs) (d::ds)
  | clip {c d cs ds} : G.clip ρ c d → Trim ρ cs ds → Trim ρ (c::cs) ds
  | drop {c cs ds} : G.drop ρ c → Trim ρ cs ds → Trim ρ (c::cs) ds

structure Faces : Prop where
  kept : ∀ {i j} {ρ : X i → X j} {c d}, G.keep ρ c d →
    Trim G ρ (G.proper c) (G.proper d)
  clipped : ∀ {i j} {ρ : X i → X j} {c d}, G.clip ρ c d →
    Trim G ρ (G.proper c) (full G d)
  dropped : ∀ {i j} {ρ : X i → X j} {c}, G.drop ρ c →
    Trim G ρ (G.proper c) []

variable {G}

def word (F : Maps X K) {i : I} : List (K i) → X i → X i
  | [], x => x
  | c::cs, x => F i c (word F cs x)

theorem append (F : Maps X K) {i} (as bs : List (K i)) (x : X i) :
    word F (as ++ bs) x = word F as (word F bs x) := by
  induction as with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, word, ih]

theorem last (F : Maps X K) {i} (c : K i) (x : X i) :
    word F (full G c) x = word F (G.proper c) (F i c x) := by
  rw [full, append]
  rfl

theorem transport {F : Maps X K} (h : Local G F)
    {i j} {ρ : X i → X j} {cs ds} (t : Trim G ρ cs ds) (x : X i) :
    ρ (word F cs x) = word F ds (ρ x) := by
  induction t with
  | nil => rfl
  | keep k _ ih => rw [word, h.natural k, ih, word]
  | clip k _ ih => rw [word, h.clipped k, ih]
  | drop k _ ih => rw [word, h.dropped k, ih]

theorem admissible {F : Maps X K} (h : Local G F) {i} (cs : List (K i)) (x : X i) :
    G.eqv i x (word F cs x) := by
  induction cs with
  | nil => exact G.refl _ _
  | cons c cs ih => exact G.trans _ _ _ _ ih (h.moves c _)

theorem wordInv (unit : Units G) {F : Maps X K} (h : Local G F)
    {i} (cs : List (K i)) : ∃ g, pairwiseInv (word F cs) g := by
  induction cs with
  | nil => exact ⟨id, fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨a, ha, ha'⟩ := unit F h i c
    obtain ⟨b, hb, hb'⟩ := ih
    refine ⟨fun x => b (a x), ?_, ?_⟩
    · intro x
      rw [word, hb, ha]
    · intro x
      simp only [word, ha', hb']

theorem cancel (unit : Units G) {F : Maps X K} (h : Local G F)
    {i} (cs : List (K i)) (x y : X i) (e : word F cs x = word F cs y) : x = y := by
  obtain ⟨g, _, hg⟩ := wordInv unit h cs
  exact (hg x).symm.trans ((congrArg g e).trans (hg y))

theorem wordEq {F H : Maps X K} {i} (cs : List (K i)) (x : X i)
    (e : ∀ c ∈ cs, F i c = H i c) : word F cs x = word H cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [word, word, e c (by simp), ih (fun a ha => e a (List.mem_cons_of_mem _ ha))]

end Logic.Marked
