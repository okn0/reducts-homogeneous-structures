import MarkedSweep

/-!
Eliminating one cut from an ordered list (Fusion/sweep.tex).
A mask records which points after the previous cut survive a restriction.
There is one more position than there are points, also on the empty chain.
-/
namespace Logic.Cut

open Logic.Marked

variable {A B : Type}

def count : List Bool → Nat
  | [] => 0
  | true::xs => count xs + 1
  | false::xs => count xs

def projectCut (mask : List Bool) (i : Nat) := count (mask.take i)

def sweep (f : Nat → A → A) : Nat → A → A
  | 0, x => f 0 x
  | n+1, x => f 0 (sweep (fun i => f (i+1)) n x)

def Idem (f : Nat → A → A) : Prop := ∀ i x, f i (f i x) = f i x

theorem absorb {f : Nat → A → A} (e : Idem f) (n : Nat) (x : A) :
    f 0 (sweep f n x) = sweep f n x := by
  cases n with
  | zero => simp only [sweep, e 0 x]
  | succ n => rw [sweep, e]

theorem restrict (ρ : A → B) (f : Nat → A → A) (g : Nat → B → B)
    (mask : List Bool) (e : Idem g)
    (compat : ∀ i, i ≤ mask.length → ∀ x, ρ (f i x) = g (projectCut mask i) (ρ x))
    (x : A) : ρ (sweep f mask.length x) = sweep g (count mask) (ρ x) := by
  induction mask generalizing f g with
  | nil => exact compat 0 (Nat.zero_le _) x
  | cons flag xs ih =>
    have first := compat 0 (Nat.zero_le _)
    change ∀ y, ρ (f 0 y) = g 0 (ρ y) at first
    rw [List.length_cons, sweep, first]
    cases flag with
    | false =>
      have hh : ∀ i, i ≤ xs.length → ∀ y,
          ρ (f (i+1) y) = g (projectCut xs i) (ρ y) := by
        intro i hi y
        exact compat (i+1) (Nat.succ_le_succ hi) y
      rw [ih _ g e hh, count, absorb e]
    | true =>
      have hh : ∀ i, i ≤ xs.length → ∀ y,
          ρ (f (i+1) y) = g (projectCut xs i + 1) (ρ y) := by
        intro i hi y
        exact compat (i+1) (Nat.succ_le_succ hi) y
      rw [ih _ (fun j => g (j+1)) (fun i => e (i+1)) hh, count, sweep]

theorem split (f : Nat → A → A) (n k : Nat) (le : k ≤ n) :
    ∃ a b : A → A, ∀ x, sweep f n x = a (f k (b x)) := by
  induction n generalizing f k with
  | zero =>
    have eq := Nat.eq_zero_of_le_zero le
    subst k
    exact ⟨id, id, fun _ => rfl⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨id, sweep (fun i => f (i+1)) n, fun _ => rfl⟩
    | succ k =>
      obtain ⟨a, b, h⟩ := ih (fun i => f (i+1)) k (Nat.le_of_succ_le_succ le)
      refine ⟨fun z => f 0 (a z), b, ?_⟩
      intro x
      rw [sweep, h]

theorem every_position (small : Listed A) (f : Nat → A → A)
    (n : Nat) (onto : Function.Surjective (sweep f n))
    (i : Nat) (hi : i ≤ n) : ∃ g, pairwiseInv (f i) g := by
  obtain ⟨a, b, h⟩ := split f n i hi
  apply finite_factor small a (f i) b
  intro x
  obtain ⟨y, e⟩ := onto x
  exact ⟨y, (h y).symm.trans e⟩

theorem forced_identity (small : Listed A) {f : Nat → A → A} (e : Idem f)
    (n : Nat) (onto : Function.Surjective (sweep f n))
    (i : Nat) (hi : i ≤ n) (x : A) : f i x = x := by
  obtain ⟨g, h, _⟩ := every_position small f n onto i hi
  have t := e i (g x)
  rw [h] at t
  exact t

def power (f : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => f (power f n x)

theorem invert_at_cut (small : Listed A) (f : Nat → A → A)
    (n m : Nat) (e : Idem (fun i => power (f i) (m+1)))
    (onto : Function.Surjective (sweep (fun i => power (f i) (m+1)) n))
    (i : Nat) (hi : i ≤ n) : pairwiseInv (f i) (power (f i) m) := by
  have h := forced_identity small e n onto i hi
  refine ⟨h, ?_⟩
  intro x
  have comm (k : Nat) : power (f i) k (f i x) = f i (power (f i) k x) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [power, ih]
  exact (comm m).trans (h x)

theorem quotient_support (ρ : A → B) (old new inv : A → A)
    (p : pairwiseInv old inv) (same : ∀ x, ρ (new x) = ρ (old x)) (x : A) :
    ρ (new (inv x)) = ρ x := by
  rw [same, p.1]

end Logic.Cut
