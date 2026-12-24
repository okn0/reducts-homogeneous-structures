import MarkedWords

/-!
The conditional factorisation in Thomas/factor.tex. The geometry supplies
the cut lists. Units is the supported invertibility lemma, proved separately
in the paper. We do not require the lower products to preserve the guards.
-/
namespace Logic.Marked

variable {I : Type} {X K : I → Type} (G : Geometry X K)

structure Partial where
  guard : ∀ {i}, K i → X i → Prop
  val : Maps X K
  adm : ∀ {i} (c : K i) x, guard c x → G.eqv i x (val i c x)
  stable : ∀ {i j} {ρ : X i → X j} {c d}, G.keep ρ c d →
    ∀ x, guard c x ↔ guard d (ρ x)
  kept : ∀ {i j} {ρ : X i → X j} {c d}, G.keep ρ c d →
    ∀ x, guard c x → ρ (val i c x) = val j d (ρ x)
  face : ∀ {i j} {ρ : X i → X j} {c d}, G.clip ρ c d →
    ∀ x, guard c x → guard d (ρ x) ∧ ρ (val i c x) = val j d (ρ x)
  fixed : ∀ {i j} {ρ : X i → X j} {c}, G.drop ρ c →
    ∀ x, guard c x → ρ (val i c x) = ρ x

variable {G} (P : Partial G)

def Certified (F : Maps X K) (n : Nat) : Prop :=
  Local G F ∧ ∀ i (c : K i), G.rank c < n → ∀ x, P.guard c x →
    word F (full G c) x = P.val i c x

open Classical in
noncomputable def step (F : Maps X K) (n : Nat)
    (inv : Maps X K) : Maps X K :=
  fun i c x => if G.rank c = n ∧ P.guard c x then inv i c (P.val i c x) else F i c x

theorem factor_step (faces : Faces G) (unit : Units G)
    (F : Maps X K) (n : Nat) (hf : Certified P F n) :
    ∃ H : Maps X K, Certified P H (n+1) ∧
      ∀ i (c : K i), G.rank c < n → H i c = F i c := by
  classical
  have loc := hf.1
  let inv : Maps X K := fun _ c => Classical.choose (wordInv unit loc (G.proper c))
  have valid (i) (c : K i) : pairwiseInv (word F (G.proper c)) (inv i c) :=
    Classical.choose_spec (wordInv unit loc (G.proper c))
  let H := step P F n inv
  have untouched (i) (c : K i) (x : X i) (h : ¬(G.rank c = n ∧ P.guard c x)) :
      H i c x = F i c x := if_neg h
  have corrected (i) (c : K i) (x : X i) (h : G.rank c = n ∧ P.guard c x) :
      word F (G.proper c) (H i c x) = P.val i c x := by
    have e : H i c x = inv i c (P.val i c x) := if_pos h
    rw [e, (valid i c).1]
  have lower (i) (c : K i) (h : G.rank c < n) : H i c = F i c := by
    funext x
    exact untouched i c x (fun he => (Nat.ne_of_lt h) he.1)
  refine ⟨H, ⟨?_, ?_⟩, lower⟩
  · constructor
    · intro i c x
      by_cases h : G.rank c = n ∧ P.guard c x
      · have a := admissible loc (G.proper c) (H i c x)
        rw [corrected i c x h] at a
        exact G.trans _ _ _ _ (P.adm c x h.2) (G.symm _ _ _ a)
      · rw [untouched i c x h]
        exact loc.moves c x
    · intro i j ρ c d k x
      have eqn := G.same k
      have eqg := P.stable k x
      by_cases h : G.rank c = n ∧ P.guard c x
      · have h' : G.rank d = n ∧ P.guard d (ρ x) := ⟨eqn.symm.trans h.1, eqg.mp h.2⟩
        apply cancel unit loc (G.proper d)
        rw [← transport loc (faces.kept k), corrected i c x h, corrected j d (ρ x) h']
        exact P.kept k x h.2
      · have h' : ¬(G.rank d = n ∧ P.guard d (ρ x)) :=
          fun e => h ⟨eqn.trans e.1, eqg.mpr e.2⟩
        rw [untouched i c x h, untouched j d (ρ x) h']
        exact loc.natural k x
    · intro i j ρ c d k x
      by_cases h : G.rank c = n ∧ P.guard c x
      · obtain ⟨gd, e⟩ := P.face k x h.2
        have hl : G.rank d < n := h.1 ▸ G.less k
        apply cancel unit loc (full G d)
        rw [← transport loc (faces.clipped k), corrected i c x h, e, hf.2 j d hl (ρ x) gd]
      · rw [untouched i c x h]
        exact loc.clipped k x
    · intro i j ρ c k x
      by_cases h : G.rank c = n ∧ P.guard c x
      · have e := transport loc (faces.dropped k) (H i c x)
        rw [corrected i c x h, P.fixed k x h.2] at e
        exact e.symm
      · rw [untouched i c x h]
        exact loc.dropped k x
  · intro i c hc x hx
    have hsmall (a : K i) (ha : a ∈ G.proper c) : H i a = F i a :=
      lower i a (Nat.lt_of_lt_of_le (G.lower ha) (Nat.le_of_lt_succ hc))
    rw [last, wordEq _ _ hsmall]
    by_cases eq : G.rank c = n
    · exact corrected i c x ⟨eq, hx⟩
    · have hlt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hc) eq
      rw [lower i c hlt, ← last]
      exact hf.2 i c hlt x hx

theorem factor_bound (faces : Faces G) (unit : Units G) (n : Nat) :
    ∃ F : Maps X K, Certified P F n := by
  induction n with
  | zero =>
    refine ⟨fun _ _ x => x, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i c x; exact G.refl i x
    · intros; rfl
    · intros; rfl
    · intros; rfl
    · intro i c h; exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    obtain ⟨F, h⟩ := ih
    obtain ⟨H, h', _⟩ := factor_step P faces unit F n h
    exact ⟨H, h'⟩


noncomputable def chain (faces : Faces G) (unit : Units G) :
    (n : Nat) → {F : Maps X K // Certified P F n}
  | 0 => ⟨Classical.choose (factor_bound P faces unit 0),
           Classical.choose_spec (factor_bound P faces unit 0)⟩
  | n+1 =>
    let a := chain faces unit n
    let h := factor_step P faces unit a.val n a.property
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem frozen (faces : Faces G) (unit : Units G) {i} (c : K i) (m n : Nat)
    (h : G.rank c < m) (b : m ≤ n) :
    (chain P faces unit n).val i c = (chain P faces unit m).val i c := by
  induction b with
  | refl => rfl
  | @step n b ih =>
    let a := chain P faces unit n
    have e := factor_step P faces unit a.val n a.property
    exact ((Classical.choose_spec e).2 i c (Nat.lt_of_lt_of_le h b)).trans ih

theorem factorisation (faces : Faces G) (unit : Units G) :
    ∃ F : Maps X K, Local G F ∧
      ∀ i (c : K i) x, P.guard c x → word F (full G c) x = P.val i c x := by
  let F : Maps X K := fun i c => (chain P faces unit (G.rank c + 1)).val i c
  have permanent {i} (c : K i) (n : Nat) (h : G.rank c < n) :
      F i c = (chain P faces unit n).val i c :=
    (frozen P faces unit c _ _ (Nat.lt_succ_self _) h).symm
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i c x
    exact (chain P faces unit (G.rank c + 1)).property.1.moves c x
  · intro i j ρ c d k x
    rw [permanent c _ (Nat.lt_succ_self _),
        permanent d (G.rank c + 1) (by rw [G.same k]; exact Nat.lt_succ_self _)]
    exact (chain P faces unit _).property.1.natural k x
  · intro i j ρ c d k x
    exact (chain P faces unit (G.rank c + 1)).property.1.clipped k x
  · intro i j ρ c k x
    exact (chain P faces unit (G.rank c + 1)).property.1.dropped k x
  · intro i c x hx
    have e (d : K i) (hd : d ∈ full G c) :
        F i d = (chain P faces unit (G.rank c + 1)).val i d := by
      apply permanent
      rcases List.mem_append.mp hd with h | h
      · exact Nat.lt_succ_of_lt (G.lower h)
      · have t := List.mem_singleton.mp h
        exact t ▸ Nat.lt_succ_self _
    rw [wordEq _ _ e]
    exact (chain P faces unit _).property.2 i c (Nat.lt_succ_self _) x hx

end Logic.Marked
