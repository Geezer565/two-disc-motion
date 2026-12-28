import Std

/-! The ordered-time step in the forced-direction argument. Work on the
    common good set of times. Directions excluded before localization
    can be left out of the occurrence relation. -/
namespace Locks

structure Clock (T : Type) where
  lt : T → T → Prop
  irr : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ a b, a = b ∨ lt a b ∨ lt b a
  dense : Nat → T
  between : ∀ {a b}, lt a b → ∃ i, lt a (dense i) ∧ lt (dense i) b

variable {T D U : Type} (C : Clock T) (occ : D → T → Prop)

def Split (d : D) (x : T) : Prop :=
  ∃ a b, occ d a ∧ occ d b ∧ C.lt a x ∧ C.lt x b

def Multiple (d : D) : Prop :=
  ∃ a b, occ d a ∧ occ d b ∧ a ≠ b

-- For each pair one localization interval contains all times of the
-- first direction and no time of the second direction.
def Local : Prop :=
  ∀ d e, d ≠ e → ∃ l r, (∀ a, occ d a → C.lt l a ∧ C.lt a r) ∧
                             (∀ b, occ e b → ¬ (C.lt l b ∧ C.lt b r))

theorem left_of (a b : T) (no : ¬ C.lt a b) : b = a ∨ C.lt b a := by
  rcases C.total a b with h|h|h
  · exact .inl h.symm
  · exact False.elim (no h)
  · exact .inr h

theorem separates_spans (h : Local C occ) {d e : D} (ne : d ≠ e)
    {a b x y : T} (ha : occ d a) (hb : occ d b) (hy : occ e y)
    (_hax : C.lt a x) (hxb : C.lt x b) (hyx : C.lt y x) : C.lt y a := by
  obtain ⟨l,r,H,N⟩ := h d e ne
  have notly : ¬ C.lt l y :=
    fun lt => N y hy ⟨lt, C.trans hyx (C.trans hxb (H b hb).2)⟩
  rcases left_of C l y notly with eq|lt
  · rw [eq]
    exact (H a ha).1
  · exact C.trans lt (H a ha).1

theorem unique_split (h : Local C occ) {d e : D} {x : T}
    (hd : Split C occ d x) (he : Split C occ e x) : d = e := by
  obtain ⟨a,b,ha,hb,hax,hxb⟩ := hd
  obtain ⟨p,q,hp,hq,hpx,hxq⟩ := he
  apply Classical.byContradiction
  intro ne
  have hpa := separates_spans C occ h ne ha hb hp hax hxb hpx
  have hap := separates_spans C occ h (Ne.symm ne) hp hq ha hpx hxq hax
  exact C.irr a (C.trans hap hpa)

theorem has_cut (d : D) (h : Multiple occ d) :
    ∃ i, Split C occ d (C.dense i) := by
  obtain ⟨a,b,ha,hb,ne⟩ := h
  rcases C.total a b with e|lt|gt
  · exact False.elim (ne e)
  · obtain ⟨i,l,r⟩ := C.between lt
    exact ⟨i,a,b,ha,hb,l,r⟩
  · obtain ⟨i,l,r⟩ := C.between gt
    exact ⟨i,b,a,hb,ha,l,r⟩

theorem countable_multiple (h : Local C occ) :
    ∃ code : {d // Multiple occ d} → Nat, ∀ d e, code d = code e → d = e := by
  let witness := fun d : {d // Multiple occ d} => has_cut C occ d.val d.property
  refine ⟨fun d => Classical.choose (witness d), ?_⟩
  intro d e eq
  change Classical.choose (witness d) = Classical.choose (witness e) at eq
  apply Subtype.ext
  have hd := Classical.choose_spec (witness d)
  rw [eq] at hd
  exact unique_split C occ h hd (Classical.choose_spec (witness e))

open scoped Classical in
theorem command_factors (h : Local C occ) (u : T → U) (base : U) :
    ∃ (F : D → U) (exceptions : Nat → Option D),
      ∀ d t, occ d t → u t = F d ∨ ∃ i, exceptions i = some d := by
  let F := fun d => if m : ∃ t, occ d t then u (Classical.choose m) else base
  let g := fun i => if m : ∃ d, Split C occ d (C.dense i)
                       then some (Classical.choose m) else none
  refine ⟨F, g, ?_⟩
  intro d t ht
  have h0 : ∃ s, occ d s := ⟨t,ht⟩
  by_cases m : Multiple occ d
  · obtain ⟨i, hi⟩ := has_cut C occ d m
    have hex : ∃ e, Split C occ e (C.dense i) := ⟨d,hi⟩
    right
    refine ⟨i, ?_⟩
    simp only [g, dif_pos hex]
    rw [unique_split C occ h (Classical.choose_spec hex) hi]
  · left
    have eq : t = Classical.choose h0 := by
      exact Classical.byContradiction fun ne =>
        m ⟨t, Classical.choose h0, ht, Classical.choose_spec h0, ne⟩
    simp only [F, dif_pos h0]
    exact congrArg u eq

end Locks
