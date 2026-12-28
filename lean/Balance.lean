import Std

/-! Algebra of the crossing formula, allowing repeated crossings at
    the same point. T is any ordered additive group written additively.
    X may be pairs of actual and reference positions. -/
namespace Balance

class Value (T : Type) extends Add T, Sub T, LE T, OfNat T 0 where
  assoc : ∀ a b c : T, a+b+c = a+(b+c)
  comm : ∀ a b : T, a+b = b+a
  zero : ∀ a : T, a+0 = a
  subplus : ∀ a b : T, (a-b)+b = a
  refl : ∀ a : T, a ≤ a
  trans : ∀ {a b c : T}, a ≤ b → b ≤ c → a ≤ c
  anti : ∀ {a b : T}, a ≤ b → b ≤ a → a = b
  plus : ∀ {a b c d : T}, a ≤ b → c ≤ d → a+c ≤ b+d
  cancel : ∀ {a b c : T}, a+c ≤ b+c → a ≤ b

open Value
variable {T X : Type} [Value T]

structure Leg (X T : Type) where
  endpt : X
  potential : X → T
  excess : T

noncomputable def zeroF : X → T := fun _ => 0
noncomputable def active (l : List (Leg X T)) : X → T :=
  List.rec (motive := fun _ => X → T) zeroF (fun h _ _ => h.potential) l

-- excess is the test integral on the actual leg minus its value on
-- the corresponding candidate leg. The potential is the active form
-- evaluated on the difference of the two positions.
noncomputable def defect (x : X) (a : Leg X T) :=
  (a.excess + a.potential x) - a.potential a.endpt

noncomputable def jump (a : Leg X T) (l : List (Leg X T)) :=
  a.potential a.endpt - active l a.endpt

noncomputable def cost (l : List (Leg X T)) : T :=
  List.rec (motive := fun _ => T) 0 (fun a _ c => a.excess + c) l

noncomputable def defects (x : X) (l : List (Leg X T)) : T :=
  List.rec (motive := fun _ => X → T) (fun _ => 0)
    (fun a _ d y => defect y a + d a.endpt) l x

noncomputable def jumps (l : List (Leg X T)) : T :=
  List.rec (motive := fun _ => T) 0 (fun a r j => jump a r + j) l

theorem exchange (a b c d : T) : a+b+(c+d) = a+c+(b+d) := by
  rw [assoc, ← assoc b c, comm b c, assoc c b, ← assoc]

theorem step (a b c d : T) :
    (a-b)+(b-c)+(d+c) = a+d := by
  rw [assoc, comm d c, ← assoc (b-c), subplus, ← assoc, subplus]

theorem decompose (l : List (Leg X T)) (x : X) :
    defects x l + jumps l = cost l + active l x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    change defect x a + defects a.endpt l + (jump a l + jumps l) =
      a.excess + cost l + a.potential x
    rw [exchange, ih]
    unfold defect jump
    rw [step, assoc, comm (a.potential x), ← assoc]

theorem at_endpoints (l : List (Leg X T)) (x : X) (h : active l x = 0) :
    cost l = defects x l + jumps l := by
  rw [decompose, h, zero]

noncomputable def Valid (x : X) (l : List (Leg X T)) : Prop :=
  List.rec (motive := fun _ => X → Prop) (fun _ => True)
    (fun a r v y => a.potential a.endpt ≤ a.excess + a.potential y ∧
      active r a.endpt ≤ a.potential a.endpt ∧ v a.endpt) l x

theorem sub_nn {a b : T} (h : b ≤ a) : 0 ≤ a-b := by
  apply cancel (c := b)
  rw [subplus, comm 0, zero]
  exact h

theorem add_nn {a b : T} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by
  have h := plus ha hb
  rw [zero] at h
  exact h

theorem nonnegative (l : List (Leg X T)) (x : X) (h : Valid x l) :
    0 ≤ defects x l ∧ 0 ≤ jumps l := by
  induction l generalizing x with
  | nil => exact ⟨refl _, refl _⟩
  | cons a l ih =>
    change a.potential a.endpt ≤ a.excess + a.potential x ∧
      active l a.endpt ≤ a.potential a.endpt ∧ Valid a.endpt l at h
    have ht := ih a.endpt h.2.2
    change 0 ≤ defect x a + defects a.endpt l ∧ 0 ≤ jump a l + jumps l
    exact ⟨add_nn (sub_nn h.1) ht.1, add_nn (sub_nn h.2.1) ht.2⟩

theorem control (l : List (Leg X T)) (x : X) (h : Valid x l) (e : active l x = 0) :
    0 ≤ cost l ∧ defects x l ≤ cost l ∧ jumps l ≤ cost l := by
  have ht := nonnegative l x h
  rw [at_endpoints l x e]
  refine ⟨add_nn ht.1 ht.2, ?_, ?_⟩
  · have hh := plus (refl (defects x l)) ht.2
    rw [zero] at hh
    exact hh
  · have hh := plus ht.1 (refl (jumps l))
    rw [comm 0,zero] at hh
    exact hh

-- A positive discrepancy independent of the polygonal test is excluded
-- by arbitrarily small total gaps. No choice of a minimizing test.
theorem localized {I : Type} (legs : I → List (Leg X T)) (x : X) (d : T)
    (v : ∀ i, Valid x (legs i)) (e : ∀ i, active (legs i) x = 0)
    (tight : ∀ a : T, (∀ i, a ≤ cost (legs i)) → a ≤ 0)
    (pos : 0 ≤ d) (lb : ∀ i, d ≤ defects x (legs i) ∨ d ≤ jumps (legs i)) :
    d = 0 := by
  apply anti _ pos
  apply tight
  intro i
  have h := control (legs i) x (v i) (e i)
  rcases lb i with hl|hr
  · exact trans hl h.2.1
  · exact trans hr h.2.2

end Balance
