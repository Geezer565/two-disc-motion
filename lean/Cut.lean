import Std

/-! A single polar cut for arbitrary finite lists. We scan from the
    greatest lifted angle to the least. A prefix of this list is a suffix
    in the execution order. The underlying scalar may be a signed real. -/
namespace Cut

class Scalar (T : Type) extends Add T, Mul T, Sub T, LE T, OfNat T 0 where
  unit : T
  inv : T → T
  one_nn : (0 : T) ≤ unit
  one_ne : unit ≠ (0 : T)
  refl : ∀ a : T, a ≤ a
  trans : ∀ {a b c : T}, a ≤ b → b ≤ c → a ≤ c
  anti : ∀ {a b : T}, a ≤ b → b ≤ a → a = b
  total : ∀ a b : T, a ≤ b ∨ b ≤ a
  plus : ∀ {a b c d : T}, a ≤ b → c ≤ d → a+c ≤ b+d
  cancel : ∀ {a b c : T}, a+c ≤ b+c → a ≤ b
  times : ∀ {a b c : T}, 0 ≤ a → b ≤ c → a*b ≤ a*c
  reflect : ∀ {a b c : T}, 0 ≤ a → a ≠ 0 → a*b ≤ a*c → b ≤ c
  add_assoc : ∀ a b c : T, a+b+c = a+(b+c)
  add_comm : ∀ a b : T, a+b = b+a
  add_zero : ∀ a : T, a+0 = a
  remainder : ∀ a b : T, a+(b-a) = b
  mul_assoc : ∀ a b c : T, a*b*c = a*(b*c)
  mul_comm : ∀ a b : T, a*b = b*a
  mul_add : ∀ a b c : T, a*(b+c) = a*b+a*c
  mul_zero : ∀ a : T, a*0 = 0
  mul_one : ∀ a : T, a*unit = a
  mul_inv : ∀ {a : T}, a ≠ 0 → inv a*a = unit
  inv_nn : ∀ {a : T}, 0 ≤ a → 0 ≤ inv a

open Scalar
variable {T : Type} [Scalar T]

theorem zero_add (a : T) : 0+a = a := by rw [add_comm,add_zero]
theorem zero_mul (a : T) : 0*a = 0 := by rw [mul_comm,mul_zero]
theorem one_mul (a : T) : unit*a = a := by rw [mul_comm,mul_one]
theorem swap (a b c : T) : a*(b*c) = b*(a*c) := by
  rw [← mul_assoc,mul_comm a b,mul_assoc]
theorem four (a b c d : T) : a+b+(c+d) = a+c+(b+d) := by
  rw [add_assoc,← add_assoc b c,add_comm b c,add_assoc c b,← add_assoc]
theorem nn_sum {a b : T} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by
  have h := plus ha hb
  rw [add_zero] at h
  exact h
theorem nn_product {a b : T} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b := by
  have h := times ha hb
  rw [mul_zero] at h
  exact h
theorem cancel_left {a b c : T} (h : a+b ≤ a+c) : b ≤ c := by
  rw [add_comm a b,add_comm a c] at h
  exact cancel h
theorem nn_diff {a b : T} (h : a ≤ b) : 0 ≤ b-a := by
  apply cancel_left (a := a)
  rw [add_zero,remainder]
  exact h

structure Atom (T : Type) where
  w : T
  v : T
  label : Nat

/- For positive weights the first inequality orders profit per unit
   weight. Two zero weights need an extra sign convention: positive
   profit comes before negative profit. The zero vector is also legal. -/
def Before (x y : Atom T) : Prop :=
  x.w*y.v ≤ y.w*x.v ∧ (x.w = 0 → y.w = 0 → 0 ≤ x.v ∨ y.v ≤ 0)
def Good (l : List (Atom T)) : Prop := ∀ x ∈ l, 0 ≤ x.w
def Fraction (r : T) : Prop := 0 ≤ r ∧ r ≤ unit

noncomputable def amount (l : List (Atom T)) : T :=
  l.foldr (fun x t => x.w+t) 0
noncomputable def value (l : List (Atom T)) : T :=
  l.foldr (fun x t => x.v+t) 0

/- Each occurrence in the list gets its own independent fraction. -/
inductive Allocation : List (Atom T) → T → T → Prop where
  | nil : Allocation [] 0 0
  | cons {r w v : T} {l} (x : Atom T) : Fraction r → Allocation l w v →
      Allocation (x::l) (r*x.w+w) (r*x.v+v)

/- The threshold pair (a,b) encodes the slope b/a with a positive.
   Only full items can precede a partial one and all later items are
   omitted. Splitting a zero-weight item is expressly excluded. -/
inductive Plan (a b : T) : List (Atom T) → T → T → Prop where
  | stop {l} : (∀ y ∈ l, a*y.v ≤ b*y.w) → Plan a b l 0 0
  | partialAt {l} {r : T} (x : Atom T) : x.w ≠ 0 → a*x.v = b*x.w →
      Fraction r → (∀ y ∈ l, a*y.v ≤ b*y.w) →
      Plan a b (x::l) (r*x.w) (r*x.v)
  | full {l} {w v : T} (x : Atom T) : b*x.w ≤ a*x.v → Plan a b l w v →
      Plan a b (x::l) (x.w+w) (x.v+v)

theorem allocation_empty (l : List (Atom T)) : Allocation l 0 0 := by
  induction l with
  | nil => exact Allocation.nil
  | cons x l ih =>
    have h : Fraction (0 : T) := ⟨refl _,one_nn⟩
    simpa only [zero_mul,add_zero] using Allocation.cons x h ih

theorem feasible {a b w v : T} {l : List (Atom T)}
    (h : Plan a b l w v) : Allocation l w v := by
  induction h with
  | stop _ => exact allocation_empty _
  | @partialAt l r x _ _ hr _ =>
    simpa only [add_zero] using Allocation.cons x hr (allocation_empty l)
  | full x _ _ ih =>
    have h : Fraction (unit : T) := ⟨one_nn,refl _⟩
    simpa only [one_mul] using Allocation.cons x h ih

theorem amount_cons (x : Atom T) (l : List (Atom T)) :
    amount (x::l) = x.w + amount l := rfl
theorem value_cons (x : Atom T) (l : List (Atom T)) :
    value (x::l) = x.v + value l := rfl

theorem good_tail {x : Atom T} {l : List (Atom T)} (h : Good (x::l)) : Good l :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem amount_nn {l : List (Atom T)} (hg : Good l) : 0 ≤ amount l := by
  induction l with
  | nil => exact refl _
  | cons x l ih => exact nn_sum (hg x (by simp)) (ih (good_tail hg))

theorem amount_bounds {l : List (Atom T)} {w v : T}
    (hg : Good l) (h : Allocation l w v) : 0 ≤ w ∧ w ≤ amount l := by
  induction h with
  | nil => exact ⟨refl _,refl _⟩
  | @cons r w _v l x hr _ ih =>
    obtain ⟨h0,h1⟩ := ih (good_tail hg)
    have hx := hg x (by simp)
    have h2 := times hx hr.2
    rw [mul_comm x.w r,mul_one] at h2
    exact ⟨nn_sum (nn_product hr.1 hx) h0,plus h2 h1⟩

theorem weights_zero {l : List (Atom T)} (hg : Good l) (h : amount l = 0) :
    ∀ x ∈ l, x.w = 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have ht := good_tail hg
    have hx := hg x (by simp)
    have he := plus (refl x.w) (amount_nn ht)
    rw [amount_cons] at h
    rw [add_zero,h] at he
    have hx0 := anti he hx
    rw [hx0,zero_add] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx0
    · exact ih ht h y hy

theorem zero_plan {l : List (Atom T)} (hs : l.Pairwise Before)
    (hz : ∀ x ∈ l, x.w = 0) : ∃ v, Plan unit 0 l 0 v := by
  induction l with
  | nil => exact ⟨0,Plan.stop (by simp)⟩
  | cons x l ih =>
    have hx := hz x (by simp)
    have ht : ∀ y ∈ l, y.w = 0 := fun y hy => hz y (List.mem_cons_of_mem _ hy)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
    by_cases hv : 0 ≤ x.v
    · obtain ⟨v,hv'⟩ := ih tail ht
      have h : (0 : T)*x.w ≤ unit*x.v := by rw [zero_mul,one_mul]; exact hv
      exact ⟨x.v+v,by simpa only [hx,add_zero] using Plan.full x h hv'⟩
    · refine ⟨0,Plan.stop ?_⟩
      intro y hy
      rw [one_mul,zero_mul]
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (total _ _).resolve_left hv
      · exact ((head y hy).2 hx (ht y hy)).resolve_left hv

theorem fill {w x : T} (h0 : 0 ≤ w) (hw : w ≤ x) (hne : x ≠ 0) :
    ∃ r : T, Fraction r ∧ r*x = w := by
  have hx := trans h0 hw
  have h1 := times (inv_nn hx) hw
  rw [mul_inv hne] at h1
  refine ⟨inv x*w,⟨nn_product (inv_nn hx) h0,h1⟩,?_⟩
  rw [mul_comm _ x,← mul_assoc,mul_comm x,mul_inv hne,one_mul]

/- No leading or trailing zero weights have to be removed. Even if the
   requested amount is exactly zero or the total, choose a positive
   weight pivot and allow its fraction to be zero or one. -/
theorem positive_plan {l : List (Atom T)} (hg : Good l) (hs : l.Pairwise Before)
    (hn : amount l ≠ 0) {w : T} (h0 : 0 ≤ w) (hw : w ≤ amount l) :
    ∃ p ∈ l, p.w ≠ 0 ∧ ∃ v, Plan p.w p.v l w v := by
  induction l generalizing w with
  | nil => exact False.elim (hn rfl)
  | cons x l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp hs
    rw [amount_cons] at hn hw
    by_cases now : x.w ≠ 0 ∧ w ≤ x.w
    · obtain ⟨r,hr,he⟩ := fill h0 now.2 now.1
      refine ⟨x,by simp,now.1,r*x.v,?_⟩
      rw [← he]
      exact Plan.partialAt x now.1 (mul_comm _ _) hr
        (fun y hy => by rw [mul_comm x.v]; exact (head y hy).1)
    · have hle : x.w ≤ w := by
        by_cases hx : x.w = 0
        · rw [hx]; exact h0
        · exact (total _ _).resolve_right (fun h => now ⟨hx,h⟩)
      have ht : amount l ≠ 0 := by
        intro hz
        rw [hz,add_zero] at hn hw
        exact now ⟨hn,hw⟩
      have hrem : w-x.w ≤ amount l := by
        apply cancel_left (a := x.w)
        rw [remainder]
        exact hw
      obtain ⟨p,hp,hne,v,hv⟩ := ih (good_tail hg) tail ht (nn_diff hle) hrem
      have hval : p.v*x.w ≤ p.w*x.v := by rw [mul_comm]; exact (head p hp).1
      refine ⟨p,List.mem_cons_of_mem _ hp,hne,x.v+v,?_⟩
      have hplan := Plan.full x hval hv
      rw [remainder] at hplan
      exact hplan

theorem threshold {l : List (Atom T)} (hg : Good l) (hs : l.Pairwise Before)
    {w : T} (h0 : 0 ≤ w) (hw : w ≤ amount l) :
    ∃ a b v, 0 ≤ a ∧ a ≠ 0 ∧ Plan a b l w v := by
  by_cases hz : amount l = 0
  · rw [hz] at hw
    obtain ⟨v,hv⟩ := zero_plan hs (weights_zero hg hz)
    rw [anti hw h0]
    exact ⟨unit,0,v,one_nn,one_ne,hv⟩
  · obtain ⟨p,hp,hn,v,hv⟩ := positive_plan hg hs hz h0 hw
    exact ⟨p.w,p.v,v,hg p hp,hn,hv⟩

/- The supporting line certificate holds for every competitor amount,
   including those different from the amount used to select the cut. -/
def Dominates (a b w v t z : T) : Prop := a*z + b*w ≤ a*v + b*t

theorem combine {a b w v t z w' v' t' z' : T}
    (h : Dominates a b w v t z) (g : Dominates a b w' v' t' z') :
    Dominates a b (w+w') (v+v') (t+t') (z+z') := by
  unfold Dominates
  rw [mul_add,mul_add,mul_add,mul_add,four,four (a*v)]
  exact plus h g

theorem proportion {r x y : T} (hr : Fraction r) (h : x ≤ y) :
    r*y+x ≤ y+r*x := by
  let u := y-x
  have hu : x+u = y := remainder _ _
  have he : r*u ≤ u := by
    have hm := times (nn_diff h) hr.2
    rw [mul_comm,mul_one] at hm
    exact hm
  have hle := plus (refl (r*x)) he
  calc
    r*y+x = r*(x+u)+x := by rw [hu]
    _ ≤ r*x+u+x := by rw [mul_add]; exact plus hle (refl _)
    _ = y+r*x := by rw [add_assoc,add_comm u x,hu,add_comm]

theorem omit_bound {a b w v : T} {l : List (Atom T)}
    (h : Allocation l w v) (hs : ∀ x ∈ l, a*x.v ≤ b*x.w) : a*v ≤ b*w := by
  induction h with
  | nil => rw [mul_zero,mul_zero]; exact refl _
  | @cons r _ _ l x hr _ ih =>
    have hh := times hr.1 (hs x (by simp))
    rw [swap,swap r b] at hh
    rw [mul_add,mul_add]
    exact plus hh (ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)))

theorem support {a b w v t z : T} {l : List (Atom T)}
    (h : Plan a b l w v) (g : Allocation l t z) : Dominates a b w v t z := by
  induction h generalizing t z with
  | stop hl =>
    unfold Dominates
    rw [mul_zero,mul_zero,add_zero,zero_add]
    exact omit_bound g hl
  | @partialAt l r x _ he _ hl =>
    cases g with
    | @cons f t z _ _ _ gt =>
      have hi : Dominates a b (r*x.w) (r*x.v) (f*x.w) (f*x.v) := by
        unfold Dominates
        rw [swap a f,swap b r,swap a r,swap b f,he,add_comm]
        exact refl _
      have ht : Dominates a b 0 0 t z := by
        unfold Dominates
        rw [mul_zero,mul_zero,add_zero,zero_add]
        exact omit_bound gt hl
      simpa only [add_zero] using combine hi ht
  | @full l w v x hv _ ih =>
    cases g with
    | @cons f t z _ _ hf gt =>
      have hi : Dominates a b x.w x.v (f*x.w) (f*x.v) := by
        unfold Dominates
        rw [swap a f,swap b f]
        exact proportion hf hv
      exact combine hi (ih gt)

theorem optimum {a b w v z : T} {l : List (Atom T)} (ha : 0 ≤ a) (hne : a ≠ 0)
    (h : Plan a b l w v) (g : Allocation l w z) : z ≤ v :=
  reflect ha hne (cancel (support h g))

/- Equality cases of the amount constraint do not require splitting.
   The shape statement permits endpoints r=0 and r=1 to keep the proof
   uniform. The full and omitted sublists can both be empty. -/
def Single (l : List (Atom T)) (w v : T) : Prop :=
  (∃ u p, l = u ++ p ∧ w = amount u ∧ v = value u) ∨
  (∃ (u : List (Atom T)) (x : Atom T) (p : List (Atom T)) (r : T),
    l = u ++ (x::p) ∧ x.w ≠ 0 ∧ Fraction r ∧
    w = amount u + r*x.w ∧ v = value u + r*x.v)

theorem shape {a b w v : T} {l : List (Atom T)} (h : Plan a b l w v) :
    Single l w v := by
  induction h with
  | @stop l _ => exact Or.inl ⟨[],l,rfl,rfl,rfl⟩
  | @partialAt l r x hn _ hr _ =>
    refine Or.inr ⟨[],x,l,r,rfl,hn,hr,?_,?_⟩
    · exact (zero_add _).symm
    · exact (zero_add _).symm
  | full x _ _ ih =>
    rcases ih with ⟨u,p,rfl,rfl,rfl⟩|⟨u,y,p,r,rfl,hn,hr,rfl,rfl⟩
    · exact Or.inl ⟨x::u,p,rfl,rfl,rfl⟩
    · refine Or.inr ⟨x::u,y,p,r,rfl,hn,hr,?_,?_⟩
      · rw [amount_cons,add_assoc]
      · rw [value_cons,add_assoc]

theorem one_cut {l : List (Atom T)} (hg : Good l) (hs : l.Pairwise Before)
    {w : T} (h0 : 0 ≤ w) (hw : w ≤ amount l) :
    ∃ v, Single l w v ∧ Allocation l w v ∧
      (∀ z, Allocation l w z → z ≤ v) ∧
      ∃ a b, 0 ≤ a ∧ a ≠ 0 ∧ Plan a b l w v ∧
        ∀ t z, Allocation l t z → a*z+b*w ≤ a*v+b*t := by
  obtain ⟨a,b,v,ha,hn,h⟩ := threshold hg hs h0 hw
  exact ⟨v,shape h,feasible h,fun _ g => optimum ha hn h g,a,b,ha,hn,h,
    fun _ _ g => support h g⟩

theorem compress {l : List (Atom T)} (hg : Good l) (hs : l.Pairwise Before)
    {w u : T} (old : Allocation l w u) :
    ∃ v, Single l w v ∧ Allocation l w v ∧ u ≤ v ∧
      ∀ a b c : T, 0 ≤ b → c+(a*w+b*u) ≤ c+(a*w+b*v) := by
  obtain ⟨h0,hw⟩ := amount_bounds hg old
  obtain ⟨v,hv,hp,ho,_⟩ := one_cut hg hs h0 hw
  have h := ho u old
  exact ⟨v,hv,hp,h,fun a b c hb => plus (refl c) (plus (refl _) (times hb h))⟩

/- The execution order reverses each descending sublist and inserts
   the middle chain unchanged. A piece is an atom and a time fraction.
   Labels distinguish different joint velocities with identical data. -/
abbrev Piece (T : Type) := Atom T × T

noncomputable def full (l : List (Atom T)) : List (Piece T) :=
  l.map (fun x => (x,unit))

noncomputable def book (g : Atom T → T) (l : List (Piece T)) : T :=
  l.foldr (fun p z => p.2*g p.1+z) 0

noncomputable def schedule (a b : List (Piece T)) (middle : List (Atom T)) :=
  a.reverse ++ full middle ++ b.reverse

inductive Split : List (Atom T) → List (Piece T) → List (Piece T) → Prop where
  | between (u p : List (Atom T)) : Split (u++p) (full u) (full p)
  | inside (u p : List (Atom T)) (x : Atom T) {r : T} : x.w ≠ 0 → Fraction r →
      Split (u++(x::p)) (full u ++ [(x,r)]) ((x,unit-r)::full p)

theorem book_nil (g : Atom T → T) : book g [] = 0 := rfl
theorem book_cons (g : Atom T → T) (x : Atom T) (r : T) (l : List (Piece T)) :
    book g ((x,r)::l) = r*g x + book g l := rfl
theorem full_cons (x : Atom T) (l : List (Atom T)) :
    full (x::l) = (x,unit)::full l := rfl
theorem full_append (u p : List (Atom T)) : full (u++p) = full u ++ full p :=
  List.map_append _ _ _

theorem book_append (g : Atom T → T) (l p : List (Piece T)) :
    book g (l++p) = book g l + book g p := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons x l ih =>
    obtain ⟨y,r⟩ := x
    rw [List.cons_append,book_cons,book_cons,ih,add_assoc]

theorem book_reverse (g : Atom T → T) (l : List (Piece T)) :
    book g l.reverse = book g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨y,r⟩ := x
    rw [List.reverse_cons,book_append,ih,book_cons,book_nil,add_zero,book_cons,add_comm]

theorem book_data (l : List (Atom T)) :
    book Atom.w (full l) = amount l ∧ book Atom.v (full l) = value l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons x l ih =>
    constructor
    · rw [full_cons,book_cons,one_mul,ih.1,amount_cons]
    · rw [full_cons,book_cons,one_mul,ih.2,value_cons]

theorem split_exists {l : List (Atom T)} {w v : T} (h : Single l w v) :
    ∃ a b, Split l a b ∧ book Atom.w a = w ∧ book Atom.v a = v := by
  rcases h with ⟨u,p,rfl,rfl,rfl⟩|⟨u,x,p,r,rfl,hn,hr,rfl,rfl⟩
  · exact ⟨_,_,Split.between u p,book_data u⟩
  · refine ⟨_,_,Split.inside u p x hn hr,?_,?_⟩ <;>
      rw [book_append,book_cons,book_nil,add_zero] <;>
      first | rw [(book_data u).1] | rw [(book_data u).2]

theorem complement {r : T} (h : Fraction r) : Fraction (unit-r) := by
  refine ⟨nn_diff h.2,?_⟩
  apply cancel_left (a := r)
  rw [remainder,add_comm]
  have h' := plus (refl (unit : T)) h.1
  rw [add_zero] at h'
  exact h'

theorem full_ok (l : List (Atom T)) : ∀ p ∈ full l, Fraction p.2 := by
  intro p hp
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨one_nn,refl _⟩

theorem split_ok {l : List (Atom T)} {a b} (h : Split l a b) :
    (∀ p ∈ a, Fraction p.2) ∧ (∀ p ∈ b, Fraction p.2) := by
  cases h with
  | between u v => exact ⟨full_ok u,full_ok v⟩
  | inside u v x _ hr =>
    constructor
    · intro p hp
      rcases List.mem_append.mp hp with hu|hu
      · exact full_ok u p hu
      · have he := List.mem_singleton.mp hu
        rw [he]
        exact hr
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hv
      · exact complement hr
      · exact full_ok v p hv

theorem split_bill {l : List (Atom T)} {a b} (h : Split l a b) (g : Atom T → T) :
    book g a + book g b = book g (full l) := by
  cases h with
  | between u v => rw [full_append,book_append]
  | @inside u v x r _ _ =>
    have e : r*g x + (unit-r)*g x = g x := by
      rw [mul_comm r,mul_comm (unit-r),← mul_add,remainder,mul_one]
    rw [full_append,full_cons,book_append,book_append,book_cons,book_nil,add_zero,
      book_cons,book_cons,one_mul,add_assoc,← add_assoc (r*g x),e]

theorem execute {l : List (Atom T)} {a b : List (Piece T)} (h : Split l a b)
    (middle : List (Atom T)) :
    (∀ p ∈ schedule a b middle, Fraction p.2) ∧
    (schedule a b middle).length ≤ l.length+middle.length+1 ∧
    ∀ g : Atom T → T, book g (schedule a b middle) = book g (full (l++middle)) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    simp only [schedule,List.mem_append,List.mem_reverse] at hp
    rcases hp with (ha|hm)|hb
    · exact (split_ok h).1 p ha
    · exact full_ok middle p hm
    · exact (split_ok h).2 p hb
  · cases h <;> simp only [schedule,List.length_append,List.length_reverse,full,
      List.length_map,List.length_cons,List.length_nil] <;> omega
  · intro g
    rw [schedule,book_append,book_append,book_reverse,book_reverse,full_append,
      book_append,← split_bill h g,add_assoc,add_comm (book g (full middle)),← add_assoc]

theorem one_cut_schedule {l : List (Atom T)} (hg : Good l) (hs : l.Pairwise Before)
    {w u : T} (old : Allocation l w u) (middle : List (Atom T)) :
    ∃ a b, Split l a b ∧ book Atom.w a = w ∧
      (∀ z, Allocation l w z → z ≤ book Atom.v a) ∧
      (∀ i j c : T, 0 ≤ j → c+(i*w+j*u) ≤ c+(i*w+j*book Atom.v a)) ∧
      (∀ p ∈ schedule a b middle, Fraction p.2) ∧
      (schedule a b middle).length ≤ l.length+middle.length+1 ∧
      ∀ g : Atom T → T, book g (schedule a b middle) = book g (full (l++middle)) := by
  obtain ⟨h0,hw⟩ := amount_bounds hg old
  obtain ⟨v,hv,_,ho,_⟩ := one_cut hg hs h0 hw
  obtain ⟨a,b,ha,he,hb⟩ := split_exists hv
  refine ⟨a,b,ha,he,?_,?_,execute ha middle⟩
  · rw [hb]
    exact ho
  · intro i j c hj
    rw [hb]
    exact plus (refl _) (plus (refl _) (times hj (ho u old)))

end Cut
