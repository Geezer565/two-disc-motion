import Std

/-! Allocation to lift, for arbitrary finite numbers of rays, atoms and
    joint coordinates. Scalars require only these ordered field laws.
    The explicit formulae are logical definitions; no scalar arithmetic
    backend is generated for an unspecified field. -/
namespace Fan

class Scalar (T : Type) extends LE T, Add T, Mul T, OfNat T 0 where
  unit : T
  inv : T → T
  refl : ∀ a : T, a ≤ a
  trans : ∀ {a b c : T}, a ≤ b → b ≤ c → a ≤ c
  anti : ∀ {a b : T}, a ≤ b → b ≤ a → a = b
  plus : ∀ {a b c d : T}, a ≤ b → c ≤ d → a+c ≤ b+d
  times : ∀ {a b c : T}, 0 ≤ a → b ≤ c → a*b ≤ a*c
  add_assoc : ∀ a b c : T, a+b+c = a+(b+c)
  add_comm : ∀ a b : T, a+b = b+a
  add_zero : ∀ a : T, a+0 = a
  add_cancel : ∀ {a b c : T}, a+b = a+c → b = c
  mul_assoc : ∀ a b c : T, a*b*c = a*(b*c)
  mul_comm : ∀ a b : T, a*b = b*a
  mul_add : ∀ a b c : T, a*(b+c) = a*b+a*c
  mul_zero : ∀ a : T, a*0 = 0
  mul_one : ∀ a : T, a*unit = a
  inverse : ∀ {a : T}, a ≠ 0 → inv a*a = unit
  inv_nn : ∀ {a : T}, 0 ≤ a → 0 ≤ inv a

open Scalar
variable {T S : Type} [Scalar T] {n m k : Nat}

abbrev Vec (T : Type) (n : Nat) := Fin n → T

theorem zero_add (a : T) : 0+a = a := by rw [add_comm,add_zero]
theorem zero_mul (a : T) : 0*a = 0 := by rw [mul_comm,mul_zero]
theorem one_mul (a : T) : unit*a = a := by rw [mul_comm,mul_one]
theorem add_mul (a b c : T) : (a+b)*c = a*c+b*c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
theorem swap (a b c : T) : a*(b*c) = b*(a*c) := by
  rw [← mul_assoc,mul_comm a b,mul_assoc]
theorem add_four (a b c d : T) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [add_assoc, ← add_assoc b c, add_comm b c, add_assoc c b, ← add_assoc]
theorem add_nn {a b : T} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a+b := by
  have h := plus ha hb
  rw [add_zero] at h
  exact h
theorem mul_nn {a b : T} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b := by
  have h := times ha hb
  rw [mul_zero] at h
  exact h
theorem part_le {a b : T} (h : 0 ≤ b) : a ≤ a+b := by
  have g := plus (refl a) h
  rw [add_zero] at g
  exact g
theorem cancel_factor {a : T} (ha : a ≠ 0) (b : T) : a*(inv a*b) = b := by
  rw [← mul_assoc, mul_comm a, inverse ha, one_mul]

noncomputable def total {n : Nat} (w : Vec T n) : T :=
  Nat.rec (motive := fun k => Vec T k → T) (fun _ => 0)
    (fun _ tail v => v 0 + tail (fun i => v i.succ)) n w

theorem total_nil (w : Vec T 0) : total w = 0 := rfl

theorem total_cons (w : Vec T (n+1)) :
    total w = w 0 + total (fun i : Fin n => w i.succ) := rfl

theorem total_zero (n : Nat) : total (fun _ : Fin n => (0 : T)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total_cons, ih, add_zero]

theorem total_add (u v : Vec T n) :
    total (fun i => u i+v i) = total u + total v := by
  induction n with
  | zero => simp only [total_nil,add_zero]
  | succ n ih =>
    simp only [total_cons]
    rw [ih (fun i => u i.succ) (fun i => v i.succ), add_four]

theorem total_smul (a : T) (u : Vec T n) :
    total (fun i => a*u i) = a*total u := by
  induction n with
  | zero => simp only [total_nil,mul_zero]
  | succ n ih =>
    simp only [total_cons]
    rw [ih (fun i => u i.succ), mul_add]

theorem total_mul (u : Vec T n) (a : T) :
    total (fun i => u i*a) = total u*a := by
  rw [mul_comm (total u),← total_smul]
  exact congrArg total (funext fun i => mul_comm _ _)

theorem total_nn {w : Vec T n} (h : ∀ i, 0 ≤ w i) : 0 ≤ total w := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact add_nn (h 0) (ih (w := fun i => w i.succ) (fun i => h _))

theorem each_le {w : Vec T n} (h : ∀ i, 0 ≤ w i) (i : Fin n) : w i ≤ total w := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let t : Vec T n := fun j => w j.succ
    have ht : ∀ j, 0 ≤ t j := fun j => h _
    change w i ≤ w 0 + total t
    refine Fin.cases (part_le (total_nn ht)) ?_ i
    intro j
    rw [add_comm]
    exact trans (ih ht j) (part_le (h 0))

theorem exchange (g : Fin m → Fin n → T) :
    total (fun j => total (g j)) = total (fun i => total (fun j => g j i)) := by
  induction m with
  | zero => simp only [total_nil, total_zero]
  | succ m ih =>
    simp only [total_cons]
    rw [ih (fun j => g j.succ)]
    exact (total_add (g 0) (fun i => total (fun j : Fin m => g j.succ i))).symm

noncomputable def pay (w f : Vec T n) := total (fun i => w i*f i)
noncomputable def mix (w : Vec T n) (u : Fin n → Vec T k) : Vec T k := fun a => pay w (fun i => u i a)
noncomputable def project (P : Fin 2 → Vec T k) (x : Vec T k) : Vec T 2 := fun a => pay x (P a)

theorem pay_add (w v f : Vec T n) :
    pay (fun i => w i+v i) f = pay w f + pay v f := by
  simp only [pay,add_mul]
  exact total_add _ _

theorem project_add (P : Fin 2 → Vec T k) (x y : Vec T k) (a : Fin 2) :
    project P (fun j => x j + y j) a = project P x a + project P y a :=
  pay_add _ _ _

theorem pay_mix (w : Vec T n) (u : Fin n → Vec T k) (f : Vec T k) :
    pay (mix w u) f = pay w (fun i => pay (u i) f) := by
  unfold pay mix
  simp only [pay, ← total_mul, ← total_smul, mul_assoc]
  exact exchange _

theorem project_mix (P : Fin 2 → Vec T k) (w : Vec T n) (u : Fin n → Vec T k)
    (a : Fin 2) :
    project P (mix w u) a = pay w (fun i => project P (u i) a) :=
  pay_mix w u (P a)

/- Finite Jensen from binary convexity. A cost is evaluated on a vector
   outside K only in a term multiplied by zero, for a zero-time chord. -/
def Convex (K : Vec T k → Prop) (f : Vec T k → T) : Prop :=
  ∀ x y, K x → K y → ∀ a b : T, 0 ≤ a → 0 ≤ b → a+b = unit →
    K (fun l => a*x l+b*y l) ∧ f (fun l => a*x l+b*y l) ≤ a*f x+b*f y

def Pack (K : Vec T k → Prop) (f : Vec T k → T)
    (t : T) (u : Vec T k) (b : T) : Prop :=
  0 ≤ t ∧ ((t = 0 ∧ (∀ l, u l = 0) ∧ b = 0) ∨
    (∃ v, K v ∧ t ≠ 0 ∧ (∀ l, u l = t*v l) ∧ t*f v ≤ b))

theorem single {K : Vec T k → Prop} {f : Vec T k → T}
    {t : T} {u : Vec T k} (ht : 0 ≤ t) (hu : t ≠ 0 → K u) :
    Pack K f t (fun l => t*u l) (t*f u) := by
  refine ⟨ht,?_⟩
  by_cases he : t = 0
  · exact Or.inl ⟨he,fun _ => by simp only [he,zero_mul],by rw [he,zero_mul]⟩
  · exact Or.inr ⟨u,hu he,he,fun _ => rfl,refl _⟩

theorem join {K : Vec T k → Prop} {f : Vec T k → T} (hf : Convex K f)
    {t r a b : T} {u v : Vec T k} (h : Pack K f t u a) (g : Pack K f r v b) :
    Pack K f (t+r) (fun l => u l+v l) (a+b) := by
  rcases h.2 with ⟨ht,hu,ha⟩|⟨x,hx,ht,hu,ha⟩
  · simpa only [ht,hu,ha,zero_add] using g
  rcases g.2 with ⟨hr,hv,hb⟩|⟨y,hy,_,hv,hb⟩
  · simpa only [hr,hv,hb,add_zero] using h
  have hnn := add_nn h.1 g.1
  have hne : t+r ≠ 0 := by
    intro he
    have hle := part_le (a := t) g.1
    rw [he] at hle
    exact ht (anti hle h.1)
  let p := inv (t+r)*t
  let q := inv (t+r)*r
  have he : p+q = unit := by
    dsimp only [p,q]
    rw [← mul_add,inverse hne]
  have hp : (t+r)*p = t := cancel_factor hne t
  have hq : (t+r)*q = r := cancel_factor hne r
  obtain ⟨hK,hf'⟩ := hf x y hx hy p q (mul_nn (inv_nn hnn) h.1)
    (mul_nn (inv_nn hnn) g.1) he
  refine ⟨hnn,Or.inr ⟨_,hK,hne,?_,?_⟩⟩
  · intro l
    change u l+v l = _
    rw [hu,hv,mul_add,← mul_assoc,hp,← mul_assoc,hq]
  · have hle := times hnn hf'
    rw [mul_add,← mul_assoc,hp,← mul_assoc,hq] at hle
    exact trans hle (plus ha hb)

theorem pack_sum {K : Vec T k → Prop} {f : Vec T k → T} (hf : Convex K f)
    {w : Vec T n} {u : Fin n → Vec T k} (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≠ 0 → K (u i)) :
    Pack K f (total w) (mix w u) (pay w (fun i => f (u i))) := by
  induction n with
  | zero => exact ⟨refl _,Or.inl ⟨rfl,fun _ => rfl,rfl⟩⟩
  | succ n ih =>
    have tail := ih (w := fun i => w i.succ) (u := fun i => u i.succ)
      (fun i => hw _) (fun i => hu _)
    exact join hf (single (hw 0) (hu 0)) tail

noncomputable def mean (w : Vec T n) (u : Fin n → Vec T k) : Vec T k :=
  fun l => inv (total w) * mix w u l

theorem jensen {K : Vec T k → Prop} {f : Vec T k → T} (hf : Convex K f)
    {w : Vec T n} {u : Fin n → Vec T k} (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, w i ≠ 0 → K (u i)) :
    (total w ≠ 0 → K (mean w u)) ∧
    (∀ l, mix w u l = total w * mean w u l) ∧
    total w * f (mean w u) ≤ pay w (fun i => f (u i)) := by
  rcases (pack_sum hf hw hu).2 with ⟨ht,hm,hc⟩|⟨x,hx,ht,hm,hc⟩
  · refine ⟨fun h => False.elim (h ht),fun l => ?_,?_⟩
    · rw [ht,zero_mul,hm]
    · rw [ht,zero_mul,hc]
      exact refl _
  · have he : mean w u = x := by
      funext l
      rw [mean,hm,← mul_assoc,inverse ht,one_mul]
    rw [he]
    exact ⟨fun _ => hx,hm,hc⟩

/- The input curve is encoded by its additive nonnegative ray increments
   on arbitrary ordered subintervals. The normalized parameter span is
   needed only if every ray total vanishes (a constant projected path). -/
structure Data (S T : Type) [LE S] [Scalar T] (m n k : Nat) where
  first : S
  last : S
  self : ∀ a : S, a ≤ a
  chain : ∀ {a b c : S}, a ≤ b → b ≤ c → a ≤ c
  left : ∀ a : S, first ≤ a
  right : ∀ a : S, a ≤ last
  span : S → S → T
  span_nn : ∀ {a b}, a ≤ b → 0 ≤ span a b
  span_sum : ∀ {a b c}, a ≤ b → b ≤ c → span a c = span a b + span b c
  span_all : span first last = unit
  ray : S → S → Vec T m
  ray_nn : ∀ {a b}, a ≤ b → ∀ j, 0 ≤ ray a b j
  ray_sum : ∀ {a b c}, a ≤ b → b ≤ c → ∀ j, ray a c j = ray a b j + ray b c j
  dir : Fin m → Vec T 2
  path : S → Vec T 2
  path_step : ∀ {a b}, a ≤ b → ∀ l, path b l = path a l + mix (ray a b) dir l
  P : Fin 2 → Vec T k
  atom : Fin n → Vec T k
  mass : Vec T n
  start : Vec T k
  goal : Vec T k
  base : project P start = path first
  displacement : ∀ l, goal l = start l + mix mass atom l
  L : Fin m → Vec T n
  nn : ∀ j i, 0 ≤ L j i
  column : ∀ i, total (fun j => L j i) = mass i
  row : ∀ j l, pay (L j) (fun i => project P (atom i) l) =
    ray first last j * dir j l

variable [LE S] (d : Data S T m n k)

noncomputable def counts := d.ray d.first d.last

theorem counts_nn (j : Fin m) : 0 ≤ counts d j := d.ray_nn (d.left _) j

theorem ray_le {a b : S} (h : a ≤ b) (j : Fin m) :
    d.ray a b j ≤ counts d j := by
  rw [counts,d.ray_sum (d.left a) (d.right a),d.ray_sum h (d.right b),add_comm]
  exact trans (part_le (d.ray_nn (d.right b) j)) (part_le (d.ray_nn (d.left a) j))

theorem ray_vanish {a b : S} (h : a ≤ b) {j : Fin m} (hc : counts d j = 0) :
    d.ray a b j = 0 := by
  have hr := ray_le d h j
  rw [hc] at hr
  exact anti hr (d.ray_nn h j)

theorem constant_path (hc : total (counts d) = 0) (a : S) :
    d.path a = d.path d.first := by
  have h0 (j : Fin m) : counts d j = 0 := by
    have h := each_le (counts_nn d) j
    rw [hc] at h
    exact anti h (counts_nn d j)
  funext l
  rw [d.path_step (d.left a)]
  simp only [mix,pay,fun j => ray_vanish d (d.left a) (h0 j),zero_mul,total_zero,add_zero]

variable [DecidableEq T]

/- Empty rows need not be scheduled as a separate pause. On a moving
   path, spread them proportionally to the total sum of ray coefficients.
   The resulting lift remains affine on each sector. -/
noncomputable def spread (v : Vec T m) (p : T) (j : Fin m) : T :=
  if counts d j = 0 then
    if total (counts d) = 0 then p else inv (total (counts d))*total v
  else inv (counts d j)*v j

noncomputable def fraction (a b : S) := spread d (d.ray a b) (d.span a b)
noncomputable def weight (a b : S) := mix (fraction d a b) d.L

theorem fraction_nn {a b : S} (h : a ≤ b) (j : Fin m) :
    0 ≤ fraction d a b j := by
  unfold fraction spread
  split
  · split
    · exact d.span_nn h
    · exact mul_nn (inv_nn (total_nn (counts_nn d))) (total_nn (d.ray_nn h))
  · exact mul_nn (inv_nn (counts_nn d j)) (d.ray_nn h j)

theorem fraction_full (j : Fin m) : fraction d d.first d.last j = unit := by
  change spread d (counts d) (d.span d.first d.last) j = unit
  unfold spread
  split
  · split
    · exact d.span_all
    · exact inverse (by assumption)
  · exact inverse (by assumption)

theorem fraction_sum {a b c : S} (h : a ≤ b) (g : b ≤ c) (j : Fin m) :
    fraction d a c j = fraction d a b j + fraction d b c j := by
  have he : d.ray a c = fun l => d.ray a b l + d.ray b c l :=
    funext (d.ray_sum h g)
  unfold fraction spread
  split
  · split
    · exact d.span_sum h g
    · rw [he,total_add,mul_add]
  · rw [d.ray_sum h g,mul_add]

theorem fraction_recovers {a b : S} (h : a ≤ b) (j : Fin m) :
    fraction d a b j * counts d j = d.ray a b j := by
  unfold fraction spread
  split
  · rename_i hz
    rw [hz,mul_zero,ray_vanish d h hz]
  · rename_i hn
    rw [mul_comm,cancel_factor hn]

theorem weight_nn {a b : S} (h : a ≤ b) (i : Fin n) : 0 ≤ weight d a b i :=
  total_nn (fun j => mul_nn (fraction_nn d h j) (d.nn j i))

theorem weight_full : weight d d.first d.last = d.mass := by
  funext i
  simp only [weight,mix,pay,fraction_full,one_mul,d.column]

theorem weight_sum {a b c : S} (h : a ≤ b) (g : b ≤ c) :
    weight d a c = fun i => weight d a b i + weight d b c i := by
  funext i
  have he : fraction d a c = fun j => fraction d a b j + fraction d b c j :=
    funext (fraction_sum d h g)
  simp only [weight,mix,he,pay_add]

theorem projected_step {a b : S} (h : a ≤ b) (l : Fin 2) :
    project d.P (mix (weight d a b) d.atom) l = mix (d.ray a b) d.dir l := by
  rw [project_mix,weight,pay_mix]
  unfold mix pay
  apply congrArg total
  funext j
  change fraction d a b j * pay (d.L j) (fun i => project d.P (d.atom i) l) = _
  rw [d.row,← mul_assoc]
  exact congrArg (fun q => q*d.dir j l) (fraction_recovers d h j)

/- A physical path specified by clock and joint position. -/
noncomputable def tick (a b : S) := total (weight d a b)
noncomputable def clock (a : S) := tick d d.first a
noncomputable def lift (a : S) : Vec T k := fun l => d.start l + mix (weight d d.first a) d.atom l
noncomputable def velocity (a b : S) := mean (weight d a b) d.atom
noncomputable def chord (f : Vec T k → T) (a b : S) := tick d a b * f (velocity d a b)

theorem weight_same (a : S) (i : Fin n) : weight d a a i = 0 := by
  have h := congrFun (weight_sum d (d.self a) (d.self a)) i
  exact add_cancel (h.symm.trans (add_zero _).symm)

theorem endpoints :
    clock d d.first = 0 ∧ clock d d.last = total d.mass ∧
    lift d d.first = d.start ∧ lift d d.last = d.goal := by
  have h : weight d d.first d.first = fun _ => 0 := funext (weight_same d d.first)
  refine ⟨?_,?_,?_,?_⟩
  · rw [clock,tick,h,total_zero]
  · rw [clock,tick,weight_full]
  · funext l
    simp only [lift,h,mix,pay,zero_mul,total_zero,add_zero]
  · funext l
    rw [lift,weight_full,← d.displacement]

theorem clock_step {a b : S} (h : a ≤ b) :
    clock d b = clock d a + tick d a b := by
  unfold clock tick
  rw [weight_sum d (d.left a) h,total_add]

theorem clock_monotone {a b : S} (h : a ≤ b) : clock d a ≤ clock d b := by
  rw [clock_step d h]
  exact part_le (total_nn (weight_nn d h))

theorem lift_step {a b : S} (h : a ≤ b) (l : Fin k) :
    lift d b l = lift d a l + mix (weight d a b) d.atom l := by
  unfold lift mix
  rw [weight_sum d (d.left a) h,pay_add,add_assoc]

theorem path_exact (a : S) : project d.P (lift d a) = d.path a := by
  funext l
  unfold lift
  rw [project_add,d.base,projected_step d (d.left a),← d.path_step (d.left a)]

theorem idle {a b : S} (h : a ≤ b) (he : clock d a = clock d b) (i : Fin n) :
    weight d a b i = 0 := by
  have ht : tick d a b = 0 := add_cancel
    ((clock_step d h).symm.trans (he.symm.trans (add_zero _).symm))
  have hle : weight d a b i ≤ tick d a b := each_le (weight_nn d h) i
  rw [ht] at hle
  exact anti hle (weight_nn d h i)

theorem flat_clock {a b : S} (h : a ≤ b) (he : clock d a = clock d b) :
    lift d b = lift d a := by
  have hw := idle d h he
  funext l
  rw [lift_step d h]
  simp only [mix,pay,hw,zero_mul,total_zero,add_zero]

theorem strict_clock {a b : S}
    (moving : ∃ p, a ≤ p ∧ p ≤ b ∧ d.path p ≠ d.path a) :
    ¬ clock d b ≤ clock d a := by
  obtain ⟨p,hp,hb,hm⟩ := moving
  intro h
  have he := anti (clock_monotone d hp) (trans (clock_monotone d hb) h)
  apply hm
  rw [← path_exact d p,← path_exact d a,flat_clock d hp he]

omit [DecidableEq T] in
theorem total_le {u v : Vec T n} (h : ∀ i, u i ≤ v i) : total u ≤ total v := by
  induction n with
  | zero => exact refl _
  | succ n ih =>
    exact plus (h 0) (ih (u := fun i => u i.succ) (v := fun i => v i.succ) (fun i => h _))

theorem tick_bound (R : T) (hR : ∀ j, counts d j ≤ R*total (d.L j))
    {a b : S} (h : a ≤ b) : total (d.ray a b) ≤ R*tick d a b := by
  have ht : tick d a b = total (fun j => fraction d a b j * total (d.L j)) := by
    unfold tick weight mix pay
    rw [exchange]
    exact congrArg total (funext fun j => total_smul _ _)
  rw [ht,← total_smul]
  apply total_le
  intro j
  have hg := times (fraction_nn d h j) (hR j)
  rw [fraction_recovers d h,swap] at hg
  exact hg

/- A binary tree of consecutive intervals is an arbitrary finite
   partition; the intermediate cuts need not be sector boundaries. -/
inductive SumOn (g : S → S → T) : S → S → T → Prop where
  | leaf {a b} : a ≤ b → SumOn g a b (g a b)
  | append {a b c x y} : SumOn g a b x → SumOn g b c y → SumOn g a c (x+y)

theorem unused {a b : S} (h : a ≤ b) (i : Fin n) (hz : d.mass i = 0) :
    weight d a b i = 0 := by
  have he : weight d a b i ≤ d.mass i := by
    rw [← weight_full d,weight_sum d (d.left a) (d.right a),weight_sum d h (d.right b)]
    change weight d a b i ≤ weight d d.first a i + (weight d a b i + weight d b d.last i)
    rw [add_comm]
    exact trans (part_le (weight_nn d (d.right b) i)) (part_le (weight_nn d (d.left a) i))
  rw [hz] at he
  exact anti he (weight_nn d h i)

theorem normalized {a b : S} (h : a ≤ b) (ht : clock d a ≠ clock d b) :
    ∃ q : Vec T n, (∀ i, 0 ≤ q i) ∧ total q = unit ∧
      (∀ i, d.mass i = 0 → q i = 0) ∧ mix q d.atom = velocity d a b := by
  have hn : tick d a b ≠ 0 := by
    intro hz
    exact ht (by rw [clock_step d h,hz,add_zero])
  refine ⟨fun i => inv (tick d a b)*weight d a b i,
    fun i => mul_nn (inv_nn (total_nn (weight_nn d h))) (weight_nn d h i),?_,?_,?_⟩
  · rw [total_smul]
    exact inverse hn
  · intro i hz
    simp only [unused d h i hz,mul_zero]
  · funext l
    simp only [mix,pay,velocity,mean,tick,mul_assoc]
    exact total_smul _ _

theorem secant {K : Vec T k → Prop} {f : Vec T k → T}
    (hf : Convex K f) (hu : ∀ i, d.mass i ≠ 0 → K (d.atom i)) {a b : S} (h : a ≤ b) :
    (clock d a ≠ clock d b → K (velocity d a b)) ∧
    (∀ l, lift d b l = lift d a l + tick d a b * velocity d a b l) ∧
    chord d f a b ≤ pay (weight d a b) (fun i => f (d.atom i)) := by
  obtain ⟨hk,he,hb⟩ := jensen hf (u := d.atom) (weight_nn d h)
    (fun i hi => hu i (fun hz => hi (unused d h i hz)))
  refine ⟨?_,?_,hb⟩
  · intro hne
    apply hk
    intro hz
    change tick d a b = 0 at hz
    exact hne (by rw [clock_step d h,hz,add_zero])
  · intro l
    rw [lift_step d h,he]
    rfl

theorem partition_bound {K : Vec T k → Prop} {f : Vec T k → T}
    (hf : Convex K f) (hu : ∀ i, d.mass i ≠ 0 → K (d.atom i)) {a b : S} {p : T}
    (hp : SumOn (chord d f) a b p) :
    a ≤ b ∧ p ≤ pay (weight d a b) (fun i => f (d.atom i)) := by
  induction hp with
  | leaf h => exact ⟨h,(secant d hf hu h).2.2⟩
  | append _ _ ih ig =>
    refine ⟨d.chain ih.1 ig.1,?_⟩
    rw [weight_sum d ih.1 ig.1,pay_add]
    exact plus ih.2 ig.2

theorem all_budgets (K : Vec T k → Prop) (hu : ∀ i, d.mass i ≠ 0 → K (d.atom i)) :
    ∀ f, Convex K f → ∀ p, SumOn (chord d f) d.first d.last p →
      p ≤ pay d.mass (fun i => f (d.atom i)) := by
  intro f hf p hp
  have h := (partition_bound d hf hu hp).2
  rw [weight_full] at h
  exact h

/- On a moving path, empty rows use the same linear formula as the
   moving rows on every sector. They need no extra trajectory piece. -/
noncomputable def sectorWeight (v : Vec T m) := mix (spread d v 0) d.L

theorem spread_linear (hc : total (counts d) ≠ 0) (x y p : T) (u v : Vec T m) (j : Fin m) :
    spread d (fun i => x*u i+y*v i) p j =
      x*spread d u 0 j + y*spread d v 0 j := by
  unfold spread
  split
  · rw [total_add, total_smul,total_smul,mul_add,
      swap _ x,swap _ y]
  · rw [mul_add,swap _ x,swap _ y]

omit [DecidableEq T] in
theorem linear_pay (x y : T) (u v f : Vec T n) :
    pay (fun i => x*u i+y*v i) f = x*pay u f + y*pay v f := by
  unfold pay
  simp only [add_mul,mul_assoc]
  rw [total_add,total_smul,total_smul]

theorem sector_affine (hc : total (counts d) ≠ 0) (a b : S)
    (x y : T) (u v : Vec T m)
    (h : ∀ j, d.ray a b j = x*u j + y*v j) :
    tick d a b = x*total (sectorWeight d u) + y*total (sectorWeight d v) ∧
    ∀ l, mix (weight d a b) d.atom l =
      x*mix (sectorWeight d u) d.atom l + y*mix (sectorWeight d v) d.atom l := by
  have h1 : fraction d a b = fun j => x*spread d u 0 j + y*spread d v 0 j := by
    unfold fraction
    rw [funext h]
    exact funext (spread_linear d hc x y _ u v)
  have h2 : weight d a b = fun i => x*sectorWeight d u i + y*sectorWeight d v i := by
    funext i
    unfold weight
    rw [h1]
    exact linear_pay x y _ _ (fun j => d.L j i)
  constructor
  · rw [tick,h2,total_add,total_smul,total_smul]
  · intro l
    rw [h2]
    exact linear_pay x y _ _ (fun i => d.atom i l)

theorem one_segment (hc : total (counts d) = 0) (a b : S) :
    weight d a b = fun i => d.span a b*d.mass i := by
  have h0 (j : Fin m) : counts d j = 0 := by
    have h := each_le (counts_nn d) j
    rw [hc] at h
    exact anti h (counts_nn d j)
  have he (j : Fin m) : fraction d a b j = d.span a b := by
    rw [fraction,spread,if_pos (h0 j),if_pos hc]
  funext i
  simp only [weight,mix,pay,he,total_smul,d.column]

/- Arbitrary row prices and arbitrary common atom majorants. This is
   the weak-duality (necessary) half of the moment splitting criterion. -/
omit [DecidableEq T] in
theorem pay_const (w : Vec T n) (c : T) : pay w (fun _ => c) = total w*c :=
  total_mul w c

omit [DecidableEq T] in
theorem row_price (j : Fin m) (p : Vec T 2) :
    pay (d.L j) (fun i => pay (project d.P (d.atom i)) p) =
      counts d j * pay (d.dir j) p := by
  rw [← pay_mix]
  have hm : mix (d.L j) (fun i => project d.P (d.atom i)) =
      fun l => counts d j * d.dir j l := funext (d.row j)
  rw [hm]
  simp only [pay,mul_assoc]
  exact total_smul _ _

omit [DecidableEq T] in
theorem support_necessary (p : Fin m → Vec T 2) (h : Vec T n)
    (major : ∀ j i, pay (project d.P (d.atom i)) (p j) ≤ h i) :
    pay (counts d) (fun j => pay (d.dir j) (p j)) ≤ pay d.mass h := by
  have rows (j : Fin m) : counts d j * pay (d.dir j) (p j) ≤ pay (d.L j) h := by
    rw [← row_price]
    exact total_le (fun i => times (d.nn j i) (major j i))
  have he : total (fun j => pay (d.L j) h) = pay d.mass h := by
    unfold pay
    rw [exchange]
    simp only [total_mul,d.column]
  rw [← he]
  exact total_le rows

theorem speed_limit (R : T) (hd : ∀ j, pay (d.dir j) (d.dir j) = unit)
    (hv : ∀ j i, pay (project d.P (d.atom i)) (d.dir j) ≤ R)
    {a b : S} (h : a ≤ b) :
    total (d.ray a b) ≤ R*tick d a b := by
  refine tick_bound d R ?_ h
  intro j
  have hs : pay (d.L j) (fun i => pay (project d.P (d.atom i)) (d.dir j)) ≤
      pay (d.L j) (fun _ => R) := total_le (fun i => times (d.nn j i) (hv j i))
  rw [row_price,hd,mul_one,pay_const,mul_comm] at hs
  exact hs

/- The same clock, lift and secant velocities serve every convex test.
   Safety may be any predicate on projected positions. -/
theorem synthesis (safe : Vec T 2 → Prop) (hs : ∀ a, safe (d.path a))
    (K : Vec T k → Prop) (hu : ∀ i, d.mass i ≠ 0 → K (d.atom i)) :
    clock d d.first = 0 ∧ clock d d.last = total d.mass ∧
    lift d d.first = d.start ∧ lift d d.last = d.goal ∧
    (∀ a, project d.P (lift d a) = d.path a ∧ safe (project d.P (lift d a))) ∧
    (∀ a b, a ≤ b → clock d a ≤ clock d b ∧
      clock d b = clock d a + tick d a b ∧ (clock d a = clock d b → lift d b = lift d a)) ∧
    ∀ f, Convex K f →
      (∀ a b, a ≤ b → (clock d a ≠ clock d b → K (velocity d a b)) ∧
        ∀ l, lift d b l = lift d a l + tick d a b * velocity d a b l) ∧
      ∀ p, SumOn (chord d f) d.first d.last p →
        p ≤ pay d.mass (fun i => f (d.atom i)) := by
  obtain ⟨h0,h1,h2,h3⟩ := endpoints d
  refine ⟨h0,h1,h2,h3,fun a => ⟨path_exact d a,by rw [path_exact]; exact hs a⟩,
    fun _ _ h => ⟨clock_monotone d h,clock_step d h,flat_clock d h⟩,?_⟩
  intro f hf
  exact ⟨fun _ _ h => ⟨(secant d hf hu h).1,(secant d hf hu h).2.1⟩,
    all_budgets d K hu f hf⟩

/- A prefix comparison for reordering the original atoms. The additional
   signed order law applies to arbitrary real normal components. -/
noncomputable def position (w : Vec T n) : Vec T k := fun l => d.start l + mix w d.atom l

omit [DecidableEq T] in
theorem price_position (w : Vec T n) (p : Vec T 2) :
    pay (project d.P (position d w)) p = pay (project d.P d.start) p +
      pay w (fun i => pay (project d.P (d.atom i)) p) := by
  have he : project d.P (position d w) =
      fun j => project d.P d.start j + mix w (fun i => project d.P (d.atom i)) j := by
    funext j
    unfold position
    rw [project_add,project_mix]
    rfl
  rw [he,pay_add,pay_mix]

theorem sorted_prefix
    (neg : ∀ a b c : T, a ≤ 0 → b ≤ c → a*c ≤ a*b)
    (s : S) (p : Vec T 2) (q : Vec T n)
    (signs : ∀ i,
      (0 ≤ pay (project d.P (d.atom i)) p ∧ weight d d.first s i ≤ q i) ∨
      (pay (project d.P (d.atom i)) p ≤ 0 ∧ q i ≤ weight d d.first s i)) :
    pay (d.path s) p ≤ pay (project d.P (position d q)) p := by
  rw [← path_exact d s]
  change pay (project d.P (position d (weight d d.first s))) p ≤ _
  rw [price_position,price_position]
  apply plus (refl _)
  apply total_le
  intro i
  change weight d d.first s i * pay (project d.P (d.atom i)) p ≤
    q i * pay (project d.P (d.atom i)) p
  rw [mul_comm,mul_comm (q i)]
  rcases signs i with ⟨hp,hw⟩|⟨hp,hw⟩
  · exact times hp hw
  · exact neg _ _ _ hp hw

/- Retiming. The only additional analytic input is that the monotone
   clock covers its entire range. The selector need not invert flat parts. -/
def Selects (s : T → S) :=
  ∀ t, 0 ≤ t → t ≤ total d.mass → clock d (s t) = t

theorem select_clock
    (covers : ∀ t, 0 ≤ t → t ≤ total d.mass → ∃ a, clock d a = t) :
    ∃ s : T → S, Selects d s := by
  have h (t : T) : ∃ a, 0 ≤ t → t ≤ total d.mass → clock d a = t := by
    by_cases h0 : 0 ≤ t
    · by_cases h1 : t ≤ total d.mass
      · obtain ⟨a,ha⟩ := covers t h0 h1
        exact ⟨a,fun _ _ => ha⟩
      · exact ⟨d.first,fun _ h' => False.elim (h1 h')⟩
    · exact ⟨d.first,fun h' _ => False.elim (h0 h')⟩
  exact ⟨fun t => Classical.choose (h t),fun t => Classical.choose_spec (h t)⟩

theorem selected_order (order : ∀ a b : S, a ≤ b ∨ b ≤ a)
    {s : T → S} (hs : Selects d s) {a b : T} (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ total d.mass) : s a ≤ s b := by
  rcases order (s a) (s b) with h|h
  · exact h
  · have he := clock_monotone d h
    rw [hs b (trans ha hab) hb,hs a ha (trans hab hb)] at he
    rw [anti hab he]
    exact d.self _

omit [DecidableEq T] in
theorem partition_order {g : T → T → T} {a b p : T} (h : SumOn g a b p) :
    a ≤ b := by
  induction h with
  | leaf h => exact h
  | append _ _ ih ig => exact trans ih ig

theorem pullback (order : ∀ a b : S, a ≤ b ∨ b ≤ a)
    {s : T → S} (hs : Selects d s) {f : Vec T k → T} {a b p : T}
    (hp : SumOn (fun t u => chord d f (s t) (s u)) a b p)
    (ha : 0 ≤ a) (hb : b ≤ total d.mass) :
    SumOn (chord d f) (s a) (s b) p := by
  induction hp with
  | leaf h => exact SumOn.leaf (selected_order d order hs ha h hb)
  | append h g ih ig =>
    exact SumOn.append (ih ha (trans (partition_order g) hb))
      (ig (trans ha (partition_order h)) hb)

theorem retime (order : ∀ a b : S, a ≤ b ∨ b ≤ a)
    (covers : ∀ t, 0 ≤ t → t ≤ total d.mass → ∃ a, clock d a = t)
    (K : Vec T k → Prop) (hu : ∀ i, d.mass i ≠ 0 → K (d.atom i)) :
    ∃ s : T → S, Selects d s ∧
      lift d (s 0) = d.start ∧ lift d (s (total d.mass)) = d.goal ∧
      (∀ a b, 0 ≤ a → a ≤ b → b ≤ total d.mass →
        s a ≤ s b ∧ b = a + tick d (s a) (s b)) ∧
      ∀ f, Convex K f → ∀ p,
        SumOn (fun a b => chord d f (s a) (s b)) 0 (total d.mass) p →
        p ≤ pay d.mass (fun i => f (d.atom i)) := by
  obtain ⟨s,hs⟩ := select_clock d covers
  obtain ⟨h0,h1,h2,h3⟩ := endpoints d
  have hh : 0 ≤ total d.mass := by
    rw [← weight_full d]
    exact total_nn (weight_nn d (d.left _))
  have ha := h0.trans (hs _ (refl _) hh).symm
  have hb := (hs _ hh (refl _)).trans h1.symm
  have hw : weight d (s 0) (s (total d.mass)) = d.mass := by
    funext i
    have h := selected_order d order hs (refl _) hh (refl _)
    have he := congrFun (weight_full d) i
    rw [weight_sum d (d.left (s 0)) (d.right _),
      weight_sum d h (d.right _)] at he
    simpa only [idle d (d.left _) ha, idle d (d.right _) hb,add_zero,zero_add] using he
  refine ⟨s,hs,(flat_clock d (d.left _) ha).trans h2,
    (flat_clock d (d.right _) hb).symm.trans h3,?_,?_⟩
  · intro a b hn hab hm
    have h := selected_order d order hs hn hab hm
    have he := clock_step d h
    rw [hs a hn (trans hab hm),hs b (trans hn hab) hm] at he
    exact ⟨h,he⟩
  · intro f hf p hp
    have h := (partition_bound d hf hu
      (pullback d order hs hp (refl _) (refl _))).2
    rw [hw] at h
    exact h

end Fan
