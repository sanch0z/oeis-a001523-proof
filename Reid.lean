import Std

/-!
A bijection for Chaz Reid's conjecture on OEIS A001523 and A342528.
Standalone Lean 4.19.0. Run: lean Reid.lean
The last two theorems use counts of lists (ordered compositions).
No external packages are required.
-/
namespace Reid

abbrev Row := List Nat
abbrev Pair := Row × Row  -- (right, reversed left)

def top : Row → Nat
  | [] => 0
  | a :: _ => a

def Part : Row → Prop
  | [] => True
  | a :: t => 0 < a ∧ top t ≤ a ∧ Part t

/-- Two weakly monotone pieces, either of which may be empty. -/
def Unimodal (n : Nat) (s : Row) : Prop :=
  s.sum = n ∧ ∃ l r : Row, Part l ∧ Part r ∧ s = l.reverse ++ r

/-- Subsequences in the odd and even positions, respectively. -/
def split : Row → Pair
  | [] => ([], [])
  | a :: t => (a :: (split t).2, (split t).1)

def Alternating (n : Nat) (s : Row) : Prop :=
  s.sum = n ∧ Part (split s).1 ∧ Part (split s).2

/- Finite cardinality using complete, duplicate-free listings. -/
section Counting
variable {α β : Type}

def Lists (p : α → Prop) (xs : List α) : Prop :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ p x

def FiniteP (p : α → Prop) := ∃ xs, Lists p xs

noncomputable def card (p : α → Prop) : Nat := by
  classical
  exact if h : FiniteP p then (Classical.choose h).length else 0

theorem len_le {xs ys : List α} (d : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp d
    have m : a ∈ ys := sub (by simp)
    have h := ih (ys := ys.erase a) hd (by
      intro b hb
      have ne : b ≠ a := by rintro rfl; exact ha hb
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hb])))
    have h' := (List.perm_cons_erase m).length_eq
    simp only [List.length_cons] at *
    omega

theorem card_eq {p : α → Prop} {xs : List α} (h : Lists p xs) :
    card p = xs.length := by
  classical
  have e : FiniteP p := ⟨_,h⟩
  unfold card
  rw [dif_pos e]
  have k := Classical.choose_spec e
  exact Nat.le_antisymm
    (len_le k.1 (fun {x} hx => (h.2 x).mpr ((k.2 x).mp hx)))
    (len_le h.1 (fun {x} hx => (k.2 x).mpr ((h.2 x).mp hx)))

theorem bounded {p : α → Prop} (xs : List α) (h : ∀ a, p a → a ∈ xs) :
    FiniteP p := by
  classical
  induction xs generalizing p with
  | nil =>
    exact ⟨[], by simp [Lists]; intro x hx; exact List.not_mem_nil (h x hx)⟩
  | cons a xs ih =>
    by_cases ha : p a
    · obtain ⟨ys,d,m⟩ := ih (p := fun b => p b ∧ b ≠ a) (by
        intro b hb
        exact (List.mem_cons.mp (h b hb.1)).resolve_left hb.2)
      refine ⟨a :: ys, List.nodup_cons.mpr ⟨by simp [m], d⟩, ?_⟩
      intro b
      by_cases e : b = a <;> simp [e, m, ha]
    · apply ih
      intro b hb
      exact (List.mem_cons.mp (h b hb)).resolve_left (by rintro rfl; contradiction)

theorem transport {p : α → Prop} {q : β → Prop} (fin : FiniteP p) (f : α → β)
    (inj : ∀ a b, p a → p b → f a = f b → a = b)
    (im : ∀ y, q y ↔ ∃ x, p x ∧ f x = y) : card q = card p := by
  obtain ⟨xs,d,m⟩ := fin
  have h : Lists q (xs.map f) := by
    constructor
    · unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem
        (fun {a b} ha hb ne e => ne (inj a b ((m a).mp ha) ((m b).mp hb) e)) d
    · intro y
      simp only [List.mem_map, m, im]
  rw [card_eq h, List.length_map, card_eq (p := p) (xs := xs) ⟨d,m⟩]

theorem add_card {p q r : α → Prop} (hp : FiniteP p) (hq : FiniteP q)
    (dis : ∀ a, p a → q a → False) (union : ∀ a, r a ↔ p a ∨ q a) :
    card r = card p + card q := by
  obtain ⟨xs,hx⟩ := hp
  obtain ⟨ys,hy⟩ := hq
  have h : Lists r (xs ++ ys) := by
    constructor
    · exact List.pairwise_append.mpr ⟨hx.1,hy.1,by
        intro a ha b hb eq
        subst b
        exact dis a ((hx.2 a).mp ha) ((hy.2 a).mp hb)⟩
    · intro a
      simp only [List.mem_append,hx.2,hy.2,union]
  rw [card_eq h,List.length_append,card_eq hx,card_eq hy]
end Counting

noncomputable def A (n : Nat) := card (Unimodal n)
noncomputable def B (n : Nat) := card (Alternating n)

theorem sum_app (x y : Row) : (x ++ y).sum = x.sum + y.sum := by
  induction x <;> simp_all [Nat.add_assoc]

theorem sum_rev (x : Row) : x.reverse.sum = x.sum := by
  induction x <;> simp_all [sum_app,Nat.add_comm]

theorem le_top {x : Row} (h : Part x) {a : Nat} (ha : a ∈ x) : a ≤ top x := by
  induction x with
  | nil => simp at ha
  | cons b x ih =>
    simp only [Part,top] at h ⊢
    rcases List.mem_cons.mp ha with e|m
    · exact Nat.le_of_eq e
    · exact Nat.le_trans (ih h.2.2 m) h.2.1

def pool : Nat → List Row
  | 0 => [[]]
  | n+1 => [] :: (List.range (n+2)).flatMap fun a => (pool n).map (a :: ·)

theorem pool_mem {s : Row} {n : Nat} (h : Part s) (b : s.sum ≤ n) : s ∈ pool n := by
  induction n generalizing s with
  | zero =>
    cases s <;> simp [pool,Part] at * <;> omega
  | succ n ih =>
    cases s with
    | nil => simp [pool]
    | cons a t =>
      simp only [List.sum_cons,Part] at b h
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr
          ⟨t,ih h.2.2 (by omega),rfl⟩⟩))

def Good (n : Nat) (p : Pair) : Prop :=
  Part p.1 ∧ Part p.2 ∧ p.1.sum + p.2.sum = n

theorem fin {n : Nat} {P : Pair → Prop} (h : ∀ p, P p → Good n p) : FiniteP P := by
  apply bounded ((pool n).flatMap fun r => (pool n).map fun l => (r,l))
  rintro ⟨r,l⟩ hp
  obtain ⟨a,b,c⟩ := h _ hp
  exact List.mem_flatMap.mpr ⟨r,pool_mem a (Nat.le.intro c),
    List.mem_map.mpr ⟨l,pool_mem b (by simp at c; omega),rfl⟩⟩


/- Canonical cut immediately before the first maximum. -/
def U (n : Nat) (p : Pair) := Good n p ∧ top p.2 < top p.1
def V (n : Nat) (p : Pair) := Good n p ∧
  top p.2 ≤ top p.1 ∧ top p.1 ≤ top p.2 + 1
def join (p : Pair) := p.2.reverse ++ p.1

theorem canonical {l r : Row} (a : Part l) (b : Part r)
    (pos : 0 < l.sum + r.sum) :
    ∃ x y : Row, Part x ∧ Part y ∧ top x < top y ∧
      x.reverse ++ y = l.reverse ++ r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp at pos
    | cons i t => exact ⟨[],i::t,a,b,by simp [Part,top] at *; omega,rfl⟩
  | cons i l ih =>
    by_cases h : top r ≤ i
    · simp only [Part] at a
      obtain ⟨x,y,hx,hy,lt,e⟩ := ih a.2.2 (r := i::r) ⟨a.1,h,b⟩ (by
        simp only [List.sum_cons]; omega)
      exact ⟨x,y,hx,hy,lt,by simpa using e⟩
    · exact ⟨i::l,r,a,b,by change i < top r; omega,rfl⟩

theorem extra {l r x y z : Row}
    (a : Part r) (b : Part x) (lt' : top x < top y)
    (e : x.reverse = l.reverse ++ z) (f : r = z ++ y) : z = [] := by
  cases z with
  | nil => rfl
  | cons i t =>
    have h : i ≤ top x := le_top b (by rw [← List.mem_reverse,e]; simp)
    have g : top y ≤ top r := by
      cases y with
      | nil => simp [top]
      | cons j u => exact le_top a (a := j) (by rw [f]; simp)
    rw [f] at g
    change top y ≤ i at g
    omega

theorem join_inj {n : Nat} (p q : Pair) (a : U n p) (b : U n q)
    (e : join p = join q) : p = q := by
  rcases p with ⟨r,l⟩
  rcases q with ⟨y,x⟩
  change l.reverse ++ r = x.reverse ++ y at e
  rcases List.append_eq_append_iff.mp e with ⟨z,h,k⟩ | ⟨z,h,k⟩
  · have ez := extra a.1.1 b.1.2.1 b.2 h k
    subst z
    simp at h k
    simp [h,k]
  · have ez := extra b.1.1 a.1.2.1 a.2 h k
    subst z
    simp at h k
    simp [h,k]

theorem count_A {n : Nat} (hn : 0 < n) : A n = card (U n) := by
  apply transport (fin (n := n) (fun _ h => h.1)) join join_inj
  intro s
  constructor
  · rintro ⟨hs,l,r,a,b,rfl⟩
    simp only [sum_app,sum_rev] at hs
    obtain ⟨x,y,hx,hy,lt,e⟩ := canonical a b (by omega)
    have h := congrArg List.sum e
    simp only [sum_app,sum_rev] at h
    exact ⟨(y,x),⟨⟨hy,hx,by simp; omega⟩,lt⟩,e⟩
  · rintro ⟨⟨r,l⟩,⟨⟨a,b,c⟩,_⟩,rfl⟩
    exact ⟨by simpa [join,sum_app,sum_rev,Nat.add_comm] using c, l,r,b,a,rfl⟩

/- Interleaving is inverse to splitting the odd and even positions. -/
def Balanced (p : Pair) : Prop :=
  p.2.length ≤ p.1.length ∧ p.1.length ≤ p.2.length + 1

def weave : Row → Row → Row
  | [], _ => []
  | a::r, l => a :: weave l r
termination_by r l => r.length + l.length
decreasing_by simp; omega

theorem split_weave (r l : Row) (h : Balanced (r,l)) :
    split (weave r l) = (r,l) := by
  cases r with
  | nil =>
    have : l = [] := by simpa [Balanced] using h
    simp [this,weave,split]
  | cons a r =>
    have b : Balanced (l,r) := by simp [Balanced] at *; omega
    rw [weave, split, split_weave l r b]
termination_by r.length + l.length
decreasing_by all_goals simp_all <;> omega

theorem split_spec (s : Row) :
    Balanced (split s) ∧ (split s).1.sum + (split s).2.sum = s.sum ∧
      weave (split s).1 (split s).2 = s := by
  induction s with
  | nil => simp [split,weave,Balanced]
  | cons a s ih =>
    obtain ⟨b,h,e⟩ := ih
    simp only [Balanced,split,List.length_cons,List.sum_cons] at b ⊢
    exact ⟨⟨by omega,by omega⟩,by omega,by rw [weave,e]⟩

def W (n : Nat) (p : Pair) := Good n p ∧ Balanced p
/-- Explicit finiteness of both predicates on the original compositions. -/
theorem finite_compositions (n : Nat) :
    FiniteP (Unimodal n) ∧ FiniteP (Alternating n) := by
  obtain ⟨xs,_,m⟩ := fin (n := n) (P := Good n) (fun _ h => h)
  constructor
  · apply bounded (xs.map join)
    rintro _ ⟨e,l,r,a,b,rfl⟩
    simp only [sum_app,sum_rev] at e
    exact List.mem_map.mpr ⟨(r,l),(m _).mpr ⟨b,a,by simp; omega⟩,rfl⟩
  · apply bounded (xs.map fun p => weave p.1 p.2)
    rintro s ⟨e,a,b⟩
    obtain ⟨_,h,k⟩ := split_spec s
    exact List.mem_map.mpr ⟨split s,(m _).mpr ⟨a,b,h.trans e⟩,k⟩

/-- An independent presentation of the distance-two inequalities. -/
def EveryOther : Row → Prop
  | [] => True
  | [a] => 0 < a
  | [a,b] => 0 < a ∧ 0 < b
  | a::b::c::t => 0 < a ∧ c ≤ a ∧ EveryOther (b::c::t)

theorem alternating_iff (n : Nat) (s : Row) :
    Alternating n s ↔ s.sum = n ∧ EveryOther s := by
  unfold Alternating
  apply and_congr_right
  intro _hs
  clear _hs
  induction s with
  | nil => simp [EveryOther,split,Part]
  | cons a t ih =>
    match t with
    | [] => simp [EveryOther,split,Part,top]
    | [b] => simp [EveryOther,split,Part,top]
    | b::c::u =>
      rw [EveryOther,← ih]
      simp only [split,Part.eq_2,top.eq_2,and_assoc,and_left_comm,and_comm]


theorem count_B (n : Nat) : B n = card (W n) := by
  apply transport (fin (n := n) (fun _ h => h.1)) (fun p => weave p.1 p.2)
  · rintro ⟨r,l⟩ ⟨x,y⟩ a b e
    exact (split_weave r l a.2).symm.trans ((congrArg split e).trans (split_weave x y b.2))
  · intro s
    obtain ⟨b,h,e⟩ := split_spec s
    constructor
    · rintro ⟨hs,a,c⟩
      exact ⟨split s,⟨⟨a,c,h.trans hs⟩,b⟩,e⟩
    · rintro ⟨⟨r,l⟩,⟨⟨a,c,d⟩,f⟩,rfl⟩
      change (split (weave r l)).1.sum + (split (weave r l)).2.sum = _ at h
      rw [split_weave r l f] at h
      unfold Alternating
      simp only [split_weave r l f]
      exact ⟨h.symm.trans d,a,c⟩


/- Ferrers conjugation. 'grow k' adds one cell to each of the
   first k columns, padding the old column heights by zeros. -/
def grow : Nat → Row → Row
  | 0, _ => []
  | k+1, [] => 1 :: grow k []
  | k+1, a::s => (a+1) :: grow k s

def tr : Row → Row
  | [] => []
  | a::s => grow a (tr s)

theorem grow_spec (k : Nat) (s : Row) (h : Part s) (b : s.length ≤ k) :
    Part (grow k s) ∧ (grow k s).length = k ∧
    (grow k s).sum = k + s.sum ∧ top (grow k s) ≤ top s + 1 ∧
    (0 < k → top (grow k s) = top s + 1) := by
  induction k generalizing s with
  | zero =>
    have : s = [] := by simpa using b
    simp [this,grow,Part,top]
  | succ k ih =>
    cases s with
    | nil =>
      obtain ⟨p,l,w,t,_⟩ := ih [] trivial (by simp)
      change top (grow k []) ≤ 1 at t
      simp only [List.sum_nil] at w
      simp only [grow,Part,List.length_cons,List.sum_cons,List.sum_nil]
      exact ⟨⟨by decide,t,p⟩,by omega,by omega,by exact Nat.le_refl _,fun _ => rfl⟩
    | cons a s =>
      simp only [List.length_cons,Part] at h b
      obtain ⟨p,l,w,t,_⟩ := ih s h.2.2 (by omega)
      simp only [grow,Part,List.length_cons,List.sum_cons]
      exact ⟨⟨by omega,by omega,p⟩,by omega,by omega,Nat.le_refl _,fun _ => rfl⟩

theorem tr_grow (k : Nat) (s : Row) (b : s.length ≤ k) (pos : 0 < k) :
    tr (grow k s) = k :: tr s := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      cases s with
      | nil => rfl
      | cons a t =>
        have : t = [] := by simpa using b
        subst t
        rfl
    | succ k =>
      cases s with
      | nil =>
        rw [grow,tr.eq_2,ih [] (by simp) (by omega)]
        rfl
      | cons a s =>
        rw [grow,tr,ih s (by simpa using b) (by omega),grow]
        rfl

theorem tr_spec (s : Row) (h : Part s) :
    Part (tr s) ∧ (tr s).length = top s ∧ top (tr s) = s.length ∧
    (tr s).sum = s.sum ∧ tr (tr s) = s := by
  induction s with
  | nil => simp [tr,Part,top]
  | cons a s ih =>
    obtain ⟨pos,le,p⟩ := h
    obtain ⟨q,l,t,w,e⟩ := ih p
    have b : (tr s).length ≤ a := l ▸ le
    obtain ⟨q',l',w',_,t'⟩ := grow_spec a (tr s) q b
    rw [tr]
    exact ⟨q',l',(t' pos).trans (congrArg Nat.succ t),by rw [w',w,List.sum_cons],
      by rw [tr_grow a (tr s) b pos,e]⟩

def flipRows (p : Pair) : Pair := (tr p.1,tr p.2)

theorem flip_spec {n : Nat} {p : Pair} (h : Good n p) :
    flipRows (flipRows p) = p ∧ Good n (flipRows p) ∧
    (V n p ↔ W n (flipRows p)) ∧ (W n p ↔ V n (flipRows p)) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨x,l,t,w,e⟩ := tr_spec _ a
  obtain ⟨y,m,u,v,f⟩ := tr_spec _ b
  simp only [flipRows,V,W,Good,Balanced,e,f,x,y,l,t,w,m,u,v,a,b,c]
  simp

theorem count_V (n : Nat) : B n = card (V n) := by
  rw [count_B]
  apply transport (fin (n := n) (fun _ h => h.1)) flipRows
  · intro p q a b e
    exact (flip_spec a.1).1.symm.trans ((congrArg flipRows e).trans (flip_spec b.1).1)
  · intro p
    constructor
    · intro h
      exact ⟨flipRows p,(flip_spec h.1).2.2.2.mp h,(flip_spec h.1).1⟩
    · rintro ⟨q,h,rfl⟩
      exact (flip_spec h.1).2.2.1.mp h


/- Main bijection. A unique maximum is lowered in place.
   One copy of a repeated maximum moves to the other side. -/
def EqualMax (n : Nat) (p : Pair) := Good n p ∧ top p.1 = top p.2
def GapOne (n : Nat) (p : Pair) := Good n p ∧ top p.1 = top p.2 + 1
def GE (n : Nat) (p : Pair) := Good n p ∧ top p.2 ≤ top p.1
def Single (n : Nat) (p : Pair) := U n p ∧ top p.1.tail < top p.1
def Repeated (n : Nat) (p : Pair) := U n p ∧ top p.1.tail = top p.1

def put (a : Nat) (s : Row) : Row := if a = 0 then s else a :: s
def raiseR (p : Pair) : Pair := ((top p.1 + 1) :: p.1.tail, p.2)
def lowerR (p : Pair) : Pair := (put (top p.1 - 1) p.1.tail, p.2)
def moveR (p : Pair) : Pair := ((top p.2 + 1) :: p.1, p.2.tail)
def moveL (p : Pair) : Pair := (p.1.tail, put (top p.1 - 1) p.2)

theorem tail_spec {s : Row} (h : Part s) :
    Part s.tail ∧ top s.tail ≤ top s ∧ top s + s.tail.sum = s.sum ∧
    put (top s) s.tail = s ∧ (top s = 0 → s = []) := by
  cases s with
  | nil => simp [Part,top,put]
  | cons a t =>
    obtain ⟨pos,le,p⟩ := h
    simp [top.eq_2,put,Nat.ne_of_gt pos,le,p]

theorem put_spec {a : Nat} {s : Row} (h : Part s) (b : top s ≤ a) :
    Part (put a s) ∧ top (put a s) = a ∧ (put a s).tail = s ∧
    (put a s).sum = a + s.sum := by
  by_cases e : a = 0
  · have f := (tail_spec h).2.2.2.2 (by omega)
    simp [e,f,put,Part,top]
  · simp [put,e,Part,h,b,Nat.pos_of_ne_zero e,top.eq_2]

theorem single_up {n : Nat} (hn : 0 < n) (p : Pair) (h : GE n p) :
    Single (n+1) (raiseR p) ∧ lowerR (raiseR p) = p := by
  obtain ⟨⟨a,b,c⟩,le⟩ := h
  obtain ⟨t,d,s,e,z⟩ := tail_spec a
  have pos : 0 < top p.1 := by
    apply Nat.pos_of_ne_zero
    intro h0
    have r := z (by omega)
    have l := (tail_spec b).2.2.2.2 (by omega)
    simp [r,l] at c
    omega
  simp only [Single,U,Good,raiseR,lowerR,List.tail_cons,top.eq_2,List.sum_cons,
    Nat.add_sub_cancel,e]
  exact ⟨⟨⟨⟨⟨by omega,by omega,t⟩,b,by omega⟩,by omega⟩,by omega⟩,trivial⟩

theorem single_down {n : Nat} (p : Pair) (h : Single (n+1) p) :
    GE n (lowerR p) ∧ raiseR (lowerR p) = p := by
  obtain ⟨⟨⟨a,b,c⟩,le⟩,lt⟩ := h
  obtain ⟨t,_,s,e,_⟩ := tail_spec a
  obtain ⟨u,v,w,y⟩ := put_spec (a := top p.1 - 1) t (by omega)
  have f : top p.1 :: p.1.tail = p.1 := by
    have k : top p.1 ≠ 0 := by omega
    simpa [put,k] using e
  simp only [GE,Good,raiseR,lowerR,v,w,y,Nat.sub_add_cancel (show 1 ≤ top p.1 by omega),f]
  exact ⟨⟨⟨u,b,by omega⟩,by omega⟩,trivial⟩

theorem repeat_up {n : Nat} (p : Pair) (h : GapOne n p) :
    Repeated (n+1) (moveR p) ∧ moveL (moveR p) = p := by
  obtain ⟨⟨a,b,c⟩,le⟩ := h
  obtain ⟨t,d,s,e,_⟩ := tail_spec b
  simp only [Repeated,U,Good,moveL,moveR,List.tail_cons,top.eq_2,List.sum_cons,
    Nat.add_sub_cancel,e]
  exact ⟨⟨⟨⟨⟨by omega,by omega,a⟩,t,by omega⟩,by omega⟩,le⟩,trivial⟩

theorem repeat_down {n : Nat} (p : Pair) (h : Repeated (n+1) p) :
    GapOne n (moveL p) ∧ moveR (moveL p) = p := by
  obtain ⟨⟨⟨a,b,c⟩,le⟩,eq⟩ := h
  obtain ⟨t,_,s,e,_⟩ := tail_spec a
  obtain ⟨u,v,w,y⟩ := put_spec (a := top p.1 - 1) b (by omega)
  have f : top p.1 :: p.1.tail = p.1 := by
    have k : top p.1 ≠ 0 := by omega
    simpa [put,k] using e
  simp only [GapOne,Good,moveL,moveR,v,w,y,Nat.sub_add_cancel (show 1 ≤ top p.1 by omega),f]
  exact ⟨⟨⟨t,u,by omega⟩,eq⟩,trivial⟩


theorem via_inverse {P Q : Pair → Prop} (hp : FiniteP P) (f g : Pair → Pair)
    (a : ∀ p, P p → Q (f p) ∧ g (f p) = p)
    (b : ∀ p, Q p → P (g p) ∧ f (g p) = p) : card Q = card P := by
  apply transport hp f
  · intro p q u v h
    exact (a p u).2.symm.trans ((congrArg g h).trans (a q v).2)
  · intro y
    constructor
    · intro h
      exact ⟨g y,(b y h).1,(b y h).2⟩
    · rintro ⟨x,h,rfl⟩
      exact (a x h).1

theorem pair_count (n : Nat) (hn : 0 < n) :
    card (U (n+1)) = card (U n) + card (V n) := by
  have fe : FiniteP (EqualMax n) := fin (n := n) (fun _ h => h.1)
  have fd : FiniteP (GapOne n) := fin (n := n) (fun _ h => h.1)
  have fu : FiniteP (U n) := fin (n := n) (fun _ h => h.1)
  have fg : FiniteP (GE n) := fin (n := n) (fun _ h => h.1)
  have fs : FiniteP (Single (n+1)) := fin (n := n+1) (fun _ h => h.1.1)
  have fr : FiniteP (Repeated (n+1)) := fin (n := n+1) (fun _ h => h.1.1)
  have c1 : card (GE n) = card (U n) + card (EqualMax n) := by
    apply add_card fu fe
    · intro p a b
      exact (Nat.ne_of_lt a.2) b.2.symm
    · intro p
      simp only [GE,U,EqualMax,← and_or_left]
      exact and_congr_right (fun _ => by omega)
  have c2 : card (V n) = card (EqualMax n) + card (GapOne n) := by
    apply add_card fe fd
    · intro p a b
      have := a.2
      have := b.2
      omega
    · intro p
      simp only [V,EqualMax,GapOne,← and_or_left]
      exact and_congr_right (fun _ => by omega)
  have c3 : card (U (n+1)) = card (Single (n+1)) + card (Repeated (n+1)) := by
    apply add_card fs fr
    · intro p a b
      exact (Nat.ne_of_lt a.2) b.2
    · intro p
      simp only [Single,Repeated,← and_or_left]
      exact ⟨fun h => ⟨h,Nat.lt_or_eq_of_le (tail_spec h.1.1).2.1⟩,And.left⟩
  rw [c3,via_inverse fg raiseR lowerR (single_up hn) single_down,
    via_inverse fd moveR moveL repeat_up repeat_down,c1,c2,Nat.add_assoc]

/-- Additive form, with no truncation of natural subtraction. -/
theorem reid_add (m : Nat) (hm : 1 ≤ m) : A (m+1) = A m + B m := by
  rw [count_A (by omega : 0 < m+1),count_A hm,count_V,pair_count m hm]

/-- The formula exactly as indexed in OEIS A001523, November 26, 2026. -/
theorem reid (n : Nat) (hn : 2 ≤ n) : A n - A (n-1) = B (n-1) := by
  have e := reid_add (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at e
  omega


/- A second bijection, with a free positive threshold k.
   Remove k cells from the first row and transfer its remainder.
   The first and second partitions exchange roles. -/
def Ahead (k n : Nat) (p : Pair) := Good n p ∧ top p.2 + k ≤ top p.1
def Behind (k n : Nat) (p : Pair) := Good n p ∧ top p.2 ≤ top p.1 + k

def down (k : Nat) (p : Pair) : Pair := (put (top p.1 - k) p.2, p.1.tail)
def up (k : Nat) (p : Pair) : Pair := ((top p.1 + k) :: p.2, p.1.tail)

theorem shift (k n : Nat) (hk : 0 < k) :
    card (Ahead k (n+k)) = card (Behind k n) := by
  apply via_inverse (fin (n := n) (fun _ h => h.1)) (up k) (down k)
  · rintro p ⟨⟨a,b,c⟩,le⟩
    obtain ⟨t,d,s,e,_⟩ := tail_spec a
    simp only [Ahead,Good,up,down,List.tail_cons,top.eq_2,List.sum_cons,
      Nat.add_sub_cancel,e]
    exact ⟨⟨⟨⟨by omega,le,b⟩,t,by omega⟩,by omega⟩,trivial⟩
  · rintro p ⟨⟨a,b,c⟩,le⟩
    obtain ⟨t,d,s,e,_⟩ := tail_spec a
    obtain ⟨u,v,w,y⟩ := put_spec (a := top p.1 - k) b (by omega)
    have f : top p.1 :: p.1.tail = p.1 := by
      have j : top p.1 ≠ 0 := by omega
      simpa [put,j] using e
    simp only [Behind,Good,up,down,v,w,y,Nat.sub_add_cancel (show k ≤ top p.1 by omega),f]
    exact ⟨⟨⟨u,t,by omega⟩,d⟩,trivial⟩

theorem reid_via_shift (n : Nat) (hn : 1 ≤ n) : A (n+1) = A n + B n := by
  rw [count_A (by omega : 0 < n+1),count_A hn,count_V]
  change card (Ahead 1 (n+1)) = _
  rw [shift 1 n (by decide)]
  let swappedV := fun p : Pair => Good n p ∧ top p.1 ≤ top p.2 ∧ top p.2 ≤ top p.1 + 1
  have swappedCard : card swappedV = card (V n) := by
    apply via_inverse (fin (n := n) (fun _ h => h.1)) Prod.swap Prod.swap
    · rintro ⟨r,l⟩ ⟨⟨a,b,c⟩,le⟩
      exact ⟨⟨⟨b,a,by simpa [Nat.add_comm] using c⟩,le⟩,rfl⟩
    · rintro ⟨r,l⟩ ⟨⟨a,b,c⟩,le⟩
      exact ⟨⟨⟨b,a,by simpa [Nat.add_comm] using c⟩,le⟩,rfl⟩
  rw [← swappedCard]
  apply add_card (fin (n := n) (fun _ h => h.1)) (fin (n := n) (fun _ h => h.1))
  · intro p a b
    exact Nat.not_le_of_lt a.2 b.2.1
  · intro p
    simp only [Behind,swappedV,U,← and_or_left]
    exact and_congr_right (fun _ => by omega)

#print axioms shift
#print axioms reid_via_shift
#print axioms reid_add
#print axioms reid
end Reid

