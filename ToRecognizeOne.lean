/-!
# To recognize one, we must count to two.
Marek Španěl · 24 December 2026 · DOI 10.5281/zenodo.25613490 (reserved)

Lean 4.19.0. No dependencies beyond Init.
The concluding statements are in the namespace ToRecognizeOne.
-/

/-! Finite occurrence lists. A normal form needs no order on the alphabet. -/
set_option autoImplicit false
-- Check each certificate before starting the next.
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace H3.Alphabet
universe u v w z
abbrev Op (A : Type u) := A → A → A
def pairs {A : Type u} (s : Op A) (l r : List A) :=
  l.flatMap fun i => r.map (s i)
def counts {A : Type u} [DecidableEq A] (c : Nat) (l : List A) : A → Nat :=
  fun i => min c (l.count i)
def presents {A : Type u} [DecidableEq A] {T : Type w}
    (c : Nat) (s : Op A) (m : Op T) (p : List A → T) : Prop :=
  0<c ∧
  (∀ x, ∃ l, l≠[] ∧ p l=x) ∧
  (∀ l r, l≠[] → r≠[] → (p l=p r ↔ counts c l=counts c r)) ∧
  (∀ l r, l≠[] → r≠[] → m (p l) (p r)=p (pairs s l r))

abbrev Carrier (A : Type u) [DecidableEq A] (c : Nat) :=
  {x : A → Nat // ∃ l, l≠[] ∧ counts c l=x}
def letter {A : Type u} {T : Type w} (p : List A → T) (x : T) : Prop :=
  ∃ i, p [i]=x
def isom {T : Type w} {U : Type z} (m : Op T) (n : Op U) (f : T → U) (g : U → T) : Prop :=
  (∀ x, g (f x)=x) ∧ (∀ y, f (g y)=y) ∧ (∀ x y, f (m x y)=n (f x) (f y))

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem lengthMono {l k : List A} (h : ∀ i, l.count i ≤ k.count i) :
    l.length ≤ k.length := by
  induction l generalizing k with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have p0 := h a
    rw [List.count_cons_self] at p0
    have mem : a ∈ k := List.count_pos_iff.mp (by omega)
    have hh := ih (k:=k.erase a) (by
      intro i
      have hi := h i
      rw [List.count_cons] at hi
      rw [List.count_erase]
      generalize (if (a == i)=true then 1 else 0) = w at hi ⊢
      omega)
    rw [List.length_erase_of_mem mem] at hh
    have := List.length_pos_iff.mpr (List.ne_nil_of_mem mem)
    rw [List.length_cons]
    omega

theorem tightCounts {l k : List A} (h : ∀ i, l.count i ≤ k.count i)
    (len : k.length ≤ l.length) (i : A) : l.count i=k.count i := by
  have v := h i
  apply Classical.byContradiction
  intro e
  have u : (i::l).length ≤ k.length := lengthMono (by
    intro j
    by_cases ij : i=j
    · subst j
      rw [List.count_cons_self]
      omega
    · rw [List.count_cons_of_ne ij]
      exact h j)
  rw [List.length_cons] at u
  omega

def trim (cap : Nat) : List A → List A
  | [] => []
  | i::l => if l.count i<cap then i::trim cap l else trim cap l

theorem trimCount (cap : Nat) (l : List A) (i : A) :
    (trim cap l).count i=min cap (l.count i) := by
  induction l with
  | nil => simp [trim]
  | cons a l ih =>
    by_cases ai : a=i
    · subst a
      rw [trim, List.count_cons_self]
      split
      · rw [List.count_cons_self,ih]; omega
      · rw [ih]; omega
    · rw [trim, List.count_cons_of_ne ai]
      split
      · rw [List.count_cons_of_ne ai,ih]
      · exact ih

theorem trimMem (hc : 0<c) (l : List A) (i : A) :
    i∈trim c l ↔ i∈l := by
  rw [← List.count_pos_iff,trimCount,← List.count_pos_iff]
  omega

theorem trimNonempty (hc : 0<c) {l : List A} (hl : l≠[]) :
    trim c l≠[] := by
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l hl
  exact List.ne_nil_of_mem ((trimMem hc l i).mpr hi)

#print axioms lengthMono
#print axioms tightCounts
#print axioms trimCount
#print axioms trimMem
#print axioms trimNonempty
end H3.Alphabet

/-! Capping counts before a map or an addition. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

omit [DecidableEq A] in
theorem countMap (f : A → B) (k : B) (l : List A) :
    (l.map f).count k=(l.filter (fun i => f i == k)).length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.count_cons,List.filter_cons,ih]
    by_cases h : f i=k <;> simp [h]

theorem mapAtLeast (f : A → B) (l : List A) (a : A) :
    l.count a ≤ (l.map f).count (f a) := by
  rw [countMap]
  have z : ((fun i => f i == f a) a)=true := by simp
  rw [← List.count_filter (l:=l) (p:=fun i => f i == f a) (a:=a) z]
  exact List.count_le_length

theorem mapLe {l k : List A} (f : A → B) (h : counts c l=counts c k) (v : B) :
    counts c (l.map f) v ≤ counts c (k.map f) v := by
  unfold counts
  by_cases hi : c≤(k.map f).count v
  · omega
  suffices (l.map f).count v ≤ (k.map f).count v by omega
  rw [countMap,countMap]
  apply lengthMono
  intro i
  by_cases eq : f i=v
  · have z : ((fun i => f i == v) i)=true := by simp [eq]
    rw [List.count_filter (p:=fun j => f j == v) (a:=i) z,
        List.count_filter (p:=fun j => f j == v) (a:=i) z]
    have w := mapAtLeast f k i
    rw [eq] at w
    have e := congrFun h i
    unfold counts at e
    omega
  · have ne : i∉l.filter (fun a => f a == v) := by simp [eq]
    rw [List.count_eq_zero.mpr ne]
    exact Nat.zero_le _

theorem mapSame {l k : List A} (f : A → B) (h : counts c l=counts c k) :
    counts c (l.map f)=counts c (k.map f) := by
  funext i
  exact Nat.le_antisymm (mapLe f h i) (mapLe f h.symm i)

theorem appendSame {l r l' r' : List A} (hl : counts c l=counts c l')
    (hr : counts c r=counts c r') :
    counts c (l++r)=counts c (l'++r') := by
  funext i
  have a := congrFun hl i
  have b := congrFun hr i
  unfold counts at *
  rw [List.count_append,List.count_append]
  omega

omit [DecidableEq A] in
theorem pairLength (l r : List A) (s : Op A) :
    (pairs s l r).length=l.length*r.length := by
  induction l with
  | nil => simp [pairs]
  | cons i l ih =>
    change (r.map (s i) ++ pairs s l r).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

omit [DecidableEq A] in
theorem pairNe {l r : List A} (s : Op A) (a : l≠[]) (b : r≠[]) :
    pairs s l r≠[] := by
  rw [← List.length_pos_iff,pairLength]
  exact Nat.mul_pos (List.length_pos_iff.mpr a) (List.length_pos_iff.mpr b)

#print axioms countMap
#print axioms mapAtLeast
#print axioms mapLe
#print axioms mapSame
#print axioms appendSame
#print axioms pairLength
#print axioms pairNe
end H3.Alphabet

/-! Well-defined multiplication, including zero and arbitrary repetitions. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

omit [DecidableEq A] in
theorem pairLeft (s : Op A) (l k r : List A) :
    pairs s (l++k) r=pairs s l r++pairs s k r := by
  simp [pairs]

theorem pairRight (s : Op A) (l k r : List A) :
    counts c (pairs s l (k++r))=counts c (pairs s l k++pairs s l r) := by
  funext i
  suffices (pairs s l (k++r)).count i=(pairs s l k).count i+(pairs s l r).count i by
    unfold counts
    rw [List.count_append,this]
  induction l with
  | nil => simp [pairs]
  | cons a l ih =>
    change ((k++r).map (s a) ++ pairs s l (k++r)).count i =
      (k.map (s a) ++ pairs s l k).count i + (r.map (s a) ++ pairs s l r).count i
    simp only [List.map_append,List.count_append]
    omega

omit [DecidableEq A] in
theorem pairAtom (s : Op A) (l : List A) (b : A) :
    pairs s l [b]=l.map (fun i => s i b) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change s a b :: pairs s l [b]=s a b :: _
    rw [ih]

omit [DecidableEq A] in
theorem atomPair (s : Op A) (a : A) (l : List A) :
    pairs s [a] l=l.map (s a) := by simp [pairs]

theorem pairSame (s : Op A) {l r l' r' : List A} (hl : counts c l=counts c l')
    (hr : counts c r=counts c r') :
    counts c (pairs s l r)=counts c (pairs s l' r') := by
  refine Eq.trans (b:=counts c (pairs s l r')) ?_ ?_
  · clear hl
    induction l with
    | nil => rfl
    | cons i l ih => exact appendSame (mapSame (s i) hr) ih
  · clear hr
    induction r' with
    | nil =>
      have hn : ∀ a : List A, pairs s a []=[] := by
        intro a
        induction a with
        | nil => rfl
        | cons i d ih => exact ih
      rw [hn,hn]
    | cons i k ih =>
      have h := mapSame (fun a => s a i) hl
      rw [← pairAtom s l i,← pairAtom s l' i] at h
      exact (pairRight (c:=c) s l [i] k).trans ((appendSame h ih).trans
        (pairRight (c:=c) s l' [i] k).symm)

omit [DecidableEq A] in
theorem pairMem (s : Op A) {l k : List A} {b : A} :
    b∈pairs s l k ↔ ∃ i∈l, ∃ j∈k, s i j=b := by
  simp only [pairs,List.mem_flatMap,List.mem_map]

#print axioms pairLeft
#print axioms pairRight
#print axioms pairAtom
#print axioms atomPair
#print axioms pairSame
#print axioms pairMem
end H3.Alphabet

/-! Construction on actual finitely supported vectors. Presentation laws. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

noncomputable def encode (a : A) (c : Nat) (l : List A) : Carrier A c :=
  if h : l=[] then ⟨counts c [a],[a],by simp,rfl⟩ else ⟨counts c l,l,h,rfl⟩

noncomputable def raw (x : Carrier A c) : List A := Classical.choose x.property
theorem rawSpec (x : Carrier A c) : raw x≠[] ∧ counts c (raw x)=x.val :=
  Classical.choose_spec x.property

noncomputable def multiply (s : Op A) (a : A) (c : Nat) : Op (Carrier A c) :=
  fun x y => encode a c (pairs s (raw x) (raw y))

theorem enc (a : A) (c : Nat) (l : List A) (h : l≠[]) :
    (encode a c l).val=counts c l := by simp [encode,h]

theorem make (s : Op A) (a : A) (hc : 0<c) :
    presents c s (multiply s a c) (encode a c) := by
  refine ⟨hc,?_,?_,?_⟩
  · intro x
    obtain ⟨h,e⟩ := rawSpec x
    exact ⟨_,h,Subtype.ext ((enc a c _ h).trans e)⟩
  · intro l k hl hk
    constructor
    · intro e
      rw [← enc a c _ hl,← enc a c _ hk,e]
    · intro g
      apply Subtype.ext
      rw [enc a c _ hl,enc a c _ hk,g]
  · intro l k hl hk
    obtain ⟨u,v⟩ := rawSpec (encode a c l)
    obtain ⟨r,t⟩ := rawSpec (encode a c k)
    apply Subtype.ext
    unfold multiply
    rw [enc a c _ (pairNe s u r),enc a c _ (pairNe s hl hk)]
    exact pairSame s (v.trans (enc a c _ hl)) (t.trans (enc a c _ hk))

theorem presents.agree (P : presents c s m p) {l k : List A}
    (hl : l≠[]) (hk : k≠[]) : p l=p k ↔ counts c l=counts c k :=
  P.2.2.1 l k hl hk

theorem presents.mix (P : presents c s m p) {l k : List A}
    (hl : l≠[]) (hk : k≠[]) : m (p l) (p k)=p (pairs s l k) :=
  P.2.2.2 l k hl hk

theorem presents.one (P : presents c s m p) (a b : A) :
    m (p [a]) (p [b])=p [s a b] :=
  P.mix (by simp) (by simp)

theorem presents.single (P : presents c s m p) {a b : A} (h : p [a]=p [b]) :
    a=b := by
  have e := congrFun ((P.agree (by simp) (by simp)).mp h) a
  by_cases eq : a=b
  · exact eq
  · have hc : 1≤c := P.1
    simp [counts,Ne.symm eq,Nat.min_eq_right hc] at e

#print axioms rawSpec
#print axioms enc
#print axioms make
#print axioms presents.agree
#print axioms presents.mix
#print axioms presents.one
#print axioms presents.single
end H3.Alphabet

/-! Normal representatives, support and extensionality. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

noncomputable def presents.rep (P : presents c s m p) (x : T) : List A :=
  trim c (Classical.choose (P.2.1 x))

noncomputable def presents.atN (P : presents c s m p) (x : T) (i : A) :=
  (P.rep x).count i

theorem presents.ne (P : presents c s m p) (x : T) : P.rep x≠[] :=
  trimNonempty P.1 (Classical.choose_spec (P.2.1 x)).1

theorem presents.back (P : presents c s m p) (x : T) : p (P.rep x)=x := by
  let v := Classical.choose (P.2.1 x)
  obtain ⟨hl,he⟩ : v≠[] ∧ p v=x := Classical.choose_spec (P.2.1 x)
  refine Eq.trans ?_ he
  apply (P.agree (P.ne x) hl).mpr
  funext i
  change min c ((trim c v).count i)=min c (v.count i)
  rw [trimCount]
  omega

theorem presents.bound (P : presents c s m p) (x : T) (i : A) :
    P.atN x i≤c := by
  unfold presents.atN presents.rep
  rw [trimCount]
  exact Nat.min_le_left _ _

theorem presents.eval (P : presents c s m p) {l : List A} (hl : l≠[]) (i : A) :
    P.atN (p l) i=min c (l.count i) := by
  have e := congrFun ((P.agree (P.ne (p l)) hl).mp (P.back _)) i
  exact (Nat.min_eq_right (P.bound (p l) i)).symm.trans e

theorem presents.ext (P : presents c s m p) {x y : T}
    (h : ∀ i, P.atN x i=P.atN y i) : x=y := by
  have e : p (P.rep x)=p (P.rep y) :=
    (P.agree (P.ne _) (P.ne _)).mpr (funext fun i => congrArg (min c) (h i))
  rwa [P.back,P.back] at e

theorem presents.pos (P : presents c s m p) (x : T) :
    ∃ i, 0<P.atN x i := by
  obtain ⟨i,h⟩ := List.exists_mem_of_ne_nil _ (P.ne x)
  exact ⟨i,List.count_pos_iff.mpr h⟩

theorem presents.mem (P : presents c s m p) {l : List A} (hl : l≠[]) (i : A) :
    0<P.atN (p l) i ↔ i∈l := by
  rw [P.eval hl,← List.count_pos_iff]
  have := P.1
  omega

theorem presents.atSingle (P : presents c s m p) (i j : A) :
    P.atN (p [i]) j=if i=j then 1 else 0 := by
  rw [P.eval (by simp)]
  have := P.1
  by_cases e : i=j
  · subst i
    simp
    omega
  · simp [e]

theorem presents.weightEq (P : presents c s m p) {x y : T}
    (h : ∀ i, P.atN x i≤P.atN y i) (e : (P.rep y).length≤(P.rep x).length) :
    x=y := P.ext (tightCounts h e)

#print axioms presents.ne
#print axioms presents.back
#print axioms presents.bound
#print axioms presents.eval
#print axioms presents.ext
#print axioms presents.pos
#print axioms presents.mem
#print axioms presents.atSingle
#print axioms presents.weightEq
end H3.Alphabet

/-! Only a product of two letters is a letter when the cap is at least two. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

omit [DecidableEq A] in
theorem oneList {l : List A} (h : l.length=1) : ∃ a, l=[a] := by
  cases l with
  | nil => simp at h
  | cons a t =>
    simp at h
    exact ⟨a,by rw [h]⟩

theorem presents.singleCount (P : presents c s m p) (hc : 2≤c)
    {l : List A} (h : l≠[]) :
    letter p (p l) ↔ l.length=1 := by
  constructor
  · rintro ⟨b,hb⟩
    have e : ∀ i, l.count i≤[b].count i := by
      intro i
      have g := congrFun ((P.agree (by simp) h).mp hb) i
      have k : [b].count i≤1 := List.count_le_length
      unfold counts at g
      omega
    have a := lengthMono e
    have b0 := List.length_pos_iff.mpr h
    rw [List.length_singleton] at a
    omega
  · intro e
    obtain ⟨a,rfl⟩ := oneList e
    exact ⟨a,rfl⟩

theorem presents.singleProd (P : presents c s m p) (hc : 2≤c) (x y : T) :
    letter p (m x y) ↔ letter p x ∧ letter p y := by
  obtain ⟨l,hl,rfl⟩ := P.2.1 x
  obtain ⟨k,hk,rfl⟩ := P.2.1 y
  rw [P.mix hl hk,P.singleCount hc (pairNe s hl hk),
    P.singleCount hc hl,P.singleCount hc hk,pairLength]
  have u := List.length_pos_iff.mpr hl
  have v := List.length_pos_iff.mpr hk
  constructor
  · have l1 := Nat.le_mul_of_pos_right l.length v
    have l2 := Nat.le_mul_of_pos_left k.length u
    omega
  · rintro ⟨e,f⟩
    rw [e,f]

theorem presents.inProd (P : presents c s m p) (x y : T) (a : A) :
    0<P.atN (m x y) a ↔ ∃ i, 0<P.atN x i ∧ ∃ j, 0<P.atN y j ∧ s i j=a := by
  obtain ⟨l,hl,rfl⟩ := P.2.1 x
  obtain ⟨k,hk,rfl⟩ := P.2.1 y
  rw [P.mix hl hk,P.mem (pairNe s hl hk),pairMem]
  exact exists_congr fun i => and_congr (P.mem hl i).symm
    (exists_congr fun j => and_congr (P.mem hk j).symm Iff.rfl)

theorem presents.inLeft (P : presents c s m p) (i : A) (y : T) (j : A) :
    0<P.atN (m (p [i]) y) j ↔ ∃ b, 0<P.atN y b ∧ s i b=j := by
  simp only [P.inProd,P.mem (List.cons_ne_nil i []),List.mem_singleton,
    exists_eq_left]

theorem presents.inRight (P : presents c s m p) (x : T) (b : A) (j : A) :
    0<P.atN (m x (p [b])) j ↔ ∃ a, 0<P.atN x a ∧ s a b=j := by
  simp only [P.inProd,P.mem (List.cons_ne_nil b []),List.mem_singleton,
    exists_eq_left]

#print axioms oneList
#print axioms presents.singleCount
#print axioms presents.singleProd
#print axioms presents.inProd
#print axioms presents.inLeft
#print axioms presents.inRight
end H3.Alphabet

/-! Two distributivities in a single presentation. No associativity of the given product. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

noncomputable def presents.add (P : presents c s m p) (x y : T) : T :=
  p (P.rep x ++ P.rep y)

theorem presents.addN (P : presents c s m p) (x y : T) (i : A) :
    P.atN (P.add x y) i=min c (P.atN x i+P.atN y i) := by
  unfold presents.add
  rw [P.eval (List.append_ne_nil_of_left_ne_nil (P.ne x) _),List.count_append]
  rfl

theorem presents.join (P : presents c s m p) {l k : List A} (hl : l≠[]) (hk : k≠[]) :
    P.add (p l) (p k)=p (l++k) := by
  apply P.ext
  intro i
  rw [P.addN,P.eval hl,P.eval hk,P.eval (List.append_ne_nil_of_left_ne_nil hl _),
    List.count_append]
  omega

theorem presents.assoc (P : presents c s m p) (x y z : T) :
    P.add (P.add x y) z=P.add x (P.add y z) := by
  apply P.ext
  intro i
  simp only [P.addN]
  omega

theorem presents.distL (P : presents c s m p) (x y z : T) :
    m x (P.add y z)=P.add (m x y) (m x z) := by
  obtain ⟨a,u,rfl⟩ := P.2.1 x
  obtain ⟨b,v,rfl⟩ := P.2.1 y
  obtain ⟨f,w,rfl⟩ := P.2.1 z
  rw [P.join v w,P.mix u (List.append_ne_nil_of_left_ne_nil v _),P.mix u v,
    P.mix u w,P.join (pairNe s u v) (pairNe s u w)]
  exact (P.agree (pairNe s u (List.append_ne_nil_of_left_ne_nil v _))
      (List.append_ne_nil_of_left_ne_nil (pairNe s u v) _)).mpr (pairRight s a b f)

theorem presents.distR (P : presents c s m p) (x y z : T) :
    m (P.add x y) z=P.add (m x z) (m y z) := by
  obtain ⟨a,u,rfl⟩ := P.2.1 x
  obtain ⟨b,v,rfl⟩ := P.2.1 y
  obtain ⟨f,w,rfl⟩ := P.2.1 z
  rw [P.join u v,P.mix (List.append_ne_nil_of_left_ne_nil u _) w,P.mix u w,
    P.mix v w,P.join (pairNe s u w) (pairNe s v w),pairLeft]

theorem presents.parts (P : presents c s m p) {x : T} (h : ¬letter p x) :
    ∃ a y, x=P.add (p [a]) y := by
  obtain ⟨l,u,rfl⟩ := P.2.1 x
  cases l with
  | nil => exact (u rfl).elim
  | cons a l =>
    have hne : l≠[] := by
      intro e
      subst l
      exact h ⟨a,rfl⟩
    exact ⟨a,p l,(P.join (List.cons_ne_nil a []) hne).symm⟩

#print axioms presents.addN
#print axioms presents.join
#print axioms presents.assoc
#print axioms presents.distL
#print axioms presents.distR
#print axioms presents.parts
end H3.Alphabet

/-! Bag induction and the extraction of an occurrence. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem presents.casesAdd (P : presents c s m p) (φ : T → Prop)
    (base : ∀ a, φ (p [a])) (step : ∀ x y, φ x → φ y → φ (P.add x y))
    (x : T) : φ x := by
  obtain ⟨l,u,rfl⟩ := P.2.1 x
  induction l with
  | nil => exact (u rfl).elim
  | cons a l ih =>
    by_cases h : l=[]
    · subst l
      exact base a
    · have h0 := step (p [a]) (p l) (base a) (ih h)
      rw [P.join (List.cons_ne_nil a []) h] at h0
      exact h0

theorem presents.partMem (P : presents c s m p) (x y : T) (a : A) :
    0<P.atN (P.add x y) a ↔ 0<P.atN x a ∨ 0<P.atN y a := by
  rw [P.addN]
  have := P.1
  omega

theorem presents.split (P : presents c s m p) {x : T} {a : A} (h : 0<P.atN x a) :
    x=p [a] ∨ ∃ y, x=P.add (p [a]) y := by
  have ha := List.count_pos_iff.mp h
  let l := (P.rep x).erase a
  have e : x=p (a::l) := by
    refine Eq.trans (P.back x).symm ?_
    apply (P.agree (P.ne x) (by simp)).mpr
    funext j
    unfold counts l
    by_cases g : a=j
    · subst j
      rw [List.count_cons_self,List.count_erase_self]
      have := List.count_pos_iff.mpr ha
      omega
    · rw [List.count_cons_of_ne g,List.count_erase_of_ne (Ne.symm g)]
  by_cases z : l=[]
  · exact Or.inl (by rw [e,z])
  · exact Or.inr ⟨p l,e.trans (P.join (List.cons_ne_nil a []) z).symm⟩

theorem presents.singleBack (P : presents c s m p) {a b : A} (h : 0<P.atN (p [a]) b) :
    a=b := by
  have g := (P.mem (List.cons_ne_nil a []) b).mp h
  exact (List.mem_singleton.mp g).symm

theorem presents.unitPos (P : presents c s m p) (a : A) : 0<P.atN (p [a]) a := by
  rw [P.atSingle,if_pos rfl]
  exact Nat.zero_lt_one

#print axioms presents.casesAdd
#print axioms presents.partMem
#print axioms presents.split
#print axioms presents.singleBack
#print axioms presents.unitPos
end H3.Alphabet

/-! Maps compatible with both arguments commute on products. Only rowwise additivity is used. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

def Central (m : Op T) (F : T → T) :=
  ∀ x y, F (m x y)=m (F x) y ∧ F (m x y)=m x (F y)
def IsProd (m : Op T) (z : T) := ∃ x y, m x y=z
def InRow (m : Op T) (a z : T) := ∃ y, m a y=z
def InCol (m : Op T) (a z : T) := ∃ y, m y a=z
variable {F G : T → T}

theorem Central.left (h : Central m F) (x y : T) : F (m x y)=m (F x) y :=
  (h x y).1

theorem Central.right (h : Central m F) (x y : T) : F (m x y)=m x (F y) :=
  (h x y).2

theorem Central.prod (h : Central m F) {z : T} (k : IsProd m z) : IsProd m (F z) := by
  obtain ⟨x,y,rfl⟩ := k
  exact ⟨_,_,(h.left x y).symm⟩

theorem Central.row (h : Central m F) {a z : T} (k : InRow m a z) :
    InRow m a (F z) := by
  obtain ⟨y,rfl⟩ := k
  exact ⟨_,(h.right _ _).symm⟩

theorem Central.comp (h : Central m F) (k : Central m G) :
    Central m (fun x => F (G x)) := by
  intro x y
  exact ⟨(congrArg F (k.left _ _)).trans (h.left _ _),
         (congrArg F (k.right _ _)).trans (h.right _ _)⟩

theorem Central.comm (h : Central m F) (k : Central m G) {z : T} (g : IsProd m z) :
    F (G z)=G (F z) := by
  obtain ⟨x,y,rfl⟩ := g
  rw [k.right,h.left,h.left,k.right]

theorem Central.plus (h : Central m F) (k : Central m G) (P : presents c s m p) :
    Central m (fun x => P.add (F x) (G x)) := by
  intro x y
  constructor
  · change P.add (F (m x y)) (G (m x y)) = m (P.add (F x) (G x)) y
    rw [P.distR,h.left,k.left]
  · change P.add (F (m x y)) (G (m x y)) = m x (P.add (F y) (G y))
    rw [P.distL,h.right,k.right]

theorem Central.rowSum (h : Central m F) (P : presents c s m p) {a x y : T}
    (hx : InRow m a x) (hy : InRow m a y) :
    F (P.add x y)=P.add (F x) (F y) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [← P.distL,h.left,P.distL,h.left,h.left]

theorem Central.unit (m : Op T) : Central m (fun x => x) := fun _ _ => ⟨rfl,rfl⟩

#print axioms Central.left
#print axioms Central.right
#print axioms Central.prod
#print axioms Central.row
#print axioms Central.comp
#print axioms Central.comm
#print axioms Central.plus
#print axioms Central.rowSum
#print axioms Central.unit
end H3.Alphabet

/-! Saturation is central. Copies n means n extra copies, so even n=0 stays nonempty. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

noncomputable def presents.copies (P : presents c s m p) : Nat → T → T
  | 0 => fun x => x
  | n+1 => fun x => P.add (P.copies n x) x

noncomputable def presents.fill (P : presents c s m p) (x : T) : T := P.copies c x

theorem presents.copyN (P : presents c s m p) (n : Nat) (x : T) (i : A) :
    P.atN (P.copies n x) i=min c ((n+1)*P.atN x i) := by
  induction n with
  | zero =>
    rw [presents.copies,Nat.one_mul,Nat.min_eq_right (P.bound _ _)]
  | succ k ih =>
    rw [presents.copies,P.addN,ih,Nat.succ_mul (k+1)]
    omega

theorem presents.copiesCenter (P : presents c s m p) (n : Nat) :
    Central m (P.copies n) := by
  induction n with
  | zero => exact Central.unit _
  | succ k ih => exact ih.plus (Central.unit _) P

theorem presents.center (P : presents c s m p) : Central m P.fill := P.copiesCenter c

theorem presents.filled (P : presents c s m p) (x : T) (i : A) :
    P.atN (P.fill x) i=if 0<P.atN x i then c else 0 := by
  unfold presents.fill
  rw [P.copyN]
  split
  · rename_i h
    have := Nat.le_mul_of_pos_right (c+1) h
    omega
  · rename_i h
    rw [Nat.eq_zero_of_not_pos h,Nat.mul_zero,Nat.min_zero]

theorem presents.fillMem (P : presents c s m p) (x : T) (i : A) :
    0<P.atN (P.fill x) i ↔ 0<P.atN x i := by
  rw [P.filled]
  have := P.1
  split <;> omega

theorem presents.fillTwice (P : presents c s m p) (x : T) :
    P.fill (P.fill x)=P.fill x := by
  apply P.ext
  intro i
  rw [P.filled]
  simp only [P.fillMem]
  rw [P.filled]

theorem presents.fillDouble (P : presents c s m p) (x : T) :
    P.add (P.fill x) (P.fill x)=P.fill x := by
  apply P.ext
  intro i
  rw [P.addN,P.filled]
  split <;> omega

theorem presents.full (P : presents c s m p) {x : T} (h : P.add x x=x) :
    P.fill x=x := by
  apply P.ext
  intro i
  have g := P.addN x x i
  rw [h] at g
  rw [P.filled]
  split <;> omega

theorem presents.fillPlus (P : presents c s m p) (x y : T) :
    P.fill (P.add x y)=P.add (P.fill x) (P.fill y) := by
  apply P.ext
  intro i
  simp only [P.filled,P.addN]
  have := P.1
  split <;> split <;> split <;> omega

#print axioms presents.copyN
#print axioms presents.copiesCenter
#print axioms presents.center
#print axioms presents.filled
#print axioms presents.fillMem
#print axioms presents.fillTwice
#print axioms presents.fillDouble
#print axioms presents.full
#print axioms presents.fillPlus
end H3.Alphabet

/-! Inclusion of supports. It refers to one presentation, never to the isomorphism. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

def presents.below (P : presents c s m p) (x y : T) : Prop :=
  ∀ i, 0<P.atN x i → 0<P.atN y i

theorem presents.fillEq (P : presents c s m p) {x y : T}
    (h : ∀ i, 0<P.atN x i ↔ 0<P.atN y i) : P.fill x=P.fill y := by
  apply P.ext
  intro i
  rw [P.filled,P.filled]
  simp only [h]

theorem presents.fillMono (P : presents c s m p) {x y : T} (h : P.fill x=P.fill y) :
    P.below x y := by
  intro i z
  exact (P.fillMem y i).mp (h ▸ (P.fillMem x i).mpr z : 0<P.atN (P.fill y) i)

theorem presents.filledSingle (P : presents c s m p) (hc : 2≤c) (i : A) :
    P.fill (p [i])≠p [i] := by
  intro e
  have v := P.filled (p [i]) i
  rw [e,P.atSingle,if_pos rfl,if_pos Nat.zero_lt_one] at v
  omega

theorem presents.filledInj (P : presents c s m p) {i j : A}
    (e : P.fill (p [i])=P.fill (p [j])) : i=j :=
  P.singleBack (P.fillMono e.symm j (P.unitPos _))

theorem presents.belowProd (P : presents c s m p) (z : T) {x y : T} (h : P.below x y) :
    P.below (m z x) (m z y) := by
  intro i g
  obtain ⟨a,ha,b,hb,e⟩ := (P.inProd z x i).mp g
  exact (P.inProd z y i).mpr ⟨a,ha,b,h b hb,e⟩

theorem presents.belowSum (P : presents c s m p) {x y : T}
    (e : P.add (P.fill x) (P.fill y)=P.fill y) : P.below x y := by
  intro i h
  apply (P.fillMem _ _).mp
  have z := (P.partMem (P.fill x) (P.fill y) i).mpr (Or.inl ((P.fillMem x i).mpr h))
  rwa [e] at z

theorem presents.toFull (P : presents c s m p) {x z : T} (h : P.below x z)
    (e : P.fill z=z) : P.add x z=z := by
  apply P.ext
  intro i
  have b := P.filled z i
  rw [e] at b
  rw [P.addN]
  have k := h i
  split at b <;> omega

#print axioms presents.fillEq
#print axioms presents.fillMono
#print axioms presents.filledSingle
#print axioms presents.filledInj
#print axioms presents.belowProd
#print axioms presents.belowSum
#print axioms presents.toFull
end H3.Alphabet

/-! Principal rows and columns of letters contain every variant on the same support. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem presents.rowAll (P : presents c s m p) (a : A) (z : T)
    (h : ∀ i, 0<P.atN z i → ∃ j, s a j=i) : InRow m (p [a]) z := by
  revert h
  refine P.casesAdd (fun t => (∀ i, 0<P.atN t i → ∃ j, s a j=i) →
    InRow m (p [a]) t) ?_ ?_ z
  · intro b k
    obtain ⟨j,rfl⟩ := k b (P.unitPos b)
    exact ⟨_,P.one a j⟩
  · intro x y g k b
    obtain ⟨u,hu⟩ := g (fun i w => b i ((P.partMem _ _ _).mpr (Or.inl w)))
    obtain ⟨v,hv⟩ := k (fun i w => b i ((P.partMem _ _ _).mpr (Or.inr w)))
    exact ⟨P.add u v,by rw [P.distL,hu,hv]⟩

theorem presents.colAll (P : presents c s m p) (a : A) (z : T)
    (h : ∀ i, 0<P.atN z i → ∃ j, s j a=i) : InCol m (p [a]) z := by
  revert h
  refine P.casesAdd (fun t => (∀ i, 0<P.atN t i → ∃ j, s j a=i) →
    InCol m (p [a]) t) ?_ ?_ z
  · intro b k
    obtain ⟨j,rfl⟩ := k b (P.unitPos b)
    exact ⟨_,P.one j a⟩
  · intro x y g k b
    obtain ⟨u,hu⟩ := g (fun i w => b i ((P.partMem _ _ _).mpr (Or.inl w)))
    obtain ⟨v,hv⟩ := k (fun i w => b i ((P.partMem _ _ _).mpr (Or.inr w)))
    exact ⟨P.add u v,by rw [P.distR,hu,hv]⟩

theorem presents.rowDown (P : presents c s m p) {a : A} {x y : T}
    (h : InRow m (p [a]) y) (k : P.below x y) : InRow m (p [a]) x := by
  obtain ⟨t,rfl⟩ := h
  apply P.rowAll
  intro i hi
  obtain ⟨b,_,e⟩ := (P.inLeft a t i).mp (k _ hi)
  exact ⟨b,e⟩

theorem presents.colDown (P : presents c s m p) {a : A} {x y : T}
    (h : InCol m (p [a]) y) (k : P.below x y) : InCol m (p [a]) x := by
  obtain ⟨t,rfl⟩ := h
  apply P.colAll
  intro i hi
  obtain ⟨b,_,e⟩ := (P.inRight t a i).mp (k _ hi)
  exact ⟨b,e⟩

#print axioms presents.rowAll
#print axioms presents.colAll
#print axioms presents.rowDown
#print axioms presents.colDown
end H3.Alphabet

/-! Minimize a natural number on one row, without assuming the alphabet finite. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem leastValue (k : T → Nat) (R : T → Prop) (h : ∃ t, R t) :
    ∃ t, R t ∧ ∀ z, R z → k t≤k z := by
  obtain ⟨x,hx⟩ := h
  have g : ∀ n : Nat, ∀ y, R y → k y=n →
      ∃ t, R t ∧ ∀ z, R z → k t≤k z := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro y hy ey
      by_cases small : ∃ z, R z ∧ k z<n
      · obtain ⟨z,hz,gz⟩ := small
        exact ih (k z) gz z hz rfl
      · refine ⟨y,hy,?_⟩
        intro z hz
        exact Nat.le_of_not_gt fun h => small ⟨z,hz,ey ▸ h⟩
  exact g (k x) x hx rfl

theorem presents.rowSmaller (P : presents c s m p) {a : A} {x y : T}
    (h : InRow m (p [a]) (P.add x y)) :
    InRow m (p [a]) x ∧ InRow m (p [a]) y :=
  ⟨P.rowDown h (fun i t => (P.partMem _ _ i).mpr (Or.inl t)),
   P.rowDown h (fun i t => (P.partMem _ _ i).mpr (Or.inr t))⟩

theorem Central.least (P : presents c s m p) (a : A) {F : T → T} (h : Central m F)
    (idp : ∀ z, IsProd m z → F (F z)=F z) :
    ∃ H, InRow m (p [a]) H ∧ F H=H ∧
      (∀ i, 0<P.atN H i → F (p [i])=H) ∧ (letter p H ∨ P.fill H=H) := by
  obtain ⟨x,hx,minimal⟩ := leastValue (fun x => (P.rep (F x)).length)
    (InRow m (p [a])) ⟨m (p [a]) (p [a]),p [a],rfl⟩
  let H := F x
  have row : InRow m (p [a]) H := h.row hx
  have fix : F H=H := by
    obtain ⟨t,ht⟩ := hx
    exact idp x ⟨_,t,ht⟩
  have sub : ∀ u v, H=P.add u v → F u=H ∧ F v=H := by
    intro u v e
    have rows := P.rowSmaller (e ▸ row : InRow m (p [a]) (P.add u v))
    have fe := congrArg F e
    rw [fix,h.rowSum P rows.1 rows.2] at fe
    constructor
    · refine P.weightEq ?_ (minimal _ rows.1)
      intro i
      rw [fe,P.addN]
      have := P.bound (F u) i
      omega
    · refine P.weightEq ?_ (minimal _ rows.2)
      intro i
      rw [fe,P.addN]
      have := P.bound (F v) i
      omega
  refine ⟨H,row,fix,?_,?_⟩
  · intro i hi
    rcases P.split hi with eq|⟨z,e⟩
    · exact (congrArg F eq.symm).trans fix
    · exact (sub _ _ e).1
  · by_cases is : letter p H
    · exact Or.inl is
    · obtain ⟨u,v,e⟩ := P.parts is
      have rows := P.rowSmaller (e ▸ row : InRow m (p [a]) (P.add (p [u]) v))
      have fe := congrArg F e
      rw [fix,h.rowSum P rows.1 rows.2,(sub _ _ e).1,(sub _ _ e).2] at fe
      exact Or.inr (P.full fe.symm)

#print axioms leastValue
#print axioms presents.rowSmaller
#print axioms Central.least
end H3.Alphabet

/-! Expand through each factor. No global additivity of a central map is assumed. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

variable {F G : T → T}

theorem Central.expandL (h : Central m F) (P : presents c s m p) (x y z : T) :
    F (m (P.add x y) z)=P.add (F (m x z)) (F (m y z)) := by
  rw [h.right,P.distR,h.right,h.right]

theorem Central.expandR (h : Central m F) (P : presents c s m p) (x y z : T) :
    F (m x (P.add y z))=P.add (F (m x y)) (F (m x z)) := by
  rw [h.left,P.distL,h.left,h.left]

theorem Central.transfer (P : presents c s m p) (h : Central m F) (k : Central m G)
    (base : ∀ a b, F (p [s a b])=G (p [s a b])) {z : T} (g : IsProd m z) :
    F z=G z := by
  obtain ⟨x,y,rfl⟩ := g
  refine P.casesAdd (fun t => F (m t y)=G (m t y)) ?_ ?_ x
  · intro a
    refine P.casesAdd (fun u => F (m (p [a]) u)=G (m (p [a]) u)) ?_ ?_ y
    · intro b
      rw [P.one,base]
    · intro u v e f
      rw [h.expandR P,k.expandR P,e,f]
  · intro u v e f
    rw [h.expandL P,k.expandL P,e,f]

theorem Central.fixedOn (P : presents c s m p) (h : Central m F)
    {z : T} (g : IsProd m z) (each : ∀ a, 0<P.atN z a → F (p [a])=p [a]) :
    F z=z := by
  obtain ⟨x,y,rfl⟩ := g
  revert each
  let ok (w : T) := (∀ a, 0<P.atN w a → F (p [a])=p [a]) → F w=w
  have join : ∀ a b, F (P.add a b)=P.add (F a) (F b) →
      ok a → ok b → ok (P.add a b) := by
    intro a b q0 ha hb good
    have e := ha (fun i t => good i ((P.partMem _ _ _).mpr (Or.inl t)))
    have f := hb (fun i t => good i ((P.partMem _ _ _).mpr (Or.inr t)))
    rw [q0,e,f]
  refine P.casesAdd (fun t => ok (m t y)) ?_ ?_ x
  · intro a
    refine P.casesAdd (fun u => ok (m (p [a]) u)) ?_ ?_ y
    · intro b
      rw [P.one]
      exact fun q0 => q0 _ (P.unitPos _)
    · intro u v e f
      rw [P.distL]
      exact join _ _ (by rw [← P.distL,h.expandR P]) e f
  · intro u v e f
    rw [P.distR]
    exact join _ _ (by rw [← P.distR,h.expandL P]) e f

#print axioms Central.expandL
#print axioms Central.expandR
#print axioms Central.transfer
#print axioms Central.fixedOn
end H3.Alphabet

/-! An idempotent sending letters to letters cannot fill any unsaturated product. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

variable {F : T → T}

theorem Central.hits (P : presents c s m p) (h : Central m F)
    {z : T} (g : IsProd m z) (i : A) (hi : 0<P.atN (F z) i) :
    ∃ a b, 0<P.atN (F (p [s a b])) i := by
  obtain ⟨x,y,rfl⟩ := g
  let out := ∃ a b, 0<P.atN (F (p [s a b])) i
  revert hi
  refine P.casesAdd (fun t => 0<P.atN (F (m t y)) i → out) ?_ ?_ x
  · intro a
    refine P.casesAdd (fun u => 0<P.atN (F (m (p [a]) u)) i → out) ?_ ?_ y
    · intro b k
      rw [P.one] at k
      exact ⟨a,b,k⟩
    · intro u v e f k
      rw [h.expandR P,P.partMem] at k
      exact k.elim e f
  · intro u v e f k
    rw [h.expandL P,P.partMem] at k
    exact k.elim e f

theorem presents.prodPair (P : presents c s m p) (a b : A) : IsProd m (p [s a b]) :=
  ⟨_,_,P.one a b⟩

theorem Central.noRise (P : presents c s m p) (h : Central m F)
    (idp : ∀ z, IsProd m z → F (F z)=F z)
    (pure : ∀ a, letter p (F (p [a]))) {z : T} (g : IsProd m z) (u : F z=P.fill z) :
    P.fill z=z := by
  suffices F z=z by rwa [← u]
  apply h.fixedOn P g
  intro i hi
  have hh : 0<P.atN (F z) i := by rw [u,P.fillMem]; exact hi
  obtain ⟨a,b,t⟩ := h.hits P g i hh
  obtain ⟨j,e⟩ := pure (s a b)
  rw [← e] at t
  have j0 := P.singleBack t
  subst j
  rw [e,idp _ (P.prodPair a b)]

theorem Central.byLetter (P : presents c s m p) (hc : 2≤c) (h : Central m F)
    {z : T} (g : letter p z) (e : F z=z) (x : T) : letter p (F x) ↔ letter p x := by
  have s0 : m z (F x)=m z x := by rw [← h.right,h.left,e]
  have w := P.singleProd hc z (F x)
  rw [s0,P.singleProd hc] at w
  exact ⟨fun a => (w.mpr ⟨g,a⟩).2,fun b => (w.mp ⟨g,b⟩).2⟩

#print axioms Central.hits
#print axioms presents.prodPair
#print axioms Central.noRise
#print axioms Central.byLetter
end H3.Alphabet

/-! E = C + CD in the first coordinates. Idempotence is needed only on products. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

noncomputable def presents.both (P : presents c s m p) (Q : presents d r m q) (x : T) : T :=
  P.add (P.fill x) (P.fill (Q.fill x))

theorem presents.centralBoth (P : presents c s m p) (Q : presents d r m q) :
    Central m (P.both Q) :=
  P.center.plus (P.center.comp Q.center) P

theorem presents.leftBoth (P : presents c s m p) (Q : presents d r m q) (z : T) :
    P.fill (P.both Q z)=P.both Q z := by
  unfold presents.both
  rw [P.fillPlus,P.fillTwice,P.fillTwice]

theorem presents.afterLeft (P : presents c s m p) (Q : presents d r m q)
    {z : T} (g : IsProd m z) : P.both Q (P.fill z)=P.both Q z :=
  ((P.centralBoth Q).comm P.center g).trans (P.leftBoth Q z)

theorem presents.afterBoth (P : presents c s m p) (Q : presents d r m q)
    {z : T} (g : IsProd m z) : Q.fill (P.both Q z)=P.fill (Q.fill z) := by
  obtain ⟨x,y,rfl⟩ := g
  have row : InRow m x (m x y) := ⟨y,rfl⟩
  have k : IsProd m (m x y) := ⟨x,y,rfl⟩
  unfold presents.both
  rw [Q.center.rowSum P (P.center.row row) (P.center.row (Q.center.row row)),
      Q.center.comm P.center k,Q.center.comm P.center (Q.center.prod k),
      Q.fillTwice,P.fillDouble]

theorem presents.idemBoth (P : presents c s m p) (Q : presents d r m q)
    (z : T) (g : IsProd m z) : P.both Q (P.both Q z)=P.both Q z := by
  change P.add (P.fill (P.both Q z)) (P.fill (Q.fill (P.both Q z)))=_
  rw [P.leftBoth,P.afterBoth Q g,P.fillTwice]
  unfold presents.both
  rw [P.assoc,P.fillDouble]

#print axioms presents.centralBoth
#print axioms presents.leftBoth
#print axioms presents.afterLeft
#print axioms presents.afterBoth
#print axioms presents.idemBoth
end H3.Alphabet

/-! A central projection supported on a product letter fixes it or fills it. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem presents.oneColor (P : presents c s m p) {i : A} {y : T}
    (j : P.below y (p [i])) : P.below (p [i]) y := by
  obtain ⟨a,ha⟩ := P.pos y
  have ae := P.singleBack (j a ha)
  intro k hk
  have ke := P.singleBack hk
  rw [← ke,ae]
  exact ha

theorem presents.solid (P : presents c s m p) {F : T → T} (h : Central m F)
    {i : A} (hp : IsProd m (p [i])) (hf : F (F (p [i]))=F (p [i]))
    (j : P.below (F (p [i])) (p [i])) :
    F (p [i])=p [i] ∨ F (p [i])=P.fill (p [i]) := by
  let y := F (p [i])
  have inc : P.below (p [i]) y := P.oneColor j
  have fj : P.fill y=P.fill (p [i]) :=
    P.fillEq fun a => ⟨j a,inc a⟩
  rcases P.split (inc i (P.unitPos i)) with e|⟨v,e⟩
  · exact Or.inl e
  · refine Or.inr ?_
    have e2 : P.add (p [i]) v=y := e.symm
    obtain ⟨a,b,t⟩ := hp
    have h0 := P.unitPos i
    rw [← t,P.inProd] at h0
    obtain ⟨w,_,k,_,wk⟩ := h0
    have row : InRow m (p [w]) (p [i]) := ⟨p [k],by rw [P.one,wk]⟩
    have rowY : InRow m (p [w]) y := h.row row
    rw [← e2] at rowY
    have rv := (P.rowSmaller rowY).2
    have sum : P.add y (F v)=y :=
      (h.rowSum P row rv).symm.trans ((congrArg F e2).trans hf)
    have hv : P.below (F v) (p [i]) := by
      intro u hu
      apply j
      change 0<P.atN y u
      rw [← sum]
      exact (P.partMem _ _ _).mpr (Or.inr hu)
    have key : P.fill y=y := by
      apply P.ext
      intro u
      rw [P.filled]
      have g := P.addN y (F v) u
      rw [sum] at g
      split
      · rename_i h0
        have k0 := P.oneColor hv u (j u h0)
        omega
      · omega
    exact key.symm.trans fj

#print axioms presents.oneColor
#print axioms presents.solid
end H3.Alphabet

/-! The support witness. If E fixes a letter, D would fix every product. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem presents.noFixed (P : presents c s m p) (Q : presents d r m q)
    (j : B) (hd : 2≤d) {z : T} (hz : letter q z) (fix : P.both Q z=z) : False := by
  have key := (P.centralBoth Q).byLetter Q hd hz fix
  have pure : ∀ a, letter q (P.both Q (q [a])) :=
    fun a => (key _).mpr ⟨_,rfl⟩
  have eq : ∀ a b, P.both Q (q [r a b])=P.fill (q [r a b]) := by
    intro a b
    have g := Q.prodPair a b
    have t : letter q (P.fill (q [r a b])) :=
      (key _).mp ((P.afterLeft Q g).symm ▸ pure (r a b))
    obtain ⟨k,ek⟩ := pure (r a b)
    obtain ⟨l,el⟩ := t
    have e : Q.fill (q [k])=Q.fill (q [l]) := by
      rw [ek,el,P.afterBoth Q g,P.center.comm Q.center g]
    rw [← ek,← el,Q.filledInj e]
  have equal := fun {x : T} (g : IsProd m x) =>
    (P.centralBoth Q).transfer Q P.center eq g
  have fixed : ∀ a b, Q.fill (p [s a b])=p [s a b] := by
    intro a b
    have g := P.prodPair a b
    have e := equal g
    have inc : P.below (Q.fill (p [s a b])) (p [s a b]) := by
      apply P.belowSum
      unfold presents.both at e
      have symm : ∀ x y, P.add x y=P.add y x := by
        intro x y
        apply P.ext
        intro i
        rw [P.addN,P.addN,Nat.add_comm]
      rw [symm,e]
    rcases P.solid Q.center g (Q.fillTwice _) inc with h|h
    · exact h
    · exact (P.centralBoth Q).noRise Q (P.idemBoth Q) pure g (e.trans h.symm)
  exact Q.filledSingle hd (r j j) (Q.center.transfer P (Central.unit m) fixed (Q.prodPair j j))

theorem presents.witness (P : presents c s m p) (Q : presents d r m q)
    (j : B) (hd : 2≤d) : ∃ b, P.below (q [b]) (Q.fill (q [b])) := by
  obtain ⟨H,row,fix,minimal,options⟩ :=
    (P.centralBoth Q).least Q j (P.idemBoth Q)
  obtain ⟨b,hb⟩ := Q.pos H
  have sub : Q.below (q [b]) H := by
    intro i hi
    rw [← Q.singleBack hi]
    exact hb
  obtain ⟨y,e⟩ := Q.rowDown row sub
  have g : IsProd m (q [b]) := ⟨_,_,e⟩
  rcases options with hz|ho
  · exact (P.noFixed Q j hd hz fix).elim
  · refine ⟨b,P.belowSum ?_⟩
    change P.both Q (q [b])=P.fill (Q.fill (q [b]))
    rw [← P.afterBoth Q g,minimal b hb,ho]

#print axioms presents.noFixed
#print axioms presents.witness
end H3.Alphabet

/-! Each support in the cross admits all multiplicities in the second coordinates. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

def presents.same (P : presents c s m p) (x y : T) :=
  ∀ i, 0<P.atN x i ↔ 0<P.atN y i

theorem presents.cross (P : presents c s m p) (Q : presents d r m q)
    (a : A) {b : B} (h : P.below (q [b]) (Q.fill (q [b]))) {y z : T}
    (row : InRow m (p [a]) y) (col : InCol m (q [b]) y)
    (e : Q.same z y) : InRow m (p [a]) z := by
  have cz : InCol m (q [b]) z := Q.colDown col (fun i => (e i).mp)
  obtain ⟨u,hu⟩ := cz
  have le : P.below z (Q.fill z) := by
    rw [← hu,Q.center.right]
    exact P.belowProd u h
  have fill := Q.center.row row
  rw [← Q.fillEq e] at fill
  exact P.rowDown fill le

theorem presents.supply (P : presents c s m p) (Q : presents d r m q)
    (a : A) {b : B} (h : P.below (q [b]) (Q.fill (q [b]))) {y z : T}
    (row : InRow m (p [a]) y) (down : Q.below y (m (p [a]) (q [b])))
    (e : Q.same z y) : InRow m (p [a]) z :=
  P.cross Q a h row (Q.colDown ⟨_,rfl⟩ down) e

theorem presents.thin (P : presents c s m p) (y : T) :
    ∃ z, P.same z y ∧ ∀ i, P.atN z i≤1 := by
  let l := trim 1 (P.rep y)
  have hl : l≠[] := trimNonempty Nat.zero_lt_one (P.ne y)
  refine ⟨p l,?_,?_⟩
  · intro i
    rw [P.mem hl]
    exact (trimMem Nat.zero_lt_one (P.rep y) i).trans List.count_pos_iff.symm
  · intro i
    rw [P.eval hl]
    unfold l
    rw [trimCount]
    omega

theorem presents.prodN (P : presents c s m p) (x y : T) (i : A) :
    P.atN (m x y) i=min c ((pairs s (P.rep x) (P.rep y)).count i) := by
  have h := P.mix (P.ne x) (P.ne y)
  rw [P.back,P.back] at h
  rw [h,P.eval (pairNe s (P.ne x) (P.ne y))]

theorem presents.rightN (P : presents c s m p) (x : T) (a i : A) :
    P.atN (m x (p [a])) i=min c ((pairs s (P.rep x) [a]).count i) := by
  have h := P.mix (P.ne x) (List.cons_ne_nil a [])
  rw [P.back] at h
  rw [h,P.eval (pairNe s (P.ne x) (List.cons_ne_nil a []))]

#print axioms presents.cross
#print axioms presents.supply
#print axioms presents.thin
#print axioms presents.prodN
#print axioms presents.rightN
end H3.Alphabet

/-! A thin product cannot have lost even one occurrence by capping. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

noncomputable def presents.wt (P : presents c s m p) (x : T) := (P.rep x).length

theorem presents.small (P : presents c s m p) (x : T) (a : A) :
    P.wt (m x (p [a]))≤P.wt x := by
  have cmp : ∀ i, (P.rep (m x (p [a]))).count i≤(pairs s (P.rep x) [a]).count i :=
    fun i => by
      change P.atN _ _≤_
      rw [P.rightN]
      exact Nat.min_le_right _ _
  have e := lengthMono cmp
  rw [pairLength,List.length_singleton,Nat.mul_one] at e
  exact e

theorem presents.rigid (P : presents c s m p) (hc : 2≤c) {x z : T}
    (h : InRow m x z) (u : ∀ i, P.atN z i≤1) : P.wt x≤P.wt z := by
  obtain ⟨y,rfl⟩ := h
  have cmp : ∀ i, (pairs s (P.rep x) (P.rep y)).count i≤(P.rep (m x y)).count i := by
    intro i
    change _≤P.atN _ _
    have a := u i
    have e := P.prodN x y i
    omega
  have e := lengthMono cmp
  rw [pairLength] at e
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (List.length_pos_iff.mpr (P.ne y))) e

theorem presents.monoThin (P : presents c s m p) {x y : T} (h : P.below x y)
    (u : ∀ i, P.atN x i≤1) (i : A) : P.atN x i≤P.atN y i := by
  have e := h i
  have k := u i
  omega

theorem presents.unitRow (P : presents c s m p) (Q : presents d r m q)
    (a : A) {b : B} (h : P.below (q [b]) (Q.fill (q [b]))) (hd : 2≤d)
    (k : B) (down : Q.below (m (p [a]) (q [k])) (m (p [a]) (q [b]))) :
    (∀ i, Q.atN (m (p [a]) (q [k])) i≤1) ∧
    Q.wt (p [a])=Q.wt (m (p [a]) (q [k])) := by
  obtain ⟨z,eq,thin⟩ := Q.thin (m (p [a]) (q [k]))
  have row := P.supply Q a h ⟨_,rfl⟩ down eq
  have le := Q.rigid hd row thin
  have small := Q.small (p [a]) k
  have mono := Q.monoThin (fun i => (eq i).mp) thin
  have e := Q.weightEq mono (Nat.le_trans small le)
  rw [e] at thin le
  exact ⟨thin,Nat.le_antisymm le small⟩

#print axioms presents.small
#print axioms presents.rigid
#print axioms presents.monoThin
#print axioms presents.unitRow
end H3.Alphabet

/-! Every small column has the same support. A nonuniform variant rules out two letters. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem presents.sameRow (P : presents c s m p) (Q : presents d r m q)
    (a : A) {b : B} (h : P.below (q [b]) (Q.fill (q [b]))) (hd : 2≤d)
    (k : B) (down : Q.below (m (p [a]) (q [k])) (m (p [a]) (q [b]))) :
    m (p [a]) (q [k])=m (p [a]) (q [b]) := by
  obtain ⟨thin,e⟩ := P.unitRow Q a h hd k down
  apply Q.weightEq (Q.monoThin down thin)
  have g := Q.small (p [a]) b
  rw [e] at g
  exact g

theorem presents.uniform (P : presents c s m p) (Q : presents d r m q)
    (a : A) {b : B} (h : P.below (q [b]) (Q.fill (q [b]))) (hd : 2≤d)
    (i j : B) (hi : 0<Q.atN (m (p [a]) (q [b])) i)
    (hj : 0<Q.atN (m (p [a]) (q [b])) j)
    (z : T) (row : InRow m (p [a]) z) (le : Q.below z (m (p [a]) (q [b]))) :
    Q.atN z i=Q.atN z j := by
  obtain ⟨y,rfl⟩ := row
  revert le
  refine Q.casesAdd (fun t => Q.below (m (p [a]) t) (m (p [a]) (q [b])) →
    Q.atN (m (p [a]) t) i=Q.atN (m (p [a]) t) j) ?_ ?_ y
  · intro k down
    rw [P.sameRow Q a h hd k down]
    have u := (P.unitRow Q a h hd b (fun _ x => x)).1
    have := u i
    have := u j
    omega
  · intro x y g k l
    rw [Q.distL] at l ⊢
    have e := g (fun u t => l u ((Q.partMem _ _ _).mpr (Or.inl t)))
    have f := k (fun u t => l u ((Q.partMem _ _ _).mpr (Or.inr t)))
    rw [Q.addN,Q.addN,e,f]

theorem presents.onlyOne (P : presents c s m p) (Q : presents d r m q)
    (a : A) {b : B} (h : P.below (q [b]) (Q.fill (q [b]))) (hd : 2≤d)
    (i j : B) (hi : 0<Q.atN (m (p [a]) (q [b])) i)
    (hj : 0<Q.atN (m (p [a]) (q [b])) j) : i=j := by
  by_cases e : i=j
  · exact e
  let t := m (p [a]) (q [b])
  have same : Q.same (Q.add t (q [i])) t := by
    intro k
    rw [Q.partMem]
    constructor
    · rintro (v|v)
      · exact v
      · rw [← Q.singleBack v]
        exact hi
    · exact Or.inl
  have row := P.supply Q a h ⟨q [b],rfl⟩ (fun _ v => v) same
  have u := P.uniform Q a h hd i j hi hj _ row (fun k => (same k).mp)
  have th := (P.unitRow Q a h hd b (fun _ x => x)).1
  have ti := th i
  have tj := th j
  unfold t at u
  rw [Q.addN,Q.addN,Q.atSingle,Q.atSingle,if_pos rfl,if_neg e] at u
  omega

theorem presents.forward (P : presents c s m p) (Q : presents d r m q)
    (a : A) (j : B) (hd : 2≤d) : letter q (p [a]) := by
  obtain ⟨b,h⟩ := P.witness Q j hd
  let t := m (p [a]) (q [b])
  obtain ⟨i,hi⟩ := Q.pos t
  have th := (P.unitRow Q a h hd b (fun _ x => x)).1
  have x : q [i]=t := by
    apply Q.ext
    intro k
    rw [Q.atSingle]
    by_cases v : 0<Q.atN t k
    · have e := P.onlyOne Q a h hd i k hi v
      rw [if_pos e]
      have g : Q.atN t k≤1 := th k
      omega
    · have e : i≠k := by
        intro z
        subst k
        exact v hi
      rw [if_neg e]
      omega
  exact ((Q.singleProd hd (p [a]) (q [b])).mp ⟨i,x⟩).1

#print axioms presents.sameRow
#print axioms presents.uniform
#print axioms presents.onlyOne
#print axioms presents.forward
end H3.Alphabet

/-! A common saturated letter in a single row. The first cap cannot be one. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem presents.common (P : presents c s m p) (Q : presents d r m q)
    (a : A) (j : B) (hd : 2≤d) :
    ∃ i b, p [i]=q [b] ∧ P.fill (p [i])=Q.fill (p [i]) ∧ IsProd m (p [i]) := by
  obtain ⟨H,row,fix,minimal,options⟩ :=
    Q.center.least P a (fun x _ => Q.fillTwice x)
  obtain ⟨i,hi⟩ := P.pos H
  have t := minimal i hi
  obtain ⟨b,eb⟩ := P.forward Q i j hd
  have support : ∀ k, 0<P.atN H k → i=k := by
    intro k hk
    obtain ⟨v,ev⟩ := P.forward Q k j hd
    have e : Q.fill (q [b])=Q.fill (q [v]) := by rw [eb,ev,t,minimal k hk]
    have w := Q.filledInj e
    subst v
    exact P.single (eb.symm.trans ev)
  have f : P.fill H=H := by
    rcases options with ⟨k,ek⟩|u
    · obtain ⟨v,ev⟩ := P.forward Q k j hd
      rw [← ek,← ev] at fix
      exact (Q.filledSingle hd v fix).elim
    · exact u
  have sim : P.same (p [i]) H := by
    intro k
    constructor
    · intro v
      rw [← P.singleBack v]
      exact hi
    · intro v
      rw [← support k v]
      exact P.unitPos i
  obtain ⟨y,e⟩ := P.rowDown row (fun k => (sim k).mp)
  exact ⟨i,b,eb.symm,(P.fillEq sim).trans (f.trans t.symm),_,y,e⟩

theorem presents.peak (P : presents c s m p) (Q : presents d r m q)
    (i : A) (j : B) (hd : 2≤d) : 2≤c := by
  obtain ⟨a,b,e,f,_⟩ := P.common Q i j hd
  have u := Q.filledSingle hd b
  rw [← e,← f] at u
  by_cases k : 2≤c
  · exact k
  apply False.elim
  apply u
  apply P.ext
  intro l
  have := P.bound (p [a]) l
  rw [P.filled]
  split <;> omega

#print axioms presents.common
#print axioms presents.peak
end H3.Alphabet

/-! Count a single finite fiber. This does not count the ambient carrier. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem presents.copyFill (P : presents c s m p) (x : T) (n : Nat) :
    P.copies n (P.fill x)=P.fill x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change P.add (P.copies k (P.fill x)) (P.fill x) = P.fill x
    rw [ih,P.fillDouble]

theorem presents.number (P : presents c s m p) (a : A) (n : Nat) (h : n<c) :
    P.atN (P.copies n (p [a])) a=n+1 := by
  rw [P.copyN,P.atSingle,if_pos rfl,Nat.mul_one]
  omega

theorem presents.fiberUnique (P : presents c s m p) {x y : T} (a : A)
    (hx : P.fill x=P.fill (p [a])) (hy : P.fill y=P.fill (p [a]))
    (e : P.atN x a=P.atN y a) : x=y := by
  apply P.ext
  intro i
  by_cases t : a=i
  · subst i
    exact e
  have n : ¬0<P.atN x i := fun w => t (P.singleBack (P.fillMono hx i w))
  have k : ¬0<P.atN y i := fun w => t (P.singleBack (P.fillMono hy i w))
  omega

theorem presents.injection (P : presents c s m p) (Q : presents d r m q)
    (a : A) (j : B) (hd : 2≤d) :
    ∃ f : Nat → Nat, (∀ n, n<c → f n<d) ∧
      (∀ n k, n<c → k<c → f n=f k → n=k) := by
  obtain ⟨i,b,e,f,hp⟩ := P.common Q a j hd
  let v := fun n => P.copies n (p [i])
  have same : ∀ n, Q.fill (v n)=Q.fill (q [b]) := by
    intro n
    unfold v
    rw [Q.center.comm (P.copiesCenter n) hp,← e,← f,P.copyFill]
  have pos : ∀ n, 0<Q.atN (v n) b :=
    fun n => Q.fillMono (same n).symm b (Q.unitPos _)
  refine ⟨fun n => Q.atN (v n) b - 1,?_,?_⟩
  · intro n _
    change Q.atN (v n) b-1<d
    have := Q.bound (v n) b
    have := pos n
    omega
  · intro n k hn hk eg
    change Q.atN (v n) b-1=Q.atN (v k) b-1 at eg
    have u := pos n
    have w := pos k
    have ve : v n=v k :=
      Q.fiberUnique b (same n) (same k) (by omega)
    have h1 : P.atN (v n) i=n+1 := P.number _ _ hn
    have h2 : P.atN (v k) i=k+1 := P.number _ _ hk
    rw [ve] at h1
    omega

#print axioms presents.copyFill
#print axioms presents.number
#print axioms presents.fiberUnique
#print axioms presents.injection
end H3.Alphabet

/-! The cap is recovered without a cardinality comparison of infinite tables. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

theorem finiteCmp (f : Nat → Nat) (bound : ∀ i, i<c → f i<d)
    (inj : ∀ i j, i<c → j<c → f i=f j → i=j) : c≤d := by
  induction c generalizing f d with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have last := bound k (Nat.lt_succ_self _)
    cases d with
    | zero => omega
    | succ l =>
      let g := fun i => if f i=l then f k else f i
      have n : ∀ i, i<k → f i≠f k := by
        intro i hi he
        have := inj i k (by omega) (by omega) he
        omega
      apply Nat.succ_le_succ
      refine ih g ?_ ?_
      · intro i hi
        have := bound i (by omega)
        have := n i hi
        unfold g
        split <;> omega
      · intro i j hi hj he
        have := n i hi
        have := n j hj
        apply inj i j (by omega) (by omega)
        unfold g at he
        split at he <;> split at he <;> omega

theorem presents.le (P : presents c s m p) (Q : presents d r m q)
    (a : A) (b : B) (hd : 2≤d) : c≤d := by
  obtain ⟨f,h,e⟩ := P.injection Q a b hd
  exact finiteCmp f h e

theorem presents.caps (P : presents c s m p) (Q : presents d r m q)
    (a : A) (b : B) (hd : 2≤d) : c=d :=
  Nat.le_antisymm (P.le Q a b hd) (Q.le P b a (P.peak Q a b hd))

theorem presents.two (P : presents c s m p) (Q : presents d r m q)
    (a : A) (b : B) (h : 2≤c ∨ 2≤d) : 2≤c ∧ 2≤d := by
  rcases h with hc|hd
  · exact ⟨hc,Q.peak P b a hc⟩
  · exact ⟨P.peak Q a b hd,hd⟩

#print axioms finiteCmp
#print axioms presents.le
#print axioms presents.caps
#print axioms presents.two
end H3.Alphabet

/-! Transport one presentation through an arbitrary isomorphism. Recover the exact restriction. -/
namespace H3.Alphabet
universe u v w z

variable {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
  {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
  {p : List A → T} {q : List B → T} {m : Op T}

variable {n : Op U} {f : T → U} {g : U → T} {u0 : List B → U}

theorem isom.inj (e : isom m n f g) {x y : T} (h : f x=f y) : x=y := by
  rw [← e.1 x,h,e.1 y]

theorem isom.carry (e : isom m n f g) (P : presents c s m p) :
    presents c s n (fun l => f (p l)) := by
  refine ⟨P.1,?_,?_,?_⟩
  · intro y
    obtain ⟨l,hl,t⟩ := P.2.1 (g y)
    exact ⟨l,hl,(congrArg f t).trans (e.2.1 y)⟩
  · intro l k hl hk
    exact ⟨fun z0 => (P.agree hl hk).mp (e.inj z0),
      fun z0 => congrArg f ((P.agree hl hk).mpr z0)⟩
  · intro l k hl hk
    exact (e.2.2 (p l) (p k)).symm.trans (congrArg f (P.mix hl hk))

theorem isom.reflect (e : isom m n f g) (P : presents c s m p)
    (Q : presents d r n u0) (a : A) (b : B) (h : 2≤c ∨ 2≤d) (x : T) :
    letter u0 (f x) ↔ letter p x := by
  have H := e.carry P
  obtain ⟨hc,hd⟩ := H.two Q a b h
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,hi⟩ := Q.forward H j a hc
    exact ⟨i,e.inj (hi.trans hj)⟩
  · rintro ⟨i,rfl⟩
    exact H.forward Q i b hd

theorem isom.restriction (e : isom m n f g) (P : presents c s m p)
    (Q : presents d r n u0) (a : A) (b : B) (h : 2≤c ∨ 2≤d) :
    ∃ (l : A → B) (k : B → A),
      isom s r l k ∧ (∀ x, f (p [x])=u0 [l x]) ∧ (∀ y, g (u0 [y])=p [k y]) := by
  have H := e.carry P
  obtain ⟨hc,hd⟩ := H.two Q a b h
  let l := fun x => Classical.choose (H.forward Q x b hd)
  let k := fun y => Classical.choose (Q.forward H y a hc)
  have ex (x : A) : f (p [x])=u0 [l x] :=
    (Classical.choose_spec (H.forward Q x b hd)).symm
  have ey (y : B) : f (p [k y])=u0 [y] :=
    Classical.choose_spec (Q.forward H y a hc)
  refine ⟨l,k,⟨?_,?_,?_⟩,ex,?_⟩
  · intro x
    exact P.single (e.inj ((ey _).trans (ex x).symm))
  · intro y
    exact Q.single ((ex _).symm.trans (ey y))
  · intro x y
    apply Q.single
    rw [← ex,← P.one,e.2.2,ex,ex,Q.one]
  · intro y
    rw [← ey y,e.1]

#print axioms isom.inj
#print axioms isom.carry
#print axioms isom.reflect
#print axioms isom.restriction
end H3.Alphabet

/-! Cap recovery and restriction to the underlying magma. -/
namespace H3.Alphabet
universe u v w z

theorem wellDefined {A : Type u} [DecidableEq A] (s : Op A) (c : Nat)
    (l r l' r' : List A) (hl : counts c l=counts c l') (hr : counts c r=counts c r') :
    counts c (pairs s l r)=counts c (pairs s l' r') := by
  exact pairSame s hl hr

theorem canonical {A : Type u} [DecidableEq A] (s : Op A) (i : A)
    {c : Nat} (hc : 0<c) :
    ∃ (m : Op (Carrier A c)) (p : List A → Carrier A c),
      presents c s m p ∧ (∀ l, l≠[] → (p l).val=counts c l) := by
  exact ⟨multiply s i c,encode i c,make s i hc,enc i c⟩

theorem forward {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
    {T : Type w} {c d : Nat} {s : Op A} {r : Op B}
    {p : List A → T} {m : Op T} {q : List B → T}
    (i : A) (j : B) (hd : 2≤d)
    (P : presents c s m p) (Q : presents d r m q) :
    letter q (p [i]) := by
  exact P.forward Q i j hd

theorem caps {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
    {T : Type w} {c d : Nat} {s : Op A} {r : Op B}
    {p : List A → T} {m : Op T} {q : List B → T}
    (i : A) (j : B) (hd : 2≤d)
    (P : presents c s m p) (Q : presents d r m q) : c=d := by
  exact P.caps Q i j hd

theorem reflection {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
    {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
    {p : List A → T} {q : List B → U} {m : Op T} {n : Op U}
    {f : T → U} {g : U → T} (i : A) (j : B) (h : 2≤c ∨ 2≤d)
    (P : presents c s m p) (Q : presents d r n q) (e : isom m n f g) (x : T) :
    letter q (f x) ↔ letter p x := by
  exact e.reflect P Q i j h x

theorem equality {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
    {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
    {p : List A → T} {q : List B → U} {m : Op T} {n : Op U}
    {f : T → U} {g : U → T} (i : A) (j : B) (h : 2≤c ∨ 2≤d)
    (P : presents c s m p) (Q : presents d r n q) (e : isom m n f g) : c=d := by
  have H := e.carry P
  exact H.caps Q i j (H.two Q i j h).2

theorem recover {A : Type u} [DecidableEq A] {B : Type v} [DecidableEq B]
    {T : Type w} {U : Type z} {c d : Nat} {s : Op A} {r : Op B}
    {p : List A → T} {q : List B → U} {m : Op T} {n : Op U}
    {f : T → U} {g : U → T} (i : A) (j : B) (h : 2≤c ∨ 2≤d)
    (P : presents c s m p) (Q : presents d r n q) (e : isom m n f g) :
    ∃ (a : A → B) (b : B → A),
      isom s r a b ∧ (∀ x, f (p [x])=q [a x]) ∧ (∀ y, g (q [y])=p [b y]) := by
  exact e.restriction P Q i j h

#print axioms wellDefined
#print axioms canonical
#print axioms forward
#print axioms caps
#print axioms reflection
#print axioms equality
#print axioms recover
end H3.Alphabet

/-! First-order syntax, scope, rank and interpretation. -/
namespace H3.Oracle
open Alphabet
universe u w

inductive Term where
 | var (i : Nat)
 | mul (left right : Term)

inductive Sentence where
 | eq (left right : Term)
 | both (a b : Sentence)
 | imp (a b : Sentence)
 | neg (a : Sentence)
 | all (i : Nat) (a : Sentence)
 | some (i : Nat) (a : Sentence)

def Term.holds (xs : List Nat) : Term → Bool
 | .var k => xs.contains k
 | .mul l r => l.holds xs && r.holds xs

def Term.value {T : Type w} (m : Op T) (env : Nat → T) : Term → T
 | .var k => env k
 | .mul l r => m (l.value m env) (r.value m env)

def Sentence.scope : Sentence → List Nat → Bool
 | .eq a b, xs => a.holds xs && b.holds xs
 | .both a b, xs | .imp a b, xs => a.scope xs && b.scope xs
 | .neg a, xs => a.scope xs
 | .all k a, xs | .some k a, xs => a.scope (k::xs)

def Sentence.depth : Sentence → Nat
 | .eq _ _ => 0
 | .both a b | .imp a b => max a.depth b.depth
 | .neg a => a.depth
 | .all _ a | .some _ a => a.depth+1

def insertAt {T : Type w} (env : Nat → T) (k : Nat) (x : T) : Nat → T :=
  fun i => if i=k then x else env i

def Sentence.read {T : Type w} (m : Op T) : Sentence → (Nat → T) → Prop
 | .eq a b, env => a.value m env=b.value m env
 | .both a b, env => a.read m env ∧ b.read m env
 | .imp a b, env => a.read m env → b.read m env
 | .neg a, env => ¬a.read m env
 | .all k a, env => ∀ x : T, a.read m (insertAt env k x)
 | .some k a, env => ∃ x : T, a.read m (insertAt env k x)

theorem binding {T : Type w} (env : Nat → T) (k : Nat) (x : T) :
    insertAt env k x k=x := by simp [insertAt]

theorem other {T : Type w} (env : Nat → T) {i k : Nat} (x : T) (h : i≠k) :
    insertAt env k x i=env i := by simp [insertAt,h]

#print axioms binding
#print axioms other
end H3.Oracle

/-! A matching condition for right multiplication. -/
namespace H3.Oracle
open Alphabet
universe u w

def move {T : Type w} (m : Op T) (t z : T) : Prop :=
  ∀ r, ∃ d, ∀ b, m r (m b z)=m d (m b t) ∧ m d (m b z)=m r (m b z)

def matching : Sentence :=
  let t:=Term.var 1
  let z:=Term.var 2
  let r:=Term.var 3
  let d:=Term.var 4
  let b:=Term.var 5
  let l:=Term.mul r (.mul b z)
  .all 3 (.some 4 (.all 5 (.both (.eq l (.mul d (.mul b t)))
    (.eq (.mul d (.mul b z)) l))))

variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

theorem canonicalMove (P : presents c s m p) (t : T) :
    move m t (P.fill t) := by
  intro r
  refine ⟨P.fill r,fun b => ?_⟩
  rw [← P.center.right b,← P.center.right r,← P.center.left r,← P.center.left r,
      ← P.center.right r,P.fillTwice]
  exact ⟨rfl,rfl⟩

theorem fullLetters (P : presents c s m p) {z h : T}
    (e : ∀ i, m (p [i]) h=m (p [i]) z) (t : T) : m t h=m t z := by
  refine P.casesAdd (fun u => m u h=m u z) e ?_ t
  intro x y g k
  rw [P.distR,P.distR,g,k]

#print axioms fullLetters
end H3.Oracle

/-! Minimizing the total weight over the finitely many letters in x. -/
namespace H3.Oracle
open Alphabet
universe u w
variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

noncomputable def score (P : presents c s m p) : List A → T → Nat
 | [], _ => 0
 | i::l, y => P.wt (m (p [i]) y) + score P l y

def leq (P : presents c s m p) (x y : T) : Prop :=
  ∀ i, P.atN x i≤P.atN y i

theorem under (P : presents c s m p) {z : T} (r : T) {b : A}
    (h : 0<P.atN z b) : leq P (m r (p [b])) (m r z) := by
  intro i
  rcases P.split h with e|⟨t,e⟩
  · rw [e]
    exact Nat.le_refl _
  · rw [e,P.distL,P.addN]
    have := P.bound (m r (p [b])) i
    omega

theorem total (P : presents c s m p) {x y : T} (l : List A)
    (h : ∀ i, i ∈ l → leq P (m (p [i]) x) (m (p [i]) y)) :
    score P l x ≤ score P l y := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    rw [score,score]
    exact Nat.add_le_add (lengthMono (h i (by simp)))
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem tied (P : presents c s m p) {x y : T} (l : List A)
    (h : ∀ i, i ∈ l → leq P (m (p [i]) x) (m (p [i]) y))
    (e : score P l y ≤ score P l x) :
    ∀ i, i ∈ l → m (p [i]) x=m (p [i]) y := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [score,score] at e
    have H := h i (by simp)
    have G := fun j (hj : j∈l) => h j (List.mem_cons_of_mem _ hj)
    have b : P.wt (m (p [i]) x) ≤ P.wt (m (p [i]) y) := lengthMono H
    have t := total P l G
    intro a ha
    rcases List.mem_cons.mp ha with rfl|u
    · exact P.weightEq H (show P.wt _≤P.wt _ from by omega)
    · exact ih G (by omega) a u

#print axioms under
#print axioms total
#print axioms tied
end H3.Oracle

/-! The equation zz=zt closes the descent under the letters of z. -/
namespace H3.Oracle
open Alphabet
universe u w
variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

theorem many (P : presents c s m p) {d z w : T}
    (big : ¬letter p z) (e : m d z=w)
    (h : ∀ i, 0<P.atN z i → m d (p [i])=w) :
    P.fill w=w := by
  obtain ⟨i,u,rfl⟩ := P.parts big
  obtain ⟨j,hj⟩ := P.pos u
  have g := h i ((P.partMem _ _ _).mpr (Or.inl (P.unitPos i)))
  have k := h j ((P.partMem _ _ _).mpr (Or.inr hj))
  have L := under P d hj
  rw [k] at L
  rw [P.distL,g] at e
  apply P.full
  apply P.ext
  intro b
  rw [P.addN]
  have r := congrArg (fun x => P.atN x b) e
  change P.atN (P.add w (m d u)) b=P.atN w b at r
  rw [P.addN] at r
  have := L b
  have := P.bound w b
  omega

theorem nextSlot (P : presents c s m p) {z : T} {a i j : A}
    (g : m z z=m z (p [i])) (u : 0<P.atN z a)
    (v : 0<P.atN (m (p [a]) z) j) :
    ∃ b, 0<P.atN z b ∧ s b i=j := by
  apply (P.inRight z i j).mp
  rw [← g]
  obtain ⟨k,hk,h⟩ := (P.inLeft a z j).mp v
  exact (P.inProd z z j).mpr ⟨a,u,k,hk,h⟩

theorem falls (P : presents c s m p) {z : T} {i : A}
    (mv : move m (p [i]) z) (a b : A) (v : 0<P.atN (m (p [a]) z) (s b i)) (r : T) :
    leq P (m r (m (p [b]) z)) (m r (m (p [a]) z)) := by
  obtain ⟨d,h⟩ := mv r
  rw [(h (p [b])).1, P.one, ← (h (p [a])).2]
  exact under P d v

#print axioms many
#print axioms nextSlot
#print axioms falls
end H3.Oracle

/-! Saturation on a given support. -/
namespace H3.Oracle
open Alphabet
universe u w
variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

def columns (P : presents c s m p) (x w : T) : Prop :=
  ∀ a, 0<P.atN x a → P.fill (m (p [a]) w)=m (p [a]) w

end H3.Oracle

/-! A chosen preimage for each output letter preserves any positive multiplicities. -/
namespace H3.Oracle
open Alphabet
universe u w
variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

def image (P : presents c s m p) (f : A → A) (v t : T) : Prop :=
  ∀ j, 0<P.atN v j ↔ ∃ k, 0<P.atN t k ∧ f k=j

theorem liftRow (P : presents c s m p) (y : A) (f : A → A) (t : T)
    (link : ∀ i, 0<P.atN t i → s (f i) y=i) :
    ∃ v, m v (p [y])=t ∧ image P f v t := by
  revert link
  refine P.casesAdd (fun t => (∀ i, 0<P.atN t i → s (f i) y=i) →
    ∃ v, m v (p [y])=t ∧ image P f v t) ?_ ?_ t
  · intro j h
    refine ⟨p [f j],by rw [P.one,h _ (P.unitPos j)],?_⟩
    intro k
    constructor
    · exact fun u => ⟨j,P.unitPos j,P.singleBack u⟩
    · rintro ⟨i,u,rfl⟩
      rw [← P.singleBack u]
      exact P.unitPos _
  · intro t u g k h
    obtain ⟨a,ga,ia⟩ := g (fun i hi => h i ((P.partMem _ _ _).mpr (Or.inl hi)))
    obtain ⟨b,gb,ib⟩ := k (fun i hi => h i ((P.partMem _ _ _).mpr (Or.inr hi)))
    refine ⟨P.add a b,by rw [P.distR,ga,gb],?_⟩
    intro j
    rw [P.partMem,ia j,ib j]
    constructor
    · rintro (⟨i,h,rfl⟩|⟨i,h,rfl⟩)
      · exact ⟨i,(P.partMem _ _ i).mpr (Or.inl h),rfl⟩
      · exact ⟨i,(P.partMem _ _ i).mpr (Or.inr h),rfl⟩
    · rintro ⟨i,h,rfl⟩
      rcases (P.partMem _ _ _).mp h with q|q
      · exact Or.inl ⟨i,q,rfl⟩
      · exact Or.inr ⟨i,q,rfl⟩

theorem twins (P : presents c s m p) {x u v : T} (y : A)
    (hu : P.below u (m x (p [y]))) (e : P.same v u) :
    ∃ a b, m a (p [y])=u ∧ m b (p [y])=v ∧ P.same a b ∧ P.below a x := by
  classical
  have source : ∀ i, 0<P.atN u i → ∃ j, 0<P.atN x j ∧ s j y=i :=
    fun i hi => (P.inRight x y i).mp (hu i hi)
  let f := fun i => if h : 0<P.atN u i then (source i h).choose else y
  have F : ∀ i, 0<P.atN u i → 0<P.atN x (f i) ∧ s (f i) y=i := by
    intro i hi
    dsimp only [f]
    rw [dif_pos hi]
    exact (source i hi).choose_spec
  obtain ⟨a,ga,ia⟩ := liftRow P y f u (fun i hi => (F i hi).2)
  obtain ⟨b,gb,ib⟩ := liftRow P y f v (fun i hi => (F i ((e i).mp hi)).2)
  refine ⟨a,b,ga,gb,?_,?_⟩
  · intro j
    rw [ia j,ib j]
    exact exists_congr fun i => and_congr (e i).symm Iff.rfl
  · intro j hj
    obtain ⟨i,u0,rfl⟩ := (ia j).mp hj
    exact (F i u0).1

#print axioms liftRow
#print axioms twins
end H3.Oracle

/-! Products with the chosen column see only the support on this part of the alphabet. -/
namespace H3.Oracle
open Alphabet
universe u w
variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

theorem sat (P : presents c s m p) {x z : T} (full : columns P x z)
    (u : T) (k : P.below u x) : P.fill (m u z)=m u z := by
  revert k
  refine P.casesAdd (fun t => P.below t x → P.fill (m t z)=m t z) ?_ ?_ u
  · intro a h
    exact full a (h a (P.unitPos a))
  · intro r d hr hd b
    rw [P.distR,P.fillPlus,
      hr (fun i hi => b i ((P.partMem _ _ _).mpr (Or.inl hi))),
      hd (fun i hi => b i ((P.partMem _ _ _).mpr (Or.inr hi)))]

theorem sameValue (P : presents c s m p) {x z : T} (full : columns P x z)
    {u v : T} (e : P.same u v) (k : P.below u x) : m u z=m v z := by
  have g : P.below v x := fun i hi => k i ((e i).mpr hi)
  have f := P.fillEq e
  have h := congrArg (fun t => m t z) f
  change m (P.fill u) z=m (P.fill v) z at h
  rwa [← P.center.left,← P.center.left, sat P full u k, sat P full v g] at h

def rich (P : presents c s m p) (x : T) (y : A) :=
  ∀ {u v}, InRow m x u → P.below u (m x (p [y])) → P.same v u → InRow m x v

#print axioms sat
#print axioms sameValue

end H3.Oracle

/-! Thin weights and the nonuniform variant, with the local supply obtained above. -/
namespace H3.Oracle
open Alphabet
universe u w
variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

theorem richColumn (P : presents c s m p) {r0 : T} {b : A}
    (h : rich P r0 b) (hd : 2≤c)
    (k : A) (down : P.below (m r0 (p [k])) (m r0 (p [b]))) :
    (∀ i, P.atN (m r0 (p [k])) i≤1) ∧
    P.wt r0=P.wt (m r0 (p [k])) := by
  obtain ⟨z,eq,thin⟩ := P.thin (m r0 (p [k]))
  have row := h ⟨_,rfl⟩ down eq
  have le := P.rigid hd row thin
  have small := P.small r0 k
  have mono := P.monoThin (fun i => (eq i).mp) thin
  have e := P.weightEq mono (Nat.le_trans small le)
  rw [e] at thin le
  exact ⟨thin,Nat.le_antisymm le small⟩

theorem richSame (P : presents c s m p) {r0 : T} {b : A}
    (h : rich P r0 b) (hd : 2≤c)
    (k : A) (down : P.below (m r0 (p [k])) (m r0 (p [b]))) :
    m r0 (p [k])=m r0 (p [b]) := by
  obtain ⟨thin,e⟩ := richColumn P h hd k down
  apply P.weightEq (P.monoThin down thin)
  have g := P.small r0 b
  rw [e] at g
  exact g

theorem richUniform (P : presents c s m p) {r0 : T} {b : A}
    (h : rich P r0 b) (hd : 2≤c)
    (i j : A) (hi : 0<P.atN (m r0 (p [b])) i)
    (hj : 0<P.atN (m r0 (p [b])) j)
    (z : T) (row : InRow m r0 z) (le : P.below z (m r0 (p [b]))) :
    P.atN z i=P.atN z j := by
  obtain ⟨y,rfl⟩ := row
  revert le
  refine P.casesAdd (fun t => P.below (m r0 t) (m r0 (p [b])) →
    P.atN (m r0 t) i=P.atN (m r0 t) j) ?_ ?_ y
  · intro k down
    rw [richSame P h hd k down]
    have u := (richColumn P h hd b (fun _ x => x)).1
    have := u i
    have := u j
    omega
  · intro x y g k l
    rw [P.distL] at l ⊢
    have e := g (fun u t => l u ((P.partMem _ _ _).mpr (Or.inl t)))
    have f := k (fun u t => l u ((P.partMem _ _ _).mpr (Or.inr t)))
    rw [P.addN,P.addN,e,f]

theorem richAlone (P : presents c s m p) {r0 : T} {b : A}
    (h : rich P r0 b) (hd : 2≤c)
    (i j : A) (hi : 0<P.atN (m r0 (p [b])) i)
    (hj : 0<P.atN (m r0 (p [b])) j) : i=j := by
  by_cases e : i=j
  · exact e
  let t := m r0 (p [b])
  have same : P.same (P.add t (p [i])) t := by
    intro k
    rw [P.partMem]
    constructor
    · rintro (v|v)
      · exact v
      · rw [← P.singleBack v]
        exact hi
    · exact Or.inl
  have row := h ⟨p [b],rfl⟩ (fun _ v => v) same
  have u := richUniform P h hd i j hi hj _ row (fun k => (same k).mp)
  have th := (richColumn P h hd b (fun _ x => x)).1
  have ti := th i
  have tj := th j
  unfold t at u
  rw [P.addN,P.addN,P.atSingle,P.atSingle,if_pos rfl,if_neg e] at u
  omega

#print axioms richColumn
#print axioms richSame
#print axioms richUniform
#print axioms richAlone
end H3.Oracle

/-! The singleton predicate in coordinates. -/
namespace H3.Oracle
open Alphabet
universe u w
variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

theorem numbers (P : presents c s m p) (x : T) :
    letter p x ↔ ∃ i, P.atN x i=1 ∧ ∀ j, j≠i → P.atN x j=0 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,by rw [P.atSingle,if_pos rfl],
      fun j hn => by rw [P.atSingle,if_neg (Ne.symm hn)]⟩
  · rintro ⟨i,e,h⟩
    refine ⟨i,P.ext ?_⟩
    intro k
    rw [P.atSingle]
    by_cases f : i=k
    · subst k
      exact (if_pos rfl).trans e.symm
    · exact (if_neg f).trans (h k (Ne.symm f)).symm

#print axioms numbers
end H3.Oracle

/-! Uniform recognition with quantifier rank at most five.
Only the multiplication and equality are symbols of the object language. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
namespace RankFive
open H3 H3.Alphabet H3.Oracle
universe u w

variable {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
  {p : List A → T} {m : Op T}

/-- Equalizers of the two columns and the two rows. -/
def path (m : Op T) (z h y : T) : Prop :=
  ∀ d, (m d z = m d h → m d y = m d z) ∧ (m z d = m h d → m y d = m z d)

def mark (m : Op T) (z : T) : Prop :=
  ∃ h, m z z ≠ m z h ∧ m h z = m z h ∧ m h h = m z h ∧
    ∀ y, path m z h y →
      (m z y = m z z → ∀ r, m r y = m r z) ∧
      (m z y = m z h → ∀ r, m r y = m r h) ∧
      (m y y = m z y → ¬ (m z y ≠ m z z ∧ m z y ≠ m z h))

theorem pathAtoms (P : presents c s m p) {i : A} {y : T}
    (e : path m (p [i]) (P.fill (p [i])) y) (a : A) (ha : 0 < P.atN y a)
    (r : T) : m r (p [a]) = m r (p [i]) ∧ m (p [a]) r = m (p [i]) r := by
  have L (j : A) : m (p [j]) (p [a]) = m (p [j]) (p [i]) := by
    have h := (e (P.fill (p [j]))).1 (by
      rw [← P.center.right, ← P.center.left, P.fillTwice])
    rw [← P.center.left, ← P.center.left, P.one] at h
    have t := P.fillMono h (s j a) ((P.inLeft j y _).mpr ⟨a,ha,rfl⟩)
    rw [P.one,P.one,P.singleBack t]
  have R (j : A) : m (p [a]) (p [j]) = m (p [i]) (p [j]) := by
    have h := (e (P.fill (p [j]))).2 (by
      rw [← P.center.left, ← P.center.right, P.fillTwice])
    rw [← P.center.right, ← P.center.right, P.one] at h
    have t := P.fillMono h (s a j) ((P.inRight y j _).mpr ⟨a,ha,rfl⟩)
    rw [P.one,P.one,P.singleBack t]
  refine ⟨fullLetters P L r,?_⟩
  refine P.casesAdd (fun t => m (p [a]) t = m (p [i]) t) R ?_ r
  intro x z g k
  rw [P.distL,P.distL,g,k]

theorem pathScalar (P : presents c s m p) {i : A} {y : T}
    (e : path m (p [i]) (P.fill (p [i])) y) :
    ∃ n, ∀ r, m r y = P.copies n (m r (p [i])) ∧ m y r = P.copies n (m (p [i]) r) := by
  have f : ∀ a, 0 < P.atN y a → ∀ r,
      m r (p [a]) = m r (p [i]) ∧ m (p [a]) r = m (p [i]) r := pathAtoms P e
  clear e
  revert f
  refine P.casesAdd (fun y => (∀ a, 0 < P.atN y a → ∀ r,
      m r (p [a]) = m r (p [i]) ∧ m (p [a]) r = m (p [i]) r) →
      ∃ n, ∀ r, m r y = P.copies n (m r (p [i])) ∧ m y r = P.copies n (m (p [i]) r)) ?_ ?_ y
  · intro a h
    exact ⟨0,h a (P.unitPos a)⟩
  · intro x y hx hy f
    obtain ⟨a,ha⟩ := hx (fun j hj => f j ((P.partMem _ _ j).mpr (Or.inl hj)))
    obtain ⟨b,hb⟩ := hy (fun j hj => f j ((P.partMem _ _ j).mpr (Or.inr hj)))
    have sum (v : T) : P.add (P.copies a v) (P.copies b v) = P.copies (a+b+1) v := by
      apply P.ext
      intro j
      rw [P.addN,P.copyN,P.copyN,P.copyN,show a+b+1+1=a+1+(b+1) by omega, Nat.add_mul (a+1) (b+1)]
      omega
    refine ⟨a+b+1,fun r => ?_⟩
    rw [P.distL,P.distR,(ha r).1,(hb r).1,(ha r).2,(hb r).2,sum,sum]
    exact ⟨rfl,rfl⟩

theorem marked (P : presents c s m p) (hc : 2 ≤ c) (i : A) : mark m (p [i]) := by
  refine ⟨P.fill (p [i]),?_,?_,?_,?_⟩
  · rw [← P.center.right,P.one]
    exact (P.filledSingle hc _).symm
  · rw [← P.center.left,← P.center.right]
  · rw [← P.center.left,← P.center.right,P.fillTwice]
  intro y e
  obtain ⟨n,h⟩ := pathScalar P e
  let j := s i i
  have a : P.atN (m (p [i]) y) j = min c (n+1) := by
    rw [(h _).1,P.one,P.copyN,P.atSingle,if_pos (show s i i=j from rfl),Nat.mul_one]
  have b : P.atN (m (p [i]) (P.fill (p [i]))) j = c := by
    rw [← P.center.right,P.one,P.filled,if_pos (P.unitPos j)]
  have sat (v : T) (big : c ≤ n+1) : P.copies n v = P.fill v := by
    apply P.ext
    intro r
    rw [P.copyN,P.filled]
    split
    · rename_i ht
      exact Nat.min_eq_left (Nat.le_trans big (Nat.le_mul_of_pos_right _ ht))
    · rename_i ht
      rw [Nat.eq_zero_of_not_pos ht,Nat.mul_zero,Nat.min_zero]
  refine ⟨?_,?_,?_⟩
  · intro first r
    rw [first,P.one,P.atSingle,if_pos (show s i i=j from rfl)] at a
    have g : n=0 := by omega
    rw [(h r).1,g]
    rfl
  · intro last r
    rw [last,b] at a
    rw [(h r).1,← P.center.right,sat _ (by omega)]
  · rintro square ⟨early,late⟩
    have pos : 0 < n := by
      by_cases g : n=0
      · exact (early (by rw [(h _).1,g]; rfl)).elim
      · omega
    have eq : m y (p [i]) = m (p [i]) y := (h _).2.trans (h _).1.symm
    rw [(h y).1,eq] at square
    have count := congrArg (fun v => P.atN v j) square
    change P.atN _ j = P.atN _ j at count
    rw [P.copyN,a] at count
    have big : c ≤ n+1 := by
      have lower := Nat.mul_le_mul_right (min c (n+1)) (show 2 ≤ n+1 by omega)
      omega
    exact late (by rw [(h _).1,sat _ big,← P.center.right])

/-- If augmenting a column with a letter and with two copies gives
the same column, no row has acquired a new output letter. -/
theorem unchanged (P : presents c s m p) (hc : 2 ≤ c) (b : T) (i : A)
    (eq : ∀ r, m r (P.add (P.add b (p [i])) (p [i])) = m r (P.add b (p [i])))
    (z : T) (f : ∀ y, P.fill (m z y) = m z y) :
    m z (P.add b (p [i])) = m z b := by
  have old (a : A) : 0 < P.atN (m (p [a]) b) (s a i) := by
    have e := congrArg (fun y => P.atN y (s a i)) (eq (p [a]))
    dsimp only at e
    rw [P.distL,P.distL,P.one,P.addN,P.addN,P.atSingle,if_pos rfl] at e
    omega
  have inc : P.below (m z (p [i])) (m z b) := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := (P.inRight z i j).mp hj
    obtain ⟨k,hk,e⟩ := (P.inLeft a b _).mp (old a)
    exact (P.inProd z b _).mpr ⟨a,ha,k,hk,e⟩
  rw [P.distL]
  apply P.ext
  intro j
  have e := congrArg (fun y => P.atN y j) (P.toFull inc (f b))
  dsimp only at e
  rw [P.addN] at e ⊢
  rwa [Nat.add_comm]

theorem erasure (P : presents c s m p) (hc : 2 ≤ c) {z h : T}
    (f : ∀ r, P.fill (m z r) = m z r) (w : T)
    (rigid : ∀ y, path m z h y → m z y = m z w → ∀ r, m r y = m r w)
    (u : T) (b : T) (good : ∀ v, P.below v u → path m z h (P.add b v))
    (hit : m z (P.add b u) = m z w) : m z b = m z w := by
  revert b
  refine P.casesAdd (fun u => ∀ b, (∀ v, P.below v u → path m z h (P.add b v)) →
      m z (P.add b u) = m z w → m z b = m z w) ?_ ?_ u
  · intro a b good hit
    have e₁ := rigid _ (good _ (fun _ h => h)) hit
    have hit' : m z (P.add (P.add b (p [a])) (p [a])) = m z w := by
      rw [P.assoc,P.distL z b,P.distL z (p [a])]
      have dbl := P.fillDouble (m z (p [a]))
      rw [f] at dbl
      rw [dbl, ← P.distL, hit]
    have pth : path m z h (P.add (P.add b (p [a])) (p [a])) := by
      rw [P.assoc]
      exact good _ fun j hj => ((P.partMem _ _ j).mp hj).elim id id
    have e₂ := rigid _ pth hit'
    exact (unchanged P hc b a (fun r => (e₂ r).trans (e₁ r).symm) z f).symm.trans hit
  · intro x y ihx ihy b good hit
    apply ihx b (fun v hv => good v fun j hj =>
      (P.partMem x y j).mpr (Or.inl (hv j hj)))
    apply ihy (P.add b x) _ ((P.assoc b x y ▸ hit) : m z (P.add (P.add b x) y) = m z w)
    intro v hv
    rw [P.assoc]
    apply good
    intro j hj
    exact (P.partMem x y j).mpr (((P.partMem x v j).mp hj).imp_right (hv j))

theorem stay (P : presents c s m p) {z h : T}
    (f : ∀ r, P.fill (m z r) = m z r)
    (g : ∀ r, P.fill (m r z) = m r z)
    (b w : T) (pb : path m z h b) (pw : path m z h w)
    (v : T) (hv : P.below v w) : path m z h (P.add b v) := by
  intro d
  constructor
  · intro hd
    rw [P.distL,(pb d).1 hd]
    have inc := P.belowProd d hv
    rw [(pw d).1 hd] at inc
    apply P.ext
    intro j
    have e := congrArg (fun y => P.atN y j) (P.toFull inc (g d))
    dsimp only at e
    rw [P.addN] at e ⊢
    rwa [Nat.add_comm]
  · intro hd
    rw [P.distR,(pb d).2 hd]
    have inc : P.below (m v d) (m w d) := by
      intro j hj
      obtain ⟨a,ha,i,hi,rfl⟩ := (P.inProd v d j).mp hj
      exact (P.inProd w d _).mpr ⟨a,hv _ ha,i,hi,rfl⟩
    rw [(pw d).2 hd] at inc
    apply P.ext
    intro j
    have e := congrArg (fun y => P.atN y j) (P.toFull inc (f d))
    dsimp only at e
    rw [P.addN] at e ⊢
    rwa [Nat.add_comm]

theorem unmarked (P : presents c s m p) (hc : 2 ≤ c) (z : T)
    (f : ∀ r, P.fill (m z r) = m z r)
    (g : ∀ r, P.fill (m r z) = m r z) : ¬mark m z := by
  rintro ⟨h,ne,hz,hh,test⟩
  have pz : path m z h z := fun _ => ⟨fun _ => rfl,fun _ => rfl⟩
  have ph : path m z h h := fun _ => ⟨Eq.symm,Eq.symm⟩
  have joined := stay P f g z h pz ph h (fun _ a => a)
  have dbl := P.fillDouble (m z h)
  rw [f] at dbl
  have sq : m (P.add z h) (P.add z h) = m z (P.add z h) := by
    rw [P.distR,P.distL h,P.distL z,hz,hh,dbl,P.assoc,dbl]
  have first : m z (P.add z h) ≠ m z z := by
    intro e
    have e' : m z (P.add h z) = m z z := by
      rw [P.distL] at e ⊢
      refine Eq.trans ?_ e
      apply P.ext
      intro j
      rw [P.addN,P.addN,Nat.add_comm]
    exact ne (erasure P hc f z (fun y a => (test y a).1) z h
      (stay P f g h z ph pz) e').symm
  have last : m z (P.add z h) ≠ m z h :=
    fun e => ne (erasure P hc f h (fun y a => (test y a).2.1) h z (stay P f g z h pz ph) e)
  exact (test _ joined).2.2 sq ⟨first,last⟩

def rows (m : Op T) (x t z : T) : Prop :=
  ∀ b u, (InRow m x (m u (m b t)) → InRow m x (m u (m b z))) ∧
         (InRow m x (m u (m b z)) → InRow m x (m u (m b t)))

def ask (m : Op T) (x : T) : Prop :=
  ∀ t, ∃ z, m z z = m z t ∧ ¬mark m z ∧ move m t z ∧ rows m x t z

theorem passesFive (P : presents c s m p) (hc : 2 ≤ c) (i : A) : ask m (p [i]) := by
  intro t
  refine ⟨P.fill t,?_,unmarked P hc _ ?_ ?_,canonicalMove P t,?_⟩
  · rw [← P.center.right,← P.center.left,P.fillTwice]
  · intro r
    rw [← P.center.left,P.fillTwice]
  · intro r
    rw [← P.center.right,P.fillTwice]
  · intro b u
    rw [← P.center.right,← P.center.right]
    exact ⟨fun e => P.center.row e, fun e => P.rowDown e (fun j hj => (P.fillMem _ j).mpr hj)⟩

theorem lowestFive (P : presents c s m p) (hc : 2 ≤ c) (x z : T) (i : A)
    (g : m z z = m z (p [i])) (neg : ¬mark m z) (mv : move m (p [i]) z) :
    ∃ a : A, columns P x (m (p [a]) z) := by
  let value := fun a : A => score P (P.rep x) (m (p [a]) z)
  obtain ⟨a,ha,least⟩ := leastValue value (fun b => 0<P.atN z b) (P.pos z)
  refine ⟨a,?_⟩
  intro r hr
  obtain ⟨d,h⟩ := mv (p [r])
  have big : ¬letter p (m (p [a]) z) := by
    intro w
    obtain ⟨u,hu⟩ := ((P.singleProd hc _ _).mp w).2
    exact neg (hu ▸ marked P hc u)
  apply many P big (h (p [a])).2
  intro j hj
  obtain ⟨b,hb,rfl⟩ := nextSlot P g ha hj
  rw [← P.one b i, ← (h (p [b])).1]
  exact tied P (x:=m (p [b]) z) (y:=m (p [a]) z) (P.rep x)
    (fun l _ => falls P mv a b hj (p [l])) (least b hb) r (List.count_pos_iff.mp hr)

theorem richFive (P : presents c s m p) (hc : 2 ≤ c) {x : T} (h : ask m x) :
    ∃ y, rich P x y := by
  obtain ⟨i,_⟩ := P.pos x
  obtain ⟨z,g,neg,mv,cl⟩ := h (p [i])
  obtain ⟨a,sat0⟩ := lowestFive P hc x z i g neg mv
  refine ⟨s a i,?_⟩
  intro u v row hu e
  obtain ⟨l,r,gl,gr,k,w⟩ := twins P (s a i) hu e
  have E := sameValue P sat0 k w
  have L := (cl (p [a]) l).1
  have R := (cl (p [a]) r).2
  rw [P.one,gl,E] at L
  rw [P.one,gr] at R
  exact R (L row)

theorem only (P : presents c s m p) (hc : 2 ≤ c) {x : T} (h : ∃ y, rich P x y) :
    letter p x := by
  obtain ⟨b,K⟩ := h
  let t := m x (p [b])
  obtain ⟨i,hi⟩ := P.pos t
  have th := (richColumn P K hc b (fun _ z => z)).1
  have e : p [i]=t := by
    apply P.ext
    intro k
    rw [P.atSingle]
    by_cases v : 0<P.atN t k
    · have eq := richAlone P K hc i k hi v
      rw [if_pos eq]
      have g : P.atN t k≤1 := th k
      omega
    · have ne : i≠k := by
        intro z
        subst k
        exact v hi
      rw [if_neg ne]
      omega
  exact ((P.singleProd hc x (p [b])).mp ⟨i,e⟩).1

theorem criterionFive (P : presents c s m p) (hc : 2 ≤ c) (x : T) :
    ask m x ↔ letter p x := by
  constructor
  · exact fun h => only P hc (richFive P hc h)
  · rintro ⟨i,rfl⟩
    exact passesFive P hc i

/-- Slots 0 through 5 are x,t,z,h,y,d or x,t,z,b,u,a. -/
def guardSyntax : Sentence :=
  let z := Term.var 2
  let h := Term.var 3
  let y := Term.var 4
  let d := Term.var 5
  .all 5 (.both
    (.imp (.eq (.mul d z) (.mul d h)) (.eq (.mul d y) (.mul d z)))
    (.imp (.eq (.mul z d) (.mul h d)) (.eq (.mul y d) (.mul z d))))

def markSyntax : Sentence :=
  let z := Term.var 2
  let h := Term.var 3
  let y := Term.var 4
  let r := Term.var 5
  let zh := Term.mul z h
  let zz := Term.mul z z
  let zy := Term.mul z y
  let atZ := Sentence.eq zy zz
  let atH := Sentence.eq zy zh
  let testZ := Sentence.imp atZ (.all 5 (.eq (.mul r y) (.mul r z)))
  let testH := Sentence.imp atH (.all 5 (.eq (.mul r y) (.mul r h)))
  let square := Sentence.imp (.eq (.mul y y) zy) (.neg (.both (.neg atZ) (.neg atH)))
  .some 3 (.both (.neg (.eq zz zh)) (.both (.eq (.mul h z) zh) (.both (.eq (.mul h h) zh)
    (.all 4 (.imp guardSyntax (.both testZ (.both testH square)))))))

def rowsSyntax : Sentence :=
  let x := Term.var 0
  let t := Term.var 1
  let z := Term.var 2
  let b := Term.var 3
  let u := Term.var 4
  let row := Term.mul x (.var 5)
  let first := Sentence.some 5 (.eq row (.mul u (.mul b t)))
  let last := Sentence.some 5 (.eq row (.mul u (.mul b z)))
  .all 3 (.all 4 (.both (.imp first last) (.imp last first)))

def formula : Sentence :=
  .all 1 (.some 2 (.both (.eq (.mul (.var 2) (.var 2)) (.mul (.var 2) (.var 1)))
     (.both (.neg markSyntax) (.both matching rowsSyntax))))

theorem rank : formula.depth = 5 := by rfl

theorem scope : formula.scope [0] = true ∧ formula.scope [] = false := by
  exact ⟨rfl,rfl⟩

theorem parse (op : Op T) (env : Nat → T) :
    formula.read op env ↔ ask op (env 0) := by
  exact Iff.rfl

theorem recognize (P : presents c s m p) (hc : 2 ≤ c) (env : Nat → T) :
    formula.read m env ↔ letter p (env 0) := (parse _ _).trans (criterionFive P hc _)

#print axioms marked
#print axioms unmarked
#print axioms criterionFive
#print axioms rank
#print axioms scope
#print axioms parse
#print axioms recognize
end RankFive

namespace H3.Oracle
open Alphabet
universe u w

def query : Sentence := RankFive.formula

theorem rank : query.depth = 5 := RankFive.rank

theorem scope : query.scope [0] = true ∧ query.scope [] = false := RankFive.scope

theorem recognize {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
    {p : List A → T} {m : Op T} (hc : 2 ≤ c) (P : presents c s m p) (env : Nat → T) :
    query.read m env ↔ letter p (env 0) := RankFive.recognize P hc env

theorem exactly {A : Type u} [DecidableEq A] {T : Type w} {c : Nat} {s : Op A}
    {p : List A → T} {m : Op T} (hc : 2≤c) (P : presents c s m p) (x : T) :
    query.read m (fun _ => x) ↔ ∃ i, P.atN x i=1 ∧ ∀ j, j≠i → P.atN x j=0 := by
  exact (recognize hc P (fun _ => x)).trans (numbers P x)

end H3.Oracle

/-! Semantic invariance under an automorphism. -/
namespace H3.Threshold
open Alphabet Oracle
universe u v w

def oneOperation : Op Bool := fun _ _ => false
noncomputable def ins : List Bool → Carrier Bool 1 := encode false 1
noncomputable def table : Op (Carrier Bool 1) := multiply oneOperation false 1
def canSee (c : Nat) : Prop :=
  ∃ q : Sentence, q.scope [0]=true ∧
    ∀ (A : Type) [DecidableEq A] (s : Op A) (a : A) (x : Carrier A c),
      (q.read (multiply s a c) (fun _ => x) ↔ letter (encode a c) x)
def fixedLetters (c : Nat) : Prop :=
  ∀ (A : Type) [DecidableEq A] (s : Op A) (a : A)
    (f g : Carrier A c → Carrier A c),
    isom (multiply s a c) (multiply s a c) f g →
    ∀ x, (letter (encode a c) (f x) ↔ letter (encode a c) x)

variable {T : Type w} {m : Op T} {f g : T → T}

theorem preservesTerm (e : isom m m f g) (env : Nat → T) (t : Term) :
    t.value m (fun i => f (env i))=f (t.value m env) := by
  induction t with
  | var => rfl
  | mul l r h k =>
    rw [Term.value,Term.value,h,k,e.2.2]

theorem substMap (f : T → T) (env : Nat → T) (n : Nat) (x : T) :
    insertAt (fun i => f (env i)) n (f x)=(fun i => f (insertAt env n x i)) := by
  funext i
  by_cases h : i=n
  · subst i
    rw [binding,binding]
  rw [other _ _ h,other _ _ h]

theorem preserves (e : isom m m f g) (q : Sentence) (env : Nat → T) :
    q.read m env ↔ q.read m (fun i => f (env i)) := by
  induction q generalizing env with
  | eq a b =>
    rw [Sentence.read,Sentence.read,preservesTerm e,preservesTerm e]
    exact ⟨congrArg f,e.inj⟩
  | both a b u v =>
    rw [Sentence.read,Sentence.read]
    exact and_congr (u env) (v env)
  | imp a b u v =>
    rw [Sentence.read,Sentence.read]
    exact imp_congr (u env) (v env)
  | neg a u =>
    rw [Sentence.read,Sentence.read]
    exact not_congr (u env)
  | all i a u =>
    rw [Sentence.read,Sentence.read]
    constructor
    · intro h y
      have z := (u _).mp (h (g y))
      rw [← substMap,e.2.1] at z
      exact z
    · intro h x
      have z := h (f x)
      rw [substMap] at z
      exact (u _).mpr z
  | some i a u =>
    rw [Sentence.read,Sentence.read]
    constructor
    · rintro ⟨x,h⟩
      refine ⟨f x,?_⟩
      rw [substMap]
      exact (u _).mp h
    · rintro ⟨y,h⟩
      refine ⟨g y,(u _).mpr ?_⟩
      rw [← substMap,e.2.1]
      exact h

#print axioms preservesTerm
#print axioms substMap
#print axioms preserves
end H3.Threshold

/-! The constant magma and its power table. -/
namespace H3.Threshold
open Alphabet Oracle
universe u v w

variable {T : Type w} {m : Op T} {f g : T → T}

theorem model : presents 1 oneOperation table ins :=
  make oneOperation false (by decide)

theorem constantTable (x y : Carrier Bool 1) : table x y=ins [false] := by
  have P := model
  apply P.ext
  intro i
  rw [P.atSingle]
  have low := P.inProd x y i
  have high := P.bound (table x y) i
  by_cases h : false=i
  · rw [if_pos h]
    obtain ⟨a,ha⟩ := P.pos x
    obtain ⟨b,hb⟩ := P.pos y
    have := low.mpr ⟨a,ha,b,hb,h⟩
    omega
  · rw [if_neg h]
    apply Nat.eq_zero_of_not_pos
    intro w
    obtain ⟨_,_,_,_,e⟩ := low.mp w
    exact h e

theorem pairNotSingle : ¬letter ins (ins [false,true]) := by
  rintro ⟨i,e⟩
  have P := model
  have a : 0<P.atN (ins [i]) false := by
    rw [e]
    exact (P.mem (by decide : [false,true]≠[]) false).mpr (by decide)
  have b : 0<P.atN (ins [i]) true := by
    rw [e]
    exact (P.mem (by decide : [false,true]≠[]) true).mpr (by decide)
  rw [P.atSingle] at a b
  cases i
  · simp at b
  · simp at a

noncomputable def swap (x : Carrier Bool 1) : Carrier Bool 1 := by
  classical
  exact if x=ins [true] then ins [false,true] else
        if x=ins [false,true] then ins [true] else x

theorem swapSmall : swap (ins [true])=ins [false,true] := by
  classical
  rw [swap, if_pos rfl]

theorem swapLarge : swap (ins [false,true])=ins [true] := by
  classical
  have n : ins [false,true]≠ins [true] :=
    fun e => pairNotSingle ⟨true,e.symm⟩
  rw [swap, if_neg n,if_pos rfl]

theorem twice (x : Carrier Bool 1) : swap (swap x)=x := by
  classical
  by_cases a : x=ins [true]
  · rw [a,swapSmall,swapLarge]
  by_cases b : x=ins [false,true]
  · rw [b,swapLarge,swapSmall]
  have h : swap x=x := by rw [swap,if_neg a,if_neg b]
  rw [h,h]

theorem symmetry : isom table table swap swap := by
  classical
  refine ⟨twice,twice,?_⟩
  intro x y
  have a : ins [false]≠ins [true] :=
    fun e => Bool.false_ne_true (model.single e)
  have b : ins [false]≠ins [false,true] :=
    fun e => pairNotSingle ⟨false,e⟩
  rw [constantTable,constantTable,swap,if_neg a,if_neg b]

#print axioms model
#print axioms constantTable
#print axioms pairNotSingle
#print axioms swapSmall
#print axioms swapLarge
#print axioms twice
#print axioms symmetry
end H3.Threshold

/-! Sufficiency and necessity. -/
namespace H3.Threshold
open Alphabet Oracle
universe u v w

variable {T : Type w} {m : Op T} {f g : T → T}

theorem indistinguishable (q : Sentence) :
    q.read table (fun _ => ins [true]) ↔ q.read table (fun _ => ins [false,true]) := by
  have t := preserves symmetry q (fun _ => ins [true])
  simp only [swapSmall] at t
  exact t

theorem noDefinition : ¬canSee 1 := by
  rintro ⟨q,_,h⟩
  have atTrue := h Bool oneOperation false (ins [true])
  have atPair := h Bool oneOperation false (ins [false,true])
  exact pairNotSingle (atPair.mp ((indistinguishable q).mp (atTrue.mpr ⟨true,rfl⟩)))

theorem noSymmetryRequirement : ¬fixedLetters 1 := by
  intro h
  have t : letter ins (swap (ins [true])) :=
    (h Bool oneOperation false swap swap symmetry (ins [true])).mpr ⟨true,rfl⟩
  rw [swapSmall] at t
  exact pairNotSingle t

theorem readsCounts {A : Type u} [DecidableEq A] (s : Op A) (a : A)
    {c : Nat} (hc : 2≤c) (x : Carrier A c) :
    query.read (multiply s a c) (fun _ => x) ↔
      ∃ i, x.val i=1 ∧ ∀ j, j≠i → x.val j=0 := by
  have P := make s a (show 0<c by omega)
  have e : P.atN x=x.val := by
    obtain ⟨l,h,rfl⟩ := P.2.1 x
    rw [enc a c _ h]
    exact funext (P.eval h)
  rw [exactly hc P,e]

theorem enough (c : Nat) (hc : 2≤c) : canSee c := by
  refine ⟨query,Oracle.scope.1,?_⟩
  intro A inst s a x
  have P := make s a (show 0<c by omega)
  exact recognize hc P (fun _ => x)

theorem invariant (c : Nat) (hc : 2≤c) : fixedLetters c := by
  intro A inst s a f g e x
  have P := make s a (show 0<c by omega)
  exact Alphabet.reflection a a (.inl hc) P P e x

#print axioms indistinguishable
#print axioms noDefinition
#print axioms noSymmetryRequirement
#print axioms readsCounts
#print axioms enough
#print axioms invariant
end H3.Threshold

/-! The threshold at cap two. -/
namespace H3.Threshold
open Alphabet Oracle
universe u v w

theorem powerTable : presents 1 oneOperation table ins ∧
    ∀ x y, table x y=ins [false] := by
  exact ⟨model,constantTable⟩

theorem noMark : ∃ f : Carrier Bool 1 → Carrier Bool 1,
    isom table table f f ∧ f (ins [true])=ins [false,true] ∧
    letter ins (ins [true]) ∧ ¬letter ins (ins [false,true]) := by
  exact ⟨swap,symmetry,swapSmall,⟨true,rfl⟩,pairNotSingle⟩

theorem invisible (q : Sentence) :
    q.read table (fun _ => ins [true]) ↔ q.read table (fun _ => ins [false,true]) := by
  exact indistinguishable q

theorem universal {A : Type u} [DecidableEq A] (s : Op A) (a : A)
    {c : Nat} (hc : 2≤c) (x : Carrier A c) :
    query.read (multiply s a c) (fun _ => x) ↔
      ∃ i, x.val i=1 ∧ ∀ j, j≠i → x.val j=0 := by
  exact readsCounts s a hc x

theorem sharpReading {c : Nat} (hc : 0<c) : canSee c ↔ 2≤c := by
  refine ⟨?_,enough c⟩
  intro r
  by_cases u : c=1
  · subst c
    exact (noDefinition r).elim
  omega

theorem sharpSymmetry {c : Nat} (hc : 0<c) : fixedLetters c ↔ 2≤c := by
  refine ⟨?_,invariant c⟩
  intro r
  by_cases u : c=1
  · subst c
    exact (noSymmetryRequirement r).elim
  omega

theorem toRecognizeOne : ∀ c : Nat, 0<c →
    ((canSee c ↔ 2≤c) ∧ (fixedLetters c ↔ 2≤c)) := by
  exact fun _ hc => ⟨sharpReading hc,sharpSymmetry hc⟩

#print axioms powerTable
#print axioms noMark
#print axioms invisible
#print axioms universal
#print axioms sharpReading
#print axioms sharpSymmetry
#print axioms toRecognizeOne
end H3.Threshold

/-! The coefficient formula. Each sum uses one index per support element.
    Multiplicities enter as natural numbers, with one cap after the sum. -/
namespace H3.Convolution
open H3.Alphabet
universe u
variable {A : Type u} [DecidableEq A] {c : Nat}

-- Keep one occurrence of each letter for the support enumeration.
noncomputable def support (X : Carrier A c) : List A := trim 1 (raw X)

theorem supportNodup (X : Carrier A c) : (support X).Nodup := by
  unfold support
  generalize raw X = l
  induction l with
  | nil => exact List.nodup_nil
  | cons i l ih =>
    rw [trim]
    split
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun z => Nat.not_lt_of_ge
        (List.count_pos_iff.mpr ((trimMem (by decide : 0 < 1) l i).mp z)) h, ih⟩
    · exact ih

theorem inSupport (hc : 0 < c) (X : Carrier A c) (i : A) :
    i ∈ support X ↔ 0 < X.val i := by
  have h := congrFun (rawSpec X).2 i
  unfold counts at h
  rw [support, trimMem (by decide : 0 < 1), ← List.count_pos_iff]
  omega

-- Inserting one occurrence increments exactly one summand.
private theorem increment (w : A → Nat) (l I : List A) (a : A)
    (nd : I.Nodup) (ha : a ∈ I) :
    (I.map (fun i => (a :: l).count i * w i)).sum =
      w a + (I.map (fun i => l.count i * w i)).sum := by
  induction I with
  | nil => simp at ha
  | cons j I ih =>
    obtain ⟨nj, nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    by_cases e : a = j
    · subst j
      have tail : I.map (fun i => (a :: l).count i * w i) =
          I.map (fun i => l.count i * w i) := by
        apply List.map_congr_left
        intro i hi
        rw [List.count_cons_of_ne (show a ≠ i from fun h => nj (h.symm ▸ hi))]
      rw [tail, List.count_cons_self, Nat.add_mul, Nat.one_mul]
      omega
    · rw [List.count_cons_of_ne e, ih nd' ((List.mem_cons.mp ha).resolve_left e)]
      omega

private theorem regroup (w : A → Nat) (l I : List A) (nd : I.Nodup)
    (covers : ∀ i, i ∈ l → i ∈ I) :
    (l.map w).sum = (I.map (fun i => l.count i * w i)).sum := by
  induction l with
  | nil =>
    clear covers nd
    induction I with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.count_nil, Nat.zero_mul,
        Nat.zero_add, ← ih]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, increment w l I a nd (covers a (by simp)),
      ih (fun i h => covers i (List.mem_cons_of_mem _ h))]

private theorem rowCount (f : A → A) (r : List A) (t : A) (n : Nat) :
    n * (r.map f).count t =
      (r.map (fun j => if f j = t then n else 0)).sum := by
  induction r with
  | nil => simp
  | cons j r ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.count_cons, Nat.mul_add, ih]
    by_cases h : f j = t <;> simp [h, Nat.add_comm]

private theorem countPairs (s : Op A) (l r : List A) (t : A) :
    (pairs s l r).count t =
      (l.map (fun i => (r.map (s i)).count t)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (r.map (s i) ++ pairs s l r).count t = _
    rw [List.count_append, ih, List.map_cons, List.sum_cons]

-- Trim a representative first so ordinary counts are the actual coefficients.
private theorem actual (X : Carrier A c) (i : A) :
    (trim c (raw X)).count i = X.val i := by
  rw [trimCount]
  exact congrFun (rawSpec X).2 i

private theorem sameCounts (l : List A) :
    counts c l = counts c (trim c l) := by
  funext i
  simp only [counts, trimCount]
  omega

theorem coefficient (s : Op A) (a : A) (hc : 0 < c)
    (X Y : Carrier A c) (t : A) :
    (multiply s a c X Y).val t =
      min c ((support X).map (fun i =>
        ((support Y).map (fun j => if s i j = t then X.val i * Y.val j else 0)).sum)).sum := by
  have cover (Z : Carrier A c) (i : A) (h : i ∈ trim c (raw Z)) : i ∈ support Z := by
    rw [inSupport hc, ← actual Z, List.count_pos_iff]
    exact h
  rw [multiply, enc a c _ (pairNe s (rawSpec X).1 (rawSpec Y).1),
      pairSame (c := c) s (sameCounts (raw X)) (sameCounts (raw Y))]
  unfold counts
  rw [countPairs, regroup _ _ (support X) (supportNodup X) (cover X)]
  apply congrArg (min c)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [actual X, rowCount, regroup _ _ (support Y) (supportNodup Y) (cover Y)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  rw [actual Y]
  by_cases h : s i j = t <;> simp [h, Nat.mul_comm]

#print axioms supportNodup
#print axioms inSupport
#print axioms coefficient
end H3.Convolution

/-! One-round back-and-forth on a three-element semigroup.
The language has a binary function. The invariant covers terms of
arbitrary depth by using a relation closed under the operation. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace RankLower
open H3 H3.Oracle H3.Alphabet

universe u

section Game
variable {T : Type u} {m : Op T}

def good (m : Op T) (R : T → T → Prop) : Prop :=
  ∀ {a b c d}, R a b → R c d →
    (a = c ↔ b = d) ∧ R (m a c) (m b d)

theorem terms {R : T → T → Prop} (h : good m R)
    {e f : Nat → T} (he : ∀ i, R (e i) (f i)) (t : Term) :
    R (t.value m e) (t.value m f) := by
  induction t with
  | var i => exact he i
  | mul a b u v => exact (h u v).2

theorem ground {R : T → T → Prop} (h : good m R)
    {e f : Nat → T} (he : ∀ i, R (e i) (f i)) (q : Sentence) (hq : q.depth ≤ 0) :
    q.read m e ↔ q.read m f := by
  induction q with
  | eq a b => exact (h (terms h he a) (terms h he b)).1
  | both a b u v =>
    rw [Sentence.depth] at hq
    exact and_congr (u (by omega)) (v (by omega))
  | imp a b u v =>
    rw [Sentence.depth] at hq
    exact imp_congr (u (by omega)) (v (by omega))
  | neg a u => exact not_congr (u hq)
  | all _ _ _ | some _ _ _ => rw [Sentence.depth] at hq; omega

def extend (m : Op T) (x y a b : T) : Prop :=
    ∃ R, good m R ∧ R x y ∧ R a b

theorem oneMove {x y a b : T} (e : extend m x y a b)
    (i : Nat) (q : Sentence) (hq : q.depth ≤ 0) :
    q.read m (insertAt (fun _ => x) i a) ↔ q.read m (insertAt (fun _ => y) i b) := by
  obtain ⟨R,h,xy,ab⟩ := e
  refine ground h ?_ q hq
  intro j
  unfold insertAt
  split
  · exact ab
  · exact xy

theorem oneRound {x y : T} (forth : ∀ a, ∃ b, extend m x y a b)
    (back : ∀ b, ∃ a, extend m x y a b)
    (q : Sentence) (hq : q.depth ≤ 1) :
    q.read m (fun _ => x) ↔ q.read m (fun _ => y) := by
  induction q with
  | eq a b =>
    obtain ⟨_,R,h,xy,_⟩ := forth x
    exact ground h (fun _ => xy) (.eq a b) (by rw [Sentence.depth]; exact Nat.le_refl _)
  | both a b u v =>
    rw [Sentence.depth] at hq
    exact and_congr (u (by omega)) (v (by omega))
  | imp a b u v =>
    rw [Sentence.depth] at hq
    exact imp_congr (u (by omega)) (v (by omega))
  | neg a u => exact not_congr (u hq)
  | all i q _ =>
    rw [Sentence.depth] at hq
    rw [Sentence.read, Sentence.read]
    constructor
    · intro h b
      obtain ⟨a,e⟩ := back b
      exact (oneMove e i q (by omega)).mp (h a)
    · intro h a
      obtain ⟨b,e⟩ := forth a
      exact (oneMove e i q (by omega)).mpr (h b)
  | some i q _ =>
    rw [Sentence.depth] at hq
    rw [Sentence.read, Sentence.read]
    constructor
    · rintro ⟨a,h⟩
      obtain ⟨b,e⟩ := forth a
      exact ⟨b,(oneMove e i q (by omega)).mp h⟩
    · rintro ⟨b,h⟩
      obtain ⟨a,e⟩ := back b
      exact ⟨a,(oneMove e i q (by omega)).mpr h⟩
end Game

inductive Sym where | zero | b | c deriving DecidableEq
open Sym
def s : Op Sym
  | c, c => c
  | _, _ => zero

theorem semigroup : (∀ x y, s x y = s y x) ∧ (∀ x y z, s (s x y) z = s x (s y z)) := by
  constructor
  · intro x y
    cases x <;> cases y <;> rfl
  · intro x y z
    cases x <;> cases y <;> cases z <;> rfl

#print axioms oneRound
#print axioms semigroup
end RankLower

/-!
# Rank four when a right translation has finite image

This includes every finite magma. No bound on the image or the cap
occurs in the syntax. Two terminal choices use finite sets of profiles.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace RankFour
open H3.Alphabet H3.Oracle
universe u v
variable {A : Type u} [DecidableEq A] {T : Type v}
  {m : Op T} {s : Op A} {k : Nat} {p : List A → T}

/-- A forward step projects the column, with lifts in the equalizer. -/
def step (m : Op T) (x t z : T) : Prop :=
  (∀ u, m u z ≠ m t t) ∧
  (∀ u, ∃ d, m u z = m d t ∧ m d t = m d z) ∧
  (∀ u, InRow m x (m u t) ↔ InRow m x (m u z))

def ask (m : Op T) (x : T) : Prop :=
  ∀ t, RankFive.mark m (m t t) → ∃ z, step m x t z

theorem passes (P : presents k s m p) (hk : 2 ≤ k) (a : A) : ask m (p [a]) := by
  intro t h
  refine ⟨P.fill t, ?_, ?_, ?_⟩
  · intro u e
    have sat : P.fill (m t t) = m t t := by
      rw [← e, ← P.center.right u, P.fillTwice]
    apply RankFive.unmarked P hk _ _ _ h
    · intro r
      rw [P.center.left,sat]
    · intro r
      rw [P.center.right,sat]
  · intro u
    refine ⟨P.fill u, ?_, ?_⟩
    · rw [← P.center.left, ← P.center.right]
    · rw [← P.center.left,← P.center.left,← P.center.right,P.fillTwice]
  · intro u
    rw [← P.center.right]
    exact ⟨fun e => P.center.row e, fun e => P.rowDown e (fun j hj => (P.fillMem _ j).mpr hj)⟩

theorem atLetter (P : presents k s m p) (hk : 2 ≤ k) {x : T} (h : ask m x) (a : A) :
    ∃ z, step m x (p [a]) z :=
  h _ (by rw [P.one]; exact RankFive.marked P hk _)

def incl (m : Op T) (a b : T) : Prop := ∀ r, InCol m a (m r b)

theorem self (a : T) : incl m a a := fun r => ⟨r,rfl⟩

theorem incl.trans {a b c : T} (h : incl m a b) (g : incl m b c) : incl m a c := by
  intro r
  obtain ⟨d,t⟩ := g r
  rw [← t]
  exact h d

theorem incl.lift {a b v : T} (h : incl m a b) (g : InCol m b v) : InCol m a v := by
  obtain ⟨r,rfl⟩ := g
  exact h r

theorem step.incl {t x z : T} (h : step m x t z) : RankFour.incl m t z := by
  intro r
  obtain ⟨d,g,_⟩ := h.2.1 r
  exact ⟨d,g.symm⟩

theorem step.noBack {t x z : T} (h : step m x t z) : ¬RankFour.incl m z t := by
  intro g
  obtain ⟨u,hu⟩ := g t
  exact h.1 u hu

theorem small (P : presents k s m p) {a : A} {z w : T}
    (h : incl m (p [a]) z) (u : P.below w z) : incl m (p [a]) w :=
  fun r => P.colDown (h r) (P.belowProd r u)

theorem atom (P : presents k s m p) {a : A} {z : T} {i : A}
    (h : incl m (p [a]) z) (hi : 0 < P.atN z i) : incl m (p [a]) (p [i]) := by
  refine small P h ?_
  intro j hj
  rw [← P.singleBack hj]
  exact hi

theorem addOK (P : presents k s m p) {t v w : T} (h : incl m t v) (g : incl m t w) :
    incl m t (P.add v w) := by
  intro r
  obtain ⟨a,ha⟩ := h r
  obtain ⟨b,hb⟩ := g r
  exact ⟨P.add a b,by rw [P.distR,ha,hb,P.distL]⟩

theorem plusComm (P : presents k s m p) (v w : T) :
    P.add v w = P.add w v := by
  apply P.ext
  intro i
  rw [P.addN,P.addN,Nat.add_comm]

/-- Observation of row membership, with or without a context in a fixed column. -/
def obs (P : presents k s m p) (x t v w : T) : Prop :=
  ∀ r, P.below r x → (InRow m x (m r v) ↔ InRow m x (m r w)) ∧ ∀ b, InCol m t b →
      (InRow m x (P.add (m r v) b) ↔ InRow m x (P.add (m r w) b))

theorem obs.refl (P : presents k s m p) (x t v : T) : obs P x t v v :=
  fun _ _ => ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

theorem obs.symm {P : presents k s m p} {x t v w : T} (e : obs P x t v w) :
    obs P x t w v := fun r hr => ⟨(e r hr).1.symm,fun b h => ((e r hr).2 b h).symm⟩

theorem obs.trans {P : presents k s m p} {x t v w z : T}
    (e : obs P x t v w) (f : obs P x t w z) : obs P x t v z :=
  fun r hr => ⟨(e r hr).1.trans (f r hr).1,fun b h => ((e r hr).2 b h).trans ((f r hr).2 b h)⟩

theorem observed (P : presents k s m p) {x t u z : T}
    (h : step m x u z) (c : incl m u t) : obs P x t u z := by
  intro r _
  refine ⟨h.2.2 r,?_⟩
  intro b hb
  obtain ⟨a,ha⟩ := c.lift hb
  obtain ⟨d,e,g⟩ := h.2.1 r
  have one := h.2.2 (P.add r a)
  have two := h.2.2 (P.add d a)
  rw [P.distR,P.distR,ha] at one
  rw [P.distR,P.distR,ha,← g,← e] at two
  exact one.trans two.symm

theorem obs.more {P : presents k s m p} {x t v w u : T} (h : obs P x t v w)
    (hu : incl m t u) : obs P x t (P.add v u) (P.add w u) := by
  intro r hr
  rw [P.distL, P.distL]
  refine ⟨(h r hr).2 _ (hu r),?_⟩
  intro b hb
  obtain ⟨a,ha⟩ := hu r
  obtain ⟨c,hc⟩ := hb
  rw [P.assoc,P.assoc]
  exact (h r hr).2 _ ⟨P.add a c,by rw [P.distR,ha,hc]⟩

theorem obs.before {P : presents k s m p} {x t v w u : T} (h : obs P x t v w)
    (hu : incl m t u) : obs P x t (P.add u v) (P.add u w) := by
  rw [plusComm P u v,plusComm P u w]
  exact h.more hu

theorem obs.sum {P : presents k s m p} {x t v w u d : T} (h : obs P x t v w)
    (g : obs P x t u d) (hw : incl m t w) (hu : incl m t u) :
    obs P x t (P.add v u) (P.add w d) :=
  (h.more hu).trans (g.before hw)

/-- An observed replacement of a single letter in which b occurs. -/
def repl (P : presents k s m p) (x : T) (t a b : A) : Prop :=
  ∃ w, incl m (p [t]) w ∧ obs P x (p [t]) (p [a]) w ∧ 0 < P.atN w b

theorem repl.chain {P : presents k s m p} {x : T} {t a b c : A}
    (h : repl P x t a b) (g : repl P x t b c) : repl P x t a c := by
  obtain ⟨w,hw,e,hb⟩ := h
  obtain ⟨u,hu,f,hc⟩ := g
  rcases P.split hb with q|⟨v,hv⟩
  · rw [q] at e
    exact ⟨u,hu,e.trans f,hc⟩
  · rw [hv] at e hw
    have smallv := small P (w:=v) hw (fun i hi => (P.partMem _ _ i).mpr (.inr hi))
    exact ⟨P.add u v, addOK P hu smallv,e.trans (f.more smallv),
      (P.partMem _ _ c).mpr (.inl hc)⟩

/-- Replace every letter of z by a representative containing a.
Cap two is enough to keep two distinct occurrences. -/
theorem expand (P : presents k s m p) {x : T} {t a : A} (hk : 2 ≤ k) (z : T)
    (hz : incl m (p [t]) z) (h : ∀ b, 0 < P.atN z b → repl P x t b a) :
    ∃ w, incl m (p [t]) w ∧ obs P x (p [t]) z w ∧ 0 < P.atN w a ∧
          (¬letter p z → 2 ≤ P.atN w a) := by
  revert hz h
  refine P.casesAdd (fun y => incl m (p [t]) y →
    (∀ b, 0 < P.atN y b → repl P x t b a) →
    ∃ w, incl m (p [t]) w ∧ obs P x (p [t]) y w ∧ 0 < P.atN w a ∧
          (¬letter p y → 2 ≤ P.atN w a)) ?_ ?_ z
  · intro i _ f
    obtain ⟨w,hw,g,k'⟩ := f i (P.unitPos i)
    exact ⟨w,hw,g,k',fun big => (big ⟨i,rfl⟩).elim⟩
  · intro u v iu iv uv f
    have tu := small P (w:=u) uv (fun i hi => (P.partMem _ _ i).mpr (.inl hi))
    have tv := small P (w:=v) uv (fun i hi => (P.partMem _ _ i).mpr (.inr hi))
    obtain ⟨l,hl,gl,al,_⟩ := iu tu (fun i hi => f i ((P.partMem _ _ i).mpr (.inl hi)))
    obtain ⟨r,hr,gr,ar,_⟩ := iv tv (fun i hi => f i ((P.partMem _ _ i).mpr (.inr hi)))
    have twice : 2 ≤ P.atN (P.add l r) a := by rw [P.addN]; omega
    exact ⟨P.add l r,addOK P hl hr,gl.sum gr hl tv,by omega,fun _ => twice⟩

theorem repeated (P : presents k s m p) {x t v w : T} (e : obs P x t v (P.add v w))
    (ok : incl m t w) (n : Nat) : obs P x t v (P.add v (P.copies n w)) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    change obs P x t v (P.add v (P.add (P.copies n w) w))
    rw [← P.assoc]
    exact e.trans (ih.more ok)

theorem idempotent (P : presents k s m p) {x : T} {t a : A} {w : T}
    (hw : incl m (p [t]) w) (e : obs P x (p [t]) (p [a]) w)
    (n : 2 ≤ P.atN w a) : obs P x (p [t]) (p [a]) (P.add (p [a]) (p [a])) := by
  have unit := P.atSingle a a
  rw [if_pos rfl] at unit
  rcases P.split (a:=a) (x:=w) (by omega) with q|⟨v,hv⟩
  · rw [q] at n
    omega
  rw [hv] at hw e n
  rw [P.addN] at n
  have pos : 0 < P.atN v a := by omega
  have iv := small P (w:=v) hw (fun i hi => (P.partMem _ _ i).mpr (.inr hi))
  have ia := atom P iv pos
  have g : obs P x (p [t]) (p [a]) (P.add (p [a]) (P.fill v)) := repeated P e iv k
  have h : P.add (p [a]) (P.fill v) = P.fill v := by
    apply P.toFull _ (P.fillTwice _)
    intro j hj
    rw [← P.singleBack hj]
    exact (P.fillMem v a).mpr pos
  rw [h] at g
  have l := g.before ia
  rw [h] at l
  exact g.trans l.symm

theorem closed (P : presents k s m p) {x : T} {t a : A}
    (ok : incl m (p [t]) (p [a]))
    (h : obs P x (p [t]) (p [a]) (P.add (p [a]) (p [a]))) : rich P x a := by
  have f := repeated P h ok k
  have q : P.add (p [a]) (P.fill (p [a])) = P.fill (p [a]) :=
    P.toFull (fun i hi => (P.fillMem _ i).mpr hi) (P.fillTwice _)
  change obs P x (p [t]) (p [a]) (P.add (p [a]) (P.fill (p [a]))) at f
  rw [q] at f
  intro u v row hu e
  obtain ⟨l,r,gl,gr,eq,hl⟩ := twins P a hu e
  have hr : P.below r x := fun i hi => hl _ ((eq i).mpr hi)
  have one := (f l hl).1
  have two := (f r hr).1
  rw [← P.center.right,gl] at one
  rw [← P.center.right,gr,P.fillEq e] at two
  exact two.mpr (one.mp row)

/-- A finite list of tuples with given coordinate positions and value set. -/
def tables {I : Type u} {D : Type v} (values : List D) : List I → List (List D)
  | [] => [[]]
  | _::rest => values.flatMap fun d => (tables values rest).map (d :: ·)

theorem covered {I : Type u} {D : Type v} (f : I → D) (L : List I) (values : List D)
    (ok : ∀ i, i ∈ L → f i ∈ values) : L.map f ∈ tables values L := by
  induction L with
  | nil => simp [tables]
  | cons i l ih =>
    apply List.mem_flatMap.mpr
    exact ⟨f i,ok i (List.mem_cons_self ..),
      List.mem_map.mpr ⟨l.map f, ih (fun j hj => ok j (List.mem_cons_of_mem i hj)),rfl⟩⟩

theorem mapAgrees {I : Type u} {D : Type v} {f g : I → D} {L : List I}
    (h : L.map f = L.map g) (i : I) (hi : i ∈ L) : f i = g i := by
  induction L with
  | nil => simp at hi
  | cons j l ih =>
    simp only [List.map_cons,List.cons.injEq] at h
    rcases List.mem_cons.mp hi with v|v
    · subst i
      exact h.1
    · exact ih h.2 v

omit [DecidableEq A] in
theorem byCode {D : Type v} (V : A → Prop) (initial : ∃ i, V i) (R : A → A → Prop)
    (trans : ∀ i j l, V i → V j → V l → R i j → R j l → R i l)
    (f : A → D) (L : List D) (all : ∀ i, V i → f i ∈ L)
    (same : ∀ i j, V i → V j → f i = f j → R i j) :
    ∃ i, V i ∧ ∀ j, V j → R i j → R j i := by
  classical
  obtain ⟨a,ha⟩ := initial
  let V' := fun d => ∃ i, V i ∧ f i = d
  let pick := fun d => if h : V' d then Classical.choose h else a
  have take (d) (h : V' d) : V (pick d) ∧ f (pick d) = d := by
    unfold pick
    rw [dif_pos h]
    exact Classical.choose_spec h
  have live (i) (h : V i) : V' (f i) := ⟨i,h,rfl⟩
  have select (K : List D) (b : A) (hb : V b) :
      ∃ c, V c ∧ R b c ∧ ∀ j, j ∈ K → V' j → R c (pick j) → R (pick j) c := by
    induction K generalizing b with
    | nil => exact ⟨b,hb,same b b hb hb rfl,fun j hj => by simp at hj⟩
    | cons d K ih =>
      obtain ⟨c,hc,bc,rest⟩ := ih b hb
      by_cases g : V' d ∧ R c (pick d)
      · have vd := (take d g.1).1
        obtain ⟨w,hw,dw,t⟩ := ih (pick d) vd
        refine ⟨w,hw,trans b _ w hb vd hw (trans b c _ hb hc vd bc g.2) dw, ?_⟩
        intro j hj hv e
        rcases List.mem_cons.mp hj with f|f
        · subst j
          exact dw
        · exact t j f hv e
      · refine ⟨c,hc,bc,?_⟩
        intro j hj hv e
        rcases List.mem_cons.mp hj with f|f
        · subst j
          exact (g ⟨hv,e⟩).elim
        · exact rest j f hv e
  obtain ⟨i,hi,_,t⟩ := select L a ha
  refine ⟨i,hi,?_⟩
  intro j hj e
  obtain ⟨v,g⟩ := take (f j) (live j hj)
  have js := same j _ hj v g.symm
  exact trans j _ i hj v hi js (t (f j) (all j hj) (live j hj)
    (trans i j _ hi hj v e js))

def finiteColumn (s : Op A) : Prop := ∃ j, ∃ L : List A, ∀ i, s i j ∈ L

theorem outputs (P : presents k s m p) (i a : A) :
    InCol m (p [a]) (p [i]) ↔ ∃ r, s r a = i := by
  constructor
  · rintro ⟨v,h⟩
    have hit := P.unitPos i
    rw [← h] at hit
    obtain ⟨r,_,g⟩ := (P.inRight v a i).mp hit
    exact ⟨r,g⟩
  · rintro ⟨r,rfl⟩
    exact ⟨_,P.one _ _⟩

theorem narrow (P : presents k s m p) {L : List A} {b a : A}
    (bound : ∀ i, s i b ∈ L) (le : incl m (p [b]) (p [a])) (i : A) : s i a ∈ L := by
  have w := le (p [i])
  rw [P.one] at w
  obtain ⟨r,hr⟩ := (outputs P _ _).mp w
  rw [← hr]
  exact bound r

theorem minColumn (P : presents k s m p) (fin : finiteColumn s) :
    ∃ t, (∃ L : List A, ∀ i, s i t ∈ L) ∧
      ∀ a, incl m (p [t]) (p [a]) → incl m (p [a]) (p [t]) := by
  classical
  obtain ⟨b,L,bound⟩ := fin
  let V := fun a => incl m (p [b]) (p [a])
  let f := fun a (i : A) => decide (InCol m (p [a]) (p [i]))
  have code (a) (_ : V a) : L.map (f a) ∈ tables [false,true] L :=
    covered _ _ _ (fun i _ => by cases (f a i) <;> simp)
  have same (i j : A) (_ : V i) (hj : V j) (e : L.map (f i) = L.map (f j)) :
      incl m (p [i]) (p [j]) := by
    intro r
    apply P.colAll
    intro l hl
    obtain ⟨q,_,rfl⟩ := (P.inRight r j l).mp hl
    have w := mapAgrees e _ (narrow P bound hj q)
    have g : f j (s q j) = true := by
      unfold f
      exact decide_eq_true ((outputs P _ _).mpr ⟨q,rfl⟩)
    rw [← w] at g
    exact (outputs P _ _).mp (of_decide_eq_true g)
  obtain ⟨t,ht,minimal⟩ := byCode V ⟨b,self _⟩ (fun i j => incl m (p [i]) (p [j]))
    (fun _ _ _ _ _ _ g h => g.trans h) (fun a => L.map (f a)) _ code same
  exact ⟨t,⟨L,narrow P bound ht⟩,fun j h => minimal j (incl.trans ht h) h⟩

theorem congruent (P : presents k s m p) {x : T} {a b : A}
    (h : (P.rep x).map (fun i => s i a) = (P.rep x).map (fun i => s i b))
    (r : T) (hr : P.below r x) : m r (p [a]) = m r (p [b]) := by
  revert hr
  refine P.casesAdd (fun u => P.below u x → m u (p [a]) = m u (p [b])) ?_ ?_ r
  · intro i hi
    have g := mapAgrees h i (List.count_pos_iff.mp (hi i (P.unitPos i)))
    rw [P.one,P.one,g]
  · intro u v h₁ h₂ uv
    rw [P.distR,P.distR,h₁ (fun i hi => uv i ((P.partMem _ _ i).mpr (.inl hi))),
      h₂ (fun i hi => uv i ((P.partMem _ _ i).mpr (.inr hi)))]

theorem columnRich (P : presents k s m p) (hk : 2 ≤ k) (fin : finiteColumn s)
    {x : T} (h : ask m x) : ∃ i, rich P x i := by
  obtain ⟨t,⟨L,bound⟩,minCol⟩ := minColumn P fin
  let V := fun b => incl m (p [t]) (p [b])
  let code := fun a => (P.rep x).map (fun i => s i a)
  have covers (a) (ha : V a) : code a ∈ tables L (P.rep x) :=
    covered _ _ _ (fun i _ => narrow P bound ha i)
  have same (a b) (_ : V a) (hb : V b) (e : code a = code b) : repl P x t a b := by
    refine ⟨p [b],hb,?_,P.unitPos _⟩
    intro r hr
    rw [congruent P e r hr]
    exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩
  obtain ⟨a,ha,minRepl⟩ := byCode V ⟨t,self _⟩ (repl P x t)
    (fun _ _ _ _ _ _ f g => f.chain g) code _ covers same
  change incl m (p [t]) (p [a]) at ha
  obtain ⟨z,hz⟩ := atLetter P hk h a
  have iz := ha.trans hz.incl
  have back := minCol a ha
  have big : ¬letter p z := by
    rintro ⟨b,he⟩
    apply hz.noBack
    rw [← he] at iz ⊢
    exact (minCol b iz).trans ha
  have eq := observed P hz back
  have ret (b : A) (hb : 0 < P.atN z b) : repl P x t b a :=
    minRepl b (atom P iz hb) ⟨z,iz,eq,hb⟩
  obtain ⟨w,hw,ew,_,two⟩ := expand P hk z iz ret
  exact ⟨a,closed P ha (idempotent P hw (eq.trans ew) (two big))⟩

theorem criterion (P : presents k s m p) (hk : 2 ≤ k) (fin : finiteColumn s)
    (x : T) : ask m x ↔ letter p x := by
  refine ⟨fun h => RankFive.only P hk (columnRich P hk fin h),?_⟩
  rintro ⟨a,rfl⟩
  exact passes P hk a

/-- A guard on t*t uses depth three, independently of the choice of z.
The other branch has one existential and depth two below it. -/
def guard : Sentence :=
  let t := Term.var 1
  let q := Term.mul t t
  let h := Term.var 2
  let y := Term.var 3
  let d := Term.var 4
  let path := Sentence.all 4 (.both
    (.imp (.eq (.mul d q) (.mul d h)) (.eq (.mul d y) (.mul d q)))
    (.imp (.eq (.mul q d) (.mul h d)) (.eq (.mul y d) (.mul q d))))
  let qh := Term.mul q h
  let qq := Term.mul q q
  let qy := Term.mul q y
  let first := Sentence.eq qy qq
  let last := Sentence.eq qy qh
  let early := Sentence.imp first (.all 4 (.eq (.mul d y) (.mul d q)))
  let late := Sentence.imp last (.all 4 (.eq (.mul d y) (.mul d h)))
  let sq := Sentence.imp (.eq (.mul y y) qy) (.neg (.both (.neg first) (.neg last)))
  .some 2 (.both (.neg (.eq qq qh)) (.both (.eq (.mul h q) qh) (.both (.eq (.mul h h) qh)
    (.all 3 (.imp path (.both early (.both late sq)))))))

def formula : Sentence :=
  let x := Term.var 0
  let t := Term.var 1
  let z := Term.var 2
  let r := Term.var 3
  let d := Term.var 4
  let outside := Sentence.all 3 (.neg (.eq (.mul r z) (.mul t t)))
  let lift := Sentence.all 3 (.some 4 (.both (.eq (.mul r z) (.mul d t))
    (.eq (.mul d t) (.mul d z))))
  let before := Sentence.some 4 (.eq (.mul x d) (.mul r t))
  let after := Sentence.some 4 (.eq (.mul x d) (.mul r z))
  let rows := Sentence.all 3 (.both (.imp before after) (.imp after before))
  .all 1 (.imp guard (.some 2 (.both outside (.both lift rows))))

theorem rank : formula.depth = 4 := by rfl

theorem scope : formula.scope [0] = true ∧ formula.scope [] = false := ⟨rfl,rfl⟩

theorem parse (op : Op T) (env : Nat → T) :
    formula.read op env ↔ ask op (env 0) := by
  change (∀ t, RankFive.mark op (op t t) → ∃ z,
      (∀ u, op u z ≠ op t t) ∧
      (∀ u, ∃ d, op u z = op d t ∧ op d t = op d z) ∧
      (∀ u, (InRow op (env 0) (op u t) → InRow op (env 0) (op u z)) ∧
            (InRow op (env 0) (op u z) → InRow op (env 0) (op u t)))) ↔ _
  unfold ask step
  simp only [← iff_iff_implies_and_implies]

theorem recognizeWithColumn (P : presents k s m p) (hk : 2 ≤ k) (fin : finiteColumn s)
    (env : Nat → T) : formula.read m env ↔ letter p (env 0) :=
  (parse _ _).trans (criterion P hk fin _)

theorem recognize (P : presents k s m p) (hk : 2 ≤ k) (L : List A)
    (all : ∀ i, i ∈ L) (env : Nat → T) :
    formula.read m env ↔ letter p (env 0) := by
  obtain ⟨a,_⟩ := P.pos (env 0)
  exact recognizeWithColumn P hk ⟨a,L,fun i => all (s i a)⟩ env

theorem recognition :
    ∃ φ : Sentence, φ.depth = 4 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
      ∀ (k : Nat), 2 ≤ k →
        ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
          (∃ L : List S, ∀ i, i ∈ L) →
          ∀ env : Nat → Carrier S k,
            (φ.read (multiply s a k) env ↔
             ∃ i, (env 0).val i = 1 ∧ ∀ j, j ≠ i → (env 0).val j = 0) := by
  refine ⟨formula,rank,scope.1,scope.2,?_⟩
  rintro k hk S inst s a ⟨L,all⟩ env
  have hp : 0 < k := by omega
  have P := make s a hp
  have eq (x : Carrier S k) : P.atN x = x.val := by
    obtain ⟨w,hw,rfl⟩ := P.2.1 x
    rw [enc a k _ hw]
    exact funext (P.eval hw)
  rw [recognize P hk L all,numbers P,eq]

/-- Every right translation whose image is contained in the chosen
image is injective. Global right cancellation suffices. -/
def injectiveBelow (s : Op A) : Prop :=
  ∃ t, ∀ a, (∀ i, ∃ j, s j t = s i a) → ∀ i j, s i a = s j a → i=j

theorem countEmb (a : A) (H : ∀ i j, s i a = s j a → i=j) (i : A) (l : List A) :
    (l.map (fun b => s b a)).count (s i a) = l.count i := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    by_cases e : b=i
    · subst b
      simp
    · have d : s b a ≠ s i a := fun h => e (H b i h)
      simp [e, d, Ne.symm e, Ne.symm d]

theorem reindex (P : presents k s m p) (a : A) (H : ∀ i j, s i a = s j a → i=j) (X : T) (i : A) :
    P.atN (m X (p [a])) (s i a) = P.atN X i := by
  rw [P.rightN, pairAtom, countEmb a H]
  exact Nat.min_eq_right (P.bound X i)

theorem preservesSize (P : presents k s m p) (a : A) (H : ∀ i j, s i a = s j a → i=j) (X : T) :
    P.wt (m X (p [a])) = P.wt X := by
  have g (j : A) : ((P.rep X).map fun b => s b a).count j =
      (P.rep (m X (p [a]))).count j := by
    by_cases hj : j ∈ (P.rep X).map fun b => s b a
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
      rw [countEmb a H]
      exact (reindex P a H X b).symm
    · have z := List.count_eq_zero_of_not_mem hj
      change _ = P.atN _ _
      rw [P.rightN, pairAtom, z, Nat.min_zero]
  have b := lengthMono (fun j => Nat.le_of_eq (g j))
  rw [List.length_map] at b
  exact Nat.le_antisymm (P.small X a) b

theorem injectiveRich (P : presents k s m p) (hk : 2 ≤ k)
    (inj : injectiveBelow s) {x : T} (h : ask m x) : ∃ i, rich P x i := by
  obtain ⟨t,ht⟩ := inj
  obtain ⟨z,st⟩ := atLetter P hk h t
  have right (a : A) (ha : 0 < P.atN z a) : ∀ i j, s i a = s j a → i=j := by
    have g := atom P st.incl ha
    apply ht a
    intro i
    have m0 := g (p [i])
    rw [P.one] at m0
    exact (outputs P _ _).mp m0
  have big : ¬letter p z := by
    rintro ⟨a,ha⟩
    have good := right a (by rw [← ha]; exact P.unitPos a)
    obtain ⟨d,e,g⟩ := st.2.1 (p [t])
    rw [← ha] at e g
    have iden : p [t] = d := by
      apply P.ext
      intro i
      rw [← reindex P a good (p [t]) i,e,g,reindex P a good]
    apply st.1 (p [t])
    rw [← ha,e,← iden]
  have sat (r : T) : P.fill (m r z) = m r z := by
    obtain ⟨d,e,g⟩ := st.2.1 r
    apply many P big (g.symm.trans e.symm)
    intro a ha
    apply P.weightEq
    · intro i
      rw [e,g]
      exact under P d ha _
    · rw [e]
      exact Nat.le_trans (P.small d t) (Nat.le_of_eq (preservesSize P a (right _ ha) d).symm)
  refine ⟨t,?_⟩
  intro u v row hu e
  obtain ⟨l,r,gl,gr,eq,_⟩ := twins P t hu e
  have same : m l z = m r z := by
    rw [← sat l,← sat r,P.center.left,P.center.left,P.fillEq eq]
  have left := st.2.2 l
  have last := st.2.2 r
  rw [gl,same] at left
  rw [gr] at last
  exact last.mpr (left.mp row)

theorem recognizeWithInjection (P : presents k s m p) (hk : 2 ≤ k)
    (inj : injectiveBelow s) (env : Nat → T) :
    formula.read m env ↔ letter p (env 0) := by
  rw [parse]
  refine ⟨fun h => RankFive.only P hk (injectiveRich P hk inj h),?_⟩
  rintro ⟨a,ha⟩
  rw [← ha]
  exact passes P hk a

#print axioms injectiveRich
#print axioms recognizeWithInjection

#print axioms passes
#print axioms byCode
#print axioms minColumn
#print axioms observed
#print axioms expand
#print axioms idempotent
#print axioms closed
#print axioms columnRich
#print axioms recognizeWithColumn
#print axioms criterion
#print axioms rank
#print axioms scope
#print axioms parse
#print axioms recognize
#print axioms recognition
end RankFour

/-! Rank four under a condition on either side. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace BothSides
open H3.Alphabet H3.Oracle RankFour
universe u v
variable {A : Type u} [DecidableEq A] {T : Type v}
  {m : Op T} {s : Op A} {k : Nat} {p : List A → T}

def rev (op : Op A) : Op A := fun x y => op y x

theorem opposite (P : presents k s m p) : presents k (rev s) (rev m) p := by
  refine ⟨P.1,P.2.1,P.2.2.1,?_⟩
  intro l r hl hr
  change m (p r) (p l) = p (pairs (rev s) l r)
  have point (i : A) : m (p r) (p [i]) = p (pairs (rev s) [i] r) := by
    rw [P.mix hr (by simp),pairAtom,atomPair]
    rfl
  induction l with
  | nil => exact (hl rfl).elim
  | cons a l ih =>
    by_cases h : l=[]
    · subst l
      exact point a
    · have ha : [a] ≠ [] := by simp
      change m (p r) (p ([a]++l)) = p (pairs (rev s) ([a]++l) r)
      rw [← P.join ha h,P.distL,point,ih h,pairLeft,P.join (pairNe _ ha hr) (pairNe _ h hr)]

def turn : Term → Term
  | .var i => .var i
  | .mul a b => .mul (turn b) (turn a)

def mirror : Sentence → Sentence
  | .eq a b => .eq (turn a) (turn b)
  | .both l r => .both (mirror l) (mirror r)
  | .imp l r => .imp (mirror l) (mirror r)
  | .neg a => .neg (mirror a)
  | .some i a => .some i (mirror a)
  | .all i a => .all i (mirror a)

theorem termRev (op : Op T) (env : Nat → T) (t : Term) :
    (turn t).value op env = t.value (rev op) env := by
  induction t with
  | var i => rfl
  | mul l r a b => rw [turn,Term.value,a,b]; rfl

theorem interpretation (op : Op T) (env : Nat → T) (q : Sentence) :
    (mirror q).read op env ↔ q.read (rev op) env := by
  induction q generalizing env with
  | eq a b => simp only [mirror,Sentence.read,termRev]
  | both a b h g => exact and_congr (h env) (g env)
  | imp a b h g => exact imp_congr (h env) (g env)
  | neg a h => exact not_congr (h env)
  | all i a h => exact forall_congr' (fun x => h (insertAt env i x))
  | some i a h => exact exists_congr (fun x => h (insertAt env i x))

def test : Sentence := .both RankFour.formula (mirror RankFour.formula)

theorem rankAndScope :
    test.depth = 4 ∧ test.scope [0] = true ∧ test.scope [] = false :=
  ⟨rfl,rfl,rfl⟩

theorem parse (op : Op T) (env : Nat → T) :
    test.read op env ↔ ask op (env 0) ∧ ask (rev op) (env 0) := by
  exact and_congr (RankFour.parse _ _) ((interpretation _ _ _).trans (RankFour.parse _ _))

def good (s : Op A) : Prop :=
  finiteColumn s ∨ injectiveBelow s ∨ finiteColumn (rev s) ∨ injectiveBelow (rev s)

theorem recognizes (P : presents k s m p) (hk : 2 ≤ k) (h : good s) (env : Nat → T) :
    test.read m env ↔ letter p (env 0) := by
  rw [parse]
  constructor
  · intro f
    rcases h with u | u | u | u
    · exact (criterion P hk u _).mp f.1
    · exact RankFive.only P hk (injectiveRich P hk u f.1)
    · exact (criterion (opposite P) hk u _).mp f.2
    · exact RankFive.only (opposite P) hk (injectiveRich (opposite P) hk u f.2)
  · rintro ⟨a,ha⟩
    rw [← ha]
    exact ⟨RankFour.passes P hk _,RankFour.passes (opposite P) hk _⟩

theorem recognition :
    ∃ φ : Sentence, φ.depth = 4 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
      ∀ (k : Nat), 2 ≤ k →
        ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
          good s → ∀ env : Nat → Carrier S k,
            (φ.read (multiply s a k) env ↔
             ∃ i, (env 0).val i = 1 ∧ ∀ j, j ≠ i → (env 0).val j = 0) := by
  refine ⟨test,rankAndScope.1,rankAndScope.2.1,rankAndScope.2.2,?_⟩
  intro k hk S inst s a h env
  have hp : 0 < k := by omega
  have P := make s a hp
  have eq (x : Carrier S k) : P.atN x = x.val := by
    obtain ⟨w,hw,rfl⟩ := P.2.1 x
    rw [enc a k _ hw]
    exact funext (P.eval hw)
  rw [recognizes P hk h,numbers P,eq]

#print axioms opposite
#print axioms rankAndScope
#print axioms interpretation
#print axioms parse
#print axioms recognizes
#print axioms recognition
end BothSides

/-! A separate rank-four test for a right identity.
The element witnessing the identity does not occur in the formula. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace OneSide
open H3.Alphabet H3.Oracle
universe u v
variable {A : Type u} [DecidableEq A] {T : Type v}
  {m : Op T} {s : Op A} {k : Nat} {p : List A → T}

def hasUnit (m : Op T) : Prop := ∃ e, ∀ a, m a e=a

def action (m : Op T) (x : T) : Prop :=
  ∃ f, ¬RankFive.mark m f ∧ m f f=f ∧
    (∀ a b, m (m a b) f = m a (m b f)) ∧
    (∀ u, InRow m x u ↔ InRow m x (m u f))

theorem liftUnit (P : presents k s m p) (h : hasUnit s) : hasUnit m := by
  obtain ⟨e,he⟩ := h
  refine ⟨p [e],?_⟩
  refine P.casesAdd (fun v => m v (p [e])=v) ?_ ?_
  · intro i
    rw [P.one,he]
  · intro x y u v
    rw [P.distR,u,v]

theorem passes (P : presents k s m p) (hk : 2 ≤ k) (a : A) (h : hasUnit m) :
    action m (p [a]) := by
  obtain ⟨e,he⟩ := h
  have fe (t) : m t (P.fill e) = P.fill t := by rw [← P.center.right,he]
  refine ⟨P.fill e,RankFive.unmarked P hk _ ?_ ?_,?_,?_,?_⟩
  · intro r
    rw [← P.center.left,P.fillTwice]
  · intro r
    rw [fe,P.fillTwice]
  · rw [fe,P.fillTwice]
  · intro u v
    rw [fe,fe,P.center.right]
  · intro u
    rw [fe]
    exact ⟨fun w => P.center.row w,fun w => P.rowDown w (fun j hj => (P.fillMem _ j).mpr hj)⟩

theorem saturated (P : presents k s m p) (hk : 2 ≤ k) (f : T)
    (big : ¬letter p f) (idp : m f f = f)
    (op : ∀ a b, m (m a b) f = m a (m b f)) :
    ∃ a, P.fill (m (p [a]) f) = m (p [a]) f := by
  let Q := BothSides.opposite P
  obtain ⟨a,ha,low⟩ := leastValue (fun i => P.wt (m (p [i]) f)) (fun i => 0<P.atN f i) (P.pos f)
  have atA : m (m (p [a]) f) f = m (p [a]) f := by rw [op,idp]
  refine ⟨a,?_⟩
  have notOne : ¬letter p (m (p [a]) f) :=
    fun h => big ((P.singleProd hk _ _).mp h).2
  have flip (v) : P.fill v = Q.fill v := by
    apply P.ext
    intro i
    rw [P.filled]
    exact (Q.filled v i).symm
  rw [flip]
  apply many Q (d:=f) notOne atA
  intro b hb
  have inside : 0<P.atN f b := by
    have occ := (P.inLeft a f b).mp hb
    obtain ⟨c,hc,e⟩ := occ
    have hit := (P.inProd f f b).mpr ⟨a,ha,c,hc,e⟩
    rwa [idp] at hit
  apply P.weightEq _ (low b inside)
  intro i
  have g : P.atN (m (p [b]) f) i ≤ P.atN (m (m (p [a]) f) f) i := under Q f hb i
  rwa [atA] at g

theorem only (P : presents k s m p) (hk : 2 ≤ k) {x : T} (h : action m x) :
    letter p x := by
  obtain ⟨f,neg,idp,op,rows⟩ := h
  have big : ¬letter p f := by
    rintro ⟨a,rfl⟩
    exact neg (RankFive.marked P hk _)
  obtain ⟨a,satA⟩ := saturated P hk f big idp op
  apply RankFive.only P hk
  refine ⟨a,?_⟩
  intro y z hy down eq
  obtain ⟨l,r,gl,gr,same,_⟩ := twins P a down eq
  have sameF : m l (m (p [a]) f) = m r (m (p [a]) f) := by
    calc
      _ = m l (P.fill (m (p [a]) f)) := by rw [satA]
      _ = m r (P.fill (m (p [a]) f)) := by
        rw [← P.center.right,← P.center.right,P.center.left,P.center.left,P.fillEq same]
      _ = _ := by rw [satA]
  apply (rows z).mpr
  rw [← gr,op,← sameF,← op,gl]
  exact (rows y).mp hy

def unitSyntax : Sentence :=
  .some 1 (.all 2 (.eq (.mul (.var 2) (.var 1)) (.var 2)))

def syntaxR : Sentence :=
  let x := Term.var 0
  let f := Term.var 2
  let u := Term.var 3
  let b := Term.var 4
  let nucleus := Sentence.all 3 (.all 4
    (.eq (.mul (.mul u b) f) (.mul u (.mul b f))))
  let first := Sentence.some 4 (.eq (.mul x b) u)
  let last := Sentence.some 4 (.eq (.mul x b) (.mul u f))
  let rows := Sentence.all 3 (.both (.imp first last) (.imp last first))
  .some 2 (.both (.neg RankFive.markSyntax) (.both (.eq (.mul f f) f) (.both nucleus rows)))

theorem parse (op : Op T) (env : Nat → T) :
    syntaxR.read op env ↔ action op (env 0) := by
  unfold action
  simp only [iff_iff_implies_and_implies]
  exact ⟨fun h => h,fun h => h⟩

def guarded : Sentence := .imp unitSyntax syntaxR

theorem sound (P : presents k s m p) (hk : 2 ≤ k) (env : Nat → T) :
    guarded.read m env ↔ (hasUnit m → letter p (env 0)) := by
  change (hasUnit m → syntaxR.read m env) ↔ _
  rw [parse]
  constructor
  · exact fun g h => only P hk (g h)
  · intro g h
    obtain ⟨i,hi⟩ := g h
    rw [← hi]
    exact passes P hk i h

def test : Sentence :=
  .both BothSides.test (.both guarded (BothSides.mirror guarded))

theorem four : test.depth = 4 ∧ test.scope [0] = true ∧ test.scope [] = false :=
  ⟨rfl,rfl,rfl⟩

theorem recognize (P : presents k s m p) (hk : 2 ≤ k)
    (h : BothSides.good s ∨ hasUnit s ∨ hasUnit (BothSides.rev s)) (env : Nat → T) :
    test.read m env ↔ letter p (env 0) := by
  have Q := BothSides.opposite P
  change (BothSides.test.read m env ∧ guarded.read m env ∧
    (BothSides.mirror guarded).read m env) ↔ _
  rw [BothSides.interpretation,sound P hk,sound Q hk]
  constructor
  · rintro ⟨g,r,l⟩
    rcases h with a|a|a
    · exact (BothSides.recognizes P hk a env).mp g
    · exact r (liftUnit P a)
    · exact l (liftUnit Q a)
  · intro single
    refine ⟨(BothSides.parse _ _).mpr ?_,fun _ => single,fun _ => single⟩
    obtain ⟨i,hi⟩ := single
    rw [← hi]
    exact ⟨RankFour.passes P hk i,RankFour.passes Q hk i⟩

theorem recognition :
    ∃ φ : Sentence, φ.depth = 4 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
      ∀ (k : Nat), 2 ≤ k →
        ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
          (BothSides.good s ∨ hasUnit s ∨ hasUnit (BothSides.rev s)) →
          ∀ env : Nat → Carrier S k,
            (φ.read (multiply s a k) env ↔
             ∃ i, (env 0).val i = 1 ∧ ∀ j, j ≠ i → (env 0).val j = 0) := by
  refine ⟨test,four.1,four.2.1,four.2.2,?_⟩
  intro k hk S inst s a h env
  have hp : 0 < k := by omega
  have P := make s a hp
  have eq (x : Carrier S k) : P.atN x = x.val := by
    obtain ⟨w,hw,rfl⟩ := P.2.1 x
    rw [enc a k _ hw]
    exact funext (P.eval hw)
  rw [recognize P hk h,numbers P,eq]

#print axioms parse
#print axioms sound
#print axioms four
#print axioms recognize
#print axioms recognition
#print axioms liftUnit
#print axioms passes
#print axioms saturated
#print axioms only
end OneSide

/-!
# Sharp rank two on a class of magmas

Start with a magma with a right identity and a zero whose only square
root is itself. Adjoin one new
element b. Any product involving b is the old zero a. The formula uses
none of a,b,e as a parameter. The old magma may be infinite.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace RankPair
open H3.Alphabet H3.Oracle
universe u v

structure Laws {A : Type u} (s : Op A) (a b e : A) : Prop where
  ne : a ≠ b
  leftA : ∀ i, s a i = a
  rightA : ∀ i, s i a = a
  leftB : ∀ i, s b i = a
  rightB : ∀ i, s i b = a
  miss : ∀ i j, s i j ≠ b
  roots : ∀ i, s i i = a → i = a ∨ i = b
  right : ∀ i, i ≠ b → s i e = i

variable {A : Type u} [DecidableEq A] {T : Type v}
  {m : Op T} {s : Op A} {a b e : A} {p : List A → T} {k : Nat}

def picks (m : Op T) (y : T) : Prop :=
  m y y ≠ y ∧ ∀ z, m y z = m (m y y) z ∧
      (m z z = m y y → ¬(z ≠ y ∧ z ≠ m y y))

def test : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let z := Term.var 2
  let yy := Term.mul y y
  .some 1 (.both (.eq (.mul x y) yy)
    (.both (.neg (.eq yy y)) (.all 2 (.both (.eq (.mul y z) (.mul yy z))
      (.imp (.eq (.mul z z) yy) (.neg (.both (.neg (.eq z y)) (.neg (.eq z yy)))))))))

theorem rankAndScope : test.depth = 2 ∧ test.scope [0] = true ∧ test.scope [] = false :=
  ⟨rfl,rfl,rfl⟩

theorem read (m : Op T) (env : Nat → T) :
    test.read m env ↔ ∃ y, m (env 0) y = m y y ∧ picks m y := Iff.rfl

theorem sameLetter (P : presents k s m p) (G : Laws s a b e) (z : T) :
    m (p [b]) z = m (p [a]) z ∧ m z (p [b]) = m z (p [a]) := by
  refine P.casesAdd (fun t => m (p [b]) t = m (p [a]) t ∧ m t (p [b]) = m t (p [a])) ?_ ?_ z
  · intro i
    rw [P.one,P.one,P.one,P.one,G.leftA,G.rightA,G.leftB,G.rightB]
    exact ⟨rfl,rfl⟩
  · intro x y h g
    rw [P.distL,P.distL,P.distR,P.distR,h.1,h.2,g.1,g.2]
    exact ⟨rfl,rfl⟩

theorem noB (P : presents k s m p) (G : Laws s a b e) (x y : T) :
    P.atN (m x y) b = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨i,_,j,_,u⟩ := (P.inProd _ _ _).mp h
  exact G.miss i j u

theorem old (P : presents k s m p) (G : Laws s a b e) {y : T}
    (h : P.atN y b = 0) : m y (p [e]) = y := by
  revert h
  refine P.casesAdd (fun t => P.atN t b = 0 → m t (p [e]) = t) ?_ ?_ y
  · intro i h
    have ne : i ≠ b := by
      intro t
      subst i
      have := P.unitPos b
      omega
    rw [P.one,G.right i ne]
  · intro x y u v h
    rw [P.addN] at h
    have := P.1
    rw [P.distR,u (by omega),v (by omega)]

theorem key (P : presents k s m p) (G : Laws s a b e) {y : T}
    (h : picks m y) : m y (p [e]) = m y y :=
  (h.2 (p [e])).1.trans (old P G (noB P G _ _))

theorem hitsB (P : presents k s m p) (G : Laws s a b e) {y : T}
    (h : picks m y) : 0 < P.atN y b := by
  by_cases g : 0 < P.atN y b
  · exact g
  · exact (h.1 ((key P G h).symm.trans (old P G (Nat.eq_zero_of_not_pos g)))).elim

theorem doubled (P : presents k s m p) (G : Laws s a b e) {y u : T}
    (f : y = P.add (p [b]) u) :
    ∃ w, m y y = P.add (p [a]) (P.add (p [a]) w) := by
  obtain ⟨i,hi⟩ := P.pos u
  have hit := (P.inLeft b u a).mpr ⟨i,hi,G.leftB i⟩
  have exp : m y y = P.add (p [a]) (P.add (m (p [b]) u) (m u y)) := by
    calc
      m y y = P.add (m (p [b]) y) (m u y) := by
        conv => lhs; lhs; rw [f]
        rw [P.distR]
      _ = _ := by
        conv => lhs; lhs; rhs; rw [f]
        rw [P.distL,P.one,G.leftB,P.assoc]
  rcases P.split hit with w|⟨v,hv⟩
  · exact ⟨m u y,by rw [exp,w]⟩
  · exact ⟨P.add v (m u y),by rw [exp,hv,P.assoc (p [a]) v]⟩

theorem collapse (P : presents k s m p) (G : Laws s a b e) (y z : T) :
    m (m y (p [e])) z = m y z ∧ m z (m y (p [e])) = m z y := by
  refine P.casesAdd (fun t => m (m t (p [e])) z = m t z ∧ m z (m t (p [e])) = m z t) ?_ ?_ y
  · intro i
    by_cases h : i=b
    · subst i
      rw [P.one,G.leftB,(sameLetter P G z).1,(sameLetter P G z).2]
      exact ⟨rfl,rfl⟩
    · rw [P.one,G.right i h]
      exact ⟨rfl,rfl⟩
  · intro x u h g
    rw [P.distR x u,P.distR,P.distR,P.distL,P.distL,h.1,h.2,g.1,g.2]
    exact ⟨rfl,rfl⟩

theorem otherRoot (P : presents k s m p) (G : Laws s a b e) {y : T}
    (h : picks m y) (z : T) (g : m z (p [e]) = m y y)
    (hb : 0 < P.atN z b) : z=y := by
  have keep (u : T) : m z u = m y u ∧ m u z = m u y := by
    have ez := collapse P G z u
    have ey := collapse P G y u
    rw [g] at ez
    rw [key P G h] at ey
    exact ⟨ez.1.symm.trans ey.1, ez.2.symm.trans ey.2⟩
  have sq : m z z = m y y := (keep z).1.trans (keep y).2
  apply Classical.byContradiction
  intro ne
  refine (h.2 z).2 sq ⟨ne,?_⟩
  intro u
  rw [u,noB P G] at hb
  exact (Nat.lt_irrefl _ hb)

theorem sole (P : presents k s m p) (G : Laws s a b e) (hk : 2 ≤ k)
    {y : T} (h : picks m y) : y = p [b] := by
  rcases P.split (hitsB P G h) with q|⟨u,f⟩
  · exact q
  obtain ⟨w,hw⟩ := doubled P G f
  have nw : P.atN w b = 0 := by
    have v := noB P G y y
    rw [hw,P.addN,P.addN] at v
    omega
  let z₁ := P.add (p [b]) (P.add (p [a]) w)
  let z₂ := P.add (p [b]) (P.add (p [b]) w)
  have h₁ : P.atN z₁ b = 1 := by
    dsimp only [z₁]
    rw [P.addN,P.addN,P.atSingle,P.atSingle,if_pos rfl,if_neg G.ne,nw]
    omega
  have h₂ : P.atN z₂ b = 2 := by
    dsimp only [z₂]
    rw [P.addN,P.addN,P.atSingle,if_pos rfl,nw]
    omega
  have e₁ : z₁=y := by
    refine otherRoot P G h z₁ ?_ (by omega)
    dsimp only [z₁]
    rw [hw,P.distR,P.distR,P.one,P.one,G.leftB,G.leftA,old P G nw]
  have e₂ : z₂=y := by
    refine otherRoot P G h z₂ ?_ (by omega)
    dsimp only [z₂]
    rw [hw,P.distR,P.distR,P.one,G.leftB,old P G nw]
  rw [e₁] at h₁
  rw [e₂] at h₂
  omega

theorem picked (P : presents k s m p) (G : Laws s a b e) (hk : 2 ≤ k) :
    picks m (p [b]) := by
  have sq : m (p [b]) (p [b]) = p [a] := by rw [P.one,G.leftB]
  refine ⟨fun h => G.ne (P.single (sq.symm.trans h)), fun z => ?_⟩
  rw [sq]
  refine ⟨(sameLetter P G z).1,?_⟩
  intro t bad
  have sing : letter p (m z z) := ⟨a,t.symm⟩
  obtain ⟨i,hi⟩ := ((P.singleProd hk _ _).mp sing).1
  rw [← hi,P.one] at t
  rcases G.roots i (P.single t) with f|f
  · subst i
    exact bad.2 hi.symm
  · subst i
    exact bad.1 hi.symm

theorem recognizes (P : presents k s m p) (G : Laws s a b e) (hk : 2 ≤ k)
    (env : Nat → T) : test.read m env ↔ letter p (env 0) := by
  rw [read]
  constructor
  · rintro ⟨y,h,g⟩
    rw [sole P G hk g,P.one] at h
    exact ((P.singleProd hk _ _).mp ⟨_,h.symm⟩).1
  · rintro ⟨i,h⟩
    refine ⟨p [b], ?_, picked P G hk⟩
    rw [← h, P.one, P.one,G.rightB,G.rightB]

open RankLower.Sym

theorem exampleLaws : Laws RankLower.s zero RankLower.Sym.b c := by
  constructor
  · decide
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i j; cases i <;> cases j <;> decide
  · intro i; cases i <;> decide
  · intro i; cases i <;> decide

#print axioms rankAndScope
#print axioms read
#print axioms sole
#print axioms picked
#print axioms recognizes
#print axioms exampleLaws
end RankPair

/-! Quantifier rank at all caps on one fixed three-element semigroup. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace RankJump
open H3.Alphabet H3.Oracle RankLower RankLower.Sym
universe u
variable {T : Type u} {m : Op T} {p : List Sym → T} {k : Nat}

abbrev V := Nat × Nat × Nat
def v (d i : Nat) : V := (d,0,i)
def adm (k : Nat) (x : V) : Prop := x.1 ≤ k ∧ x.2.1 ≤ k ∧ x.2.2 ≤ k ∧ 0 < x.1 + x.2.1 + x.2.2
def org (x : V) : Nat := x.1+x.2.1
def mul (k : Nat) (x y : V) : V :=
  v (min k (org x * (org y+y.2.2) + x.2.2 * org y)) (min k (x.2.2*y.2.2))

noncomputable def vec (P : presents k s m p) (x : T) : V :=
  (P.atN x zero, P.atN x b, P.atN x c)

theorem admissible (P : presents k s m p) (x : T) : adm k (vec P x) := by
  refine ⟨P.bound x _,P.bound x _,P.bound x _,?_⟩
  obtain ⟨i,hi⟩ := P.pos x
  dsimp [vec]
  cases i <;> omega

theorem unique (P : presents k s m p) {x y : T} (h : vec P x = vec P y) : x=y := by
  simp only [vec,Prod.mk.injEq] at h
  apply P.ext
  intro i
  cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem atoms (P : presents k s m p) :
    vec P (p [zero]) = v 1 0 ∧ vec P (p [b]) = (0,1,0) ∧ vec P (p [c]) = v 0 1 := by
  simp [vec,v,P.atSingle]

theorem existsVec (P : presents k s m p) {d h i : Nat} (ok : adm k (d,h,i)) :
    ∃ x, vec P x = (d,h,i) := by
  simp only [adm] at ok
  let w := List.replicate d zero ++ List.replicate h b ++ List.replicate i c
  have live : w ≠ [] := by
    intro g
    have len := congrArg List.length g
    simp [w] at len
    omega
  refine ⟨p w,?_⟩
  unfold vec
  rw [P.eval live,P.eval live,P.eval live]
  simp [w,List.count_replicate, Nat.min_eq_right ok.1, Nat.min_eq_right ok.2.1,
    Nat.min_eq_right ok.2.2.1]

theorem rowCount (j : Sym) (r : List Sym) :
    (r.map (s j)).count zero = (if j=c then r.count zero+r.count b else
       (r.count zero+r.count b)+r.count c) ∧
    (r.map (s j)).count c = (if j=c then r.count c else 0) := by
  induction r with
  | nil => simp
  | cons i r h =>
    cases j <;> cases i <;> simp [List.count_cons, s] at * <;> omega

theorem counted (l r : List Sym) :
    (pairs s l r).count zero =
      (l.count zero+l.count b) * (r.count zero+r.count b+r.count c) +
      l.count c * (r.count zero+r.count b) ∧
    (pairs s l r).count c = l.count c * r.count c := by
  induction l with
  | nil => simp [pairs]
  | cons i l h =>
    have e : pairs s (i::l) r = (r.map (s i)) ++ pairs s l r := rfl
    rw [e,List.count_append,List.count_append,h.1,h.2,(rowCount i r).1,(rowCount i r).2]
    cases i <;> simp [List.count_cons,Nat.add_mul] <;> omega

theorem prod (P : presents k s m p) (x y : T) :
    vec P (m x y) = mul k (vec P x) (vec P y) := by
  unfold vec
  rw [RankPair.noB P RankPair.exampleLaws,P.prodN,P.prodN,(counted _ _).1,(counted _ _).2]
  rfl

def sq (m : Op T) (x : T) : T := m x x
def hits (m : Op T) (x : T) : Prop :=
  ∃ y, sq m (m x y) ≠ m x y
def splits (m : Op T) (x : T) : Prop :=
  ∃ y, let j := sq m y
       let w := sq m j
       j ≠ w ∧ m x j = m x w ∧ m x w ≠ w ∧ sq m w = w

theorem square (k d i : Nat) :
    sq (mul k) (v d i) = v (min k (d*(d+i)+i*d)) (min k (i*i)) := by
  simp [sq,mul,org,v]

theorem pure (k : Nat) (x : V) : ∃ d i, sq (mul k) x = v d i := ⟨_,_,rfl⟩

theorem diagBound {d i a : Nat} (h : min k (d*(d+i)+i*d)=a) (ha : a<k) :
    d = a ∨ 1 < a ∧ d < a := by
  have l := Nat.mul_le_mul_left d (show d ≤ d+i by omega)
  by_cases b : d≤1
  · rcases (show d=0 ∨ d=1 by omega) with h0|h0 <;> subst d <;> simp at * <;> omega
  · have g := Nat.mul_le_mul_left d (show 2≤d by omega)
    rw [Nat.mul_two] at g
    omega

theorem idem (hk : 2 ≤ k) {d i : Nat} (e : sq (mul k) (v d i)=v d i) :
    (d=0 ∨ d=k ∨ (d=1 ∧ i=0)) ∧ (i=0 ∨ i=1 ∨ i=k) := by
  rw [square] at e
  simp only [v,Prod.mk.injEq,true_and] at e
  constructor
  · by_cases h : d ≤ 1
    · rcases (show d=0 ∨ d=1 by omega) with g|g
      · exact .inl g
      · subst d
        simp at e
        omega
    · have g := Nat.mul_le_mul_left d (show 2≤d by omega)
      have u := Nat.mul_le_mul_left d (show d ≤ d+i by omega)
      rw [Nat.mul_two] at g
      omega
  · by_cases h : i ≤ 1
    · omega
    · have g := Nat.mul_le_mul_left i (show 2≤i by omega)
      rw [Nat.mul_two] at g
      omega

theorem fixedFull (k : Nat) {d i : Nat} (D : d=0 ∨ d=k) (I : i=0 ∨ i=k) :
    sq (mul k) (v d i)=v d i := by
  rw [square]
  by_cases e : k = 0
  · subst k
    simp at D I
    rw [D,I]
    rfl
  have g := Nat.mul_le_mul_left k (show 1≤k by omega)
  rw [Nat.mul_one] at g
  have h := Nat.mul_le_mul_left k (show k≤k+k by omega)
  rcases D with rfl|rfl <;> rcases I with rfl|rfl <;>
    simp [v] <;> omega

theorem clips (k a : Nat) : min k (k*a) = 0 ∨ min k (k*a) = k := by
  by_cases e : a=0
  · simp [e]
  · have h := Nat.mul_le_mul_left k (show 1 ≤ a by omega)
    rw [Nat.mul_one] at h
    omega

theorem rigidFull (k : Nat) {d i : Nat} (D : d=0 ∨ d=k) (I : i=0 ∨ i=k) :
    ¬hits (mul k) (v d i) := by
  rintro ⟨y,ne⟩
  apply ne
  unfold mul at *
  simp only [org,v,Nat.add_zero]
  apply fixedFull
  · have g := clips k (y.1 + y.2.1 + y.2.2)
    have h := clips k (y.1 + y.2.1)
    rcases D with e|e <;> rcases I with l|l <;> rw [e,l] <;> try simp only [Nat.zero_mul]
    all_goals omega
  · rcases I with e|e
    · simp [e]
    · rw [e]
      exact clips _ _

theorem upper {d i : Nat} (h : adm k (v d i)) :
    mul k (v k 1) (v d i) = v k i := by
  simp [adm,v] at h
  have l := Nat.mul_le_mul_left k (show 1 ≤ d+i by omega)
  rw [Nat.mul_one] at l
  simp [mul,org,v]
  omega

theorem noSplit (P : presents k s m p) (hk : 2 ≤ k) {x : T} (hx : vec P x = v k 1) :
    ¬splits m x := by
  rintro ⟨y,ne,eq,bad,idp⟩
  let j := m y y
  let w := m j j
  change j ≠ w at ne
  change m x j = m x w at eq
  change m x w ≠ w at bad
  change m w w = w at idp
  obtain ⟨a,b,J⟩ : ∃ a b, vec P j = v a b := by rw [show j = m y y from rfl,prod]; exact pure k _
  obtain ⟨d,i,W⟩ : ∃ d i, vec P w = v d i := by rw [show w = m j j from rfl,prod]; exact pure k _
  have j0 := admissible P j
  have w0 := admissible P w
  rw [J] at j0
  rw [W] at w0
  have h := congrArg (vec P) eq
  rw [prod P x j,prod P x w,hx,J,W,upper j0,upper w0] at h
  have bi : b=i := congrArg (fun t : V => t.2.2) h
  have no : d≠k := by
    intro e
    apply bad
    apply unique P
    rw [prod,hx,W,upper w0,e]
  have idemW : sq (mul k) (v d i)=v d i := by rw [← W,sq,← prod,idp]
  have ld : d≤1 := by have u := (idem hk idemW).1; omega
  have scale : sq (mul k) (v a b) = v d i := by rw [← J,sq,← prod]; exact W
  rw [square] at scale
  have measure : min k (a*(a+b)+b*a)=d := congrArg (fun t : V => t.1) scale
  have equ := diagBound measure (by omega)
  have ad : a=d := by omega
  exact ne (unique P (by rw [J,W,bi,ad]))

theorem rigid (P : presents k s m p) (hk : 2 ≤ k) {x : T}
    (idp : m x x=x) (a : hits m x) (b : splits m x) : letter p x := by
  have idv : sq (mul k) (vec P x) = vec P x := by rw [sq,← prod,idp]
  obtain ⟨d,i,h⟩ := pure k (vec P x)
  have e := idv.symm.trans h
  have live := admissible P x
  rw [e] at idv live
  have g : hits (mul k) (v d i) := by
    obtain ⟨y,ne⟩ := a
    refine ⟨vec P y,fun t => ne (unique P ?_)⟩
    rw [sq,prod,prod,e]
    exact t
  have z : ¬(d=k ∧ i=1) := by
    rintro ⟨rfl,rfl⟩
    exact noSplit P hk e b
  have r := idem hk idv
  have m0 := rigidFull k (d:=d) (i:=i)
  simp [adm,v] at live
  have choices : (d=1 ∧ i=0) ∨ (d=0 ∧ i=1) := by
    by_cases w : i=1
    · omega
    · have ex : ¬(d=0 ∨ d=k) := fun f => m0 f (by omega) g
      omega
  rcases choices with ⟨l,n⟩ | ⟨l,n⟩
  · exact ⟨zero,unique P (by rw [e,l,n,(atoms P).1])⟩
  · exact ⟨c,unique P (by rw [e,l,n,(atoms P).2.2])⟩

/-- A positive integer with square below k but fourth power at least k. -/
theorem root (hk : 5 ≤ k) : ∃ g, 2 ≤ g ∧ g*g < k ∧ k ≤ g*g*(g*g) := by
  have u := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
  rw [Nat.mul_one] at u
  obtain ⟨n,hn,h⟩ := leastValue (fun i : Nat => i) (fun i => k ≤ i*i) ⟨k,u⟩
  have large : 2 < n := by
    by_cases e : n ≤ 2
    · have g := Nat.mul_le_mul e e
      omega
    · omega
  cases n with
  | zero => omega
  | succ g =>
    have gh : g+1 ≤ g*g := by
      have d := Nat.mul_le_mul_left g (show 2 ≤ g by omega)
      rw [Nat.mul_two] at d
      omega
    have small : g*g < k := by
      by_cases e : k ≤ g*g
      · have hx := h g e
        change g+1 ≤ g at hx
        omega
      · omega
    exact ⟨g,by omega,small,Nat.le_trans hn (Nat.mul_le_mul gh gh)⟩

def pattern (k : Nat) (y : V) : Prop :=
  let j := sq (mul k) y
  let w := sq (mul k) j
  j ≠ w ∧ mul k (v 1 0) j = mul k (v 1 0) w ∧ mul k (v 1 0) w ≠ w ∧ sq (mul k) w = w

theorem scaleTop (hk : 0 < k) (i : Nat) :
    sq (mul k) (v k i) = v k (min k (i*i)) := by
  rw [square]
  have l := Nat.mul_le_mul_left k (show 1≤k+i by omega)
  rw [Nat.mul_one] at l
  rw [Nat.min_eq_left (show k ≤ k*(k+i)+i*k by omega)]

theorem existsPattern (hk : 4 ≤ k) : ∃ a i, adm k (v a i) ∧ pattern k (v a i) := by
  by_cases small : k=4
  · subst k
    exact ⟨1,1,by unfold adm; decide,by unfold pattern; dsimp only; decide⟩
  obtain ⟨g,hg,low,high⟩ := root (show 5≤k by omega)
  have pos := Nat.mul_le_mul hg hg
  have l := Nat.mul_le_mul_left g (show 1≤g by omega)
  rw [Nat.mul_one] at l
  refine ⟨k,g,by simp [adm,v]; omega,?_⟩
  simp only [pattern,scaleTop (show 0<k by omega),Nat.min_eq_right (Nat.le_of_lt low),
    Nat.min_eq_left high]
  have eq := fixedFull k (d:=k) (i:=k) (.inr rfl) (.inr rfl)
  rw [scaleTop (by omega)] at eq
  simp [mul,org,v] at *
  omega

theorem zeroPass (P : presents k s m p) (hk : 4 ≤ k) :
    hits m (p [zero]) ∧ splits m (p [zero]) := by
  constructor
  · obtain ⟨y,hy⟩ := existsVec P (d:=2) (h:=0) (i:=0) (by simp [adm]; omega)
    refine ⟨y,fun e => ?_⟩
    have h := congrArg (vec P) e
    simp only [sq,prod,(atoms P).1,hy,mul,v,org] at h
    simp [Nat.min_eq_right (show 2 ≤ k by omega), Nat.min_eq_right hk] at h
  · obtain ⟨d,i,h,u⟩ := existsPattern hk
    obtain ⟨y,hy⟩ := existsVec P h
    have e (a b : T) : a=b ↔ vec P a = vec P b := ⟨congrArg _,unique P⟩
    refine ⟨y,?_⟩
    dsimp only
    simp only [Ne,e,sq,prod,(atoms P).1,hy]
    exact u

def keep (m : Op T) (x : T) : Prop := ∀ y, m x (sq m y) = sq m y
def passes (m : Op T) (x : T) : Prop :=
    keep m x ∨ (sq m (sq m x) = sq m x ∧ hits m (sq m x) ∧ splits m (sq m x))

theorem recognition (P : presents k s m p) (hk : 4 ≤ k) (x : T) :
    passes m x ↔ letter p x := by
  have hp : 2 ≤ k := by omega
  constructor
  · rintro (u|⟨idp,a,d⟩)
    · have t := u (p [c])
      rw [sq,P.one,show s c c=c from rfl] at t
      exact ((P.singleProd hp _ _).mp ⟨_,t.symm⟩).1
    · exact ((P.singleProd hp _ _).mp (rigid P hp idp a d)).1
  · rintro ⟨i,rfl⟩
    have z : sq m (p [zero]) = p [zero] := P.one zero zero
    cases i with
    | zero =>
      right
      rw [z]
      exact ⟨z,zeroPass P hk⟩
    | b =>
      right
      rw [show sq m (p [b]) = p [zero] from P.one b b]
      exact ⟨z,zeroPass P hk⟩
    | c =>
      left
      intro y
      apply unique P
      obtain ⟨a,i,h⟩ : ∃ a i, vec P (sq m y) = v a i := by rw [sq,prod]; exact pure k _
      have g := admissible P (sq m y)
      rw [h] at g
      rw [prod P (p [c]),h,(atoms P).2.2]
      simp [adm,v] at g
      simp [mul,org,v]
      omega

def one : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let t := Term.mul x x
  let j := Term.mul y y
  let w := Term.mul j j
  let u := Term.mul t y
  let common := Sentence.all 1 (.eq (.mul x j) j)
  let a := Sentence.some 1 (.neg (.eq (.mul u u) u))
  let d := Sentence.some 1 (.both (.neg (.eq j w)) (.both (.eq (.mul t j) (.mul t w))
    (.both (.neg (.eq (.mul t w) w)) (.eq (.mul w w) w))))
  let z := Sentence.both (.eq (.mul t t) t) (.both a d)
  .neg (.both (.neg common) (.neg z))

theorem syntaxOne : one.depth = 1 ∧ one.scope [0] = true ∧ one.scope [] = false :=
  ⟨rfl,rfl,rfl⟩

theorem recognizes (P : presents k s m p) (hk : 4 ≤ k) (env : Nat → T) :
    one.read m env ↔ letter p (env 0) := by
  rw [← recognition P hk]
  change (¬(¬keep m (env 0) ∧ ¬(sq m (sq m (env 0)) = sq m (env 0) ∧
    hits m (sq m (env 0)) ∧ splits m (sq m (env 0))))) ↔ _
  unfold passes
  constructor
  · intro g
    by_cases h : keep m (env 0)
    · exact .inl h
    · exact .inr (Classical.byContradiction fun r => g ⟨h,r⟩)
  · rintro (h|h) ⟨u,v⟩
    · exact u h
    · exact v h

#print axioms rigid
#print axioms root
#print axioms existsPattern
#print axioms zeroPass
#print axioms recognition
#print axioms syntaxOne
#print axioms recognizes

#print axioms existsVec
#print axioms prod
end RankJump

/-! The two lower bounds. Both finite certificates are checked inside the kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
namespace RankJump
open H3.Alphabet H3.Oracle RankLower RankLower.Sym
universe u
variable {T : Type u} {m : Op T} {p : List Sym → T} {k : Nat}
abbrev Diagram := List (V × V)

def containsPair (g : Diagram) (x y : V) : Bool :=
  g.any (fun t => (t.1 == x) && (t.2 == y))

theorem inDiagram {g : Diagram} {x y : V} :
    containsPair g x y = true ↔ ∃ t ∈ g, t.1=x ∧ t.2=y := by
  simp only [containsPair,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]

def live (k : Nat) (x : V) : Bool :=
  decide (x.1 ≤ k ∧ x.2.1 ≤ k ∧ x.2.2 ≤ k ∧ 0 < x.1 + x.2.1 + x.2.2)

def goodAt (k : Nat) (g : Diagram) : Bool :=
  containsPair g (v 1 0) (v k 1) &&
  g.all fun t => (live k t.1 && live k t.2) && g.all fun r =>
    ((t.1 == r.1) == (t.2 == r.2)) &&
    containsPair g (mul k t.1 r.1) (mul k t.2 r.2)

def coversAll (gs : List Diagram) (w : V) : Bool :=
  (gs.any fun g => g.any fun t => t.1 == w) &&
  (gs.any fun g => g.any fun t => t.2 == w)

def relation (P : presents k s m p) (g : Diagram) (x y : T) : Prop :=
  containsPair g (vec P x) (vec P y) = true

theorem validAt (P : presents k s m p) {g : Diagram} (h : goodAt k g = true) :
    good m (relation P g) := by
  simp only [goodAt,Bool.and_eq_true,List.all_eq_true] at h
  intro x y t u f a
  obtain ⟨i,hi,r,w⟩ := inDiagram.mp f
  obtain ⟨j,hj,d,e⟩ := inDiagram.mp a
  obtain ⟨test,incl⟩ := (h.2 i hi).2 j hj
  rw [r,w,d,e] at test incl
  constructor
  · have eq := beq_iff_eq.mp test
    constructor
    · rintro rfl
      exact unique P (beq_iff_eq.mp (eq ▸ beq_iff_eq.mpr rfl))
    · rintro rfl
      exact unique P (beq_iff_eq.mp (eq.symm ▸ beq_iff_eq.mpr rfl))
  · unfold relation
    rw [prod,prod]
    exact incl

theorem responding (P : presents k s m p) {gs : List Diagram}
    (valid : gs.all (goodAt k) = true) (large : T) (he : vec P large = v k 1)
    (x : T) (hx : coversAll gs (vec P x) = true) :
    (∃ y, extend m (p [zero]) large x y) ∧ (∃ y, extend m (p [zero]) large y x) := by
  simp only [coversAll,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hx
  obtain ⟨⟨g,hg,i,hi,a⟩,⟨l,hl,j,hj,b'⟩⟩ := hx
  have A := List.all_eq_true.mp valid g hg
  have B := List.all_eq_true.mp valid l hl
  have ga : good m (relation P g) := validAt P A
  have gb : good m (relation P l) := validAt P B
  simp only [goodAt,Bool.and_eq_true,List.all_eq_true,live,decide_eq_true_eq] at A B
  obtain ⟨u,hu⟩ := existsVec P (d:=i.2.1) (h:=i.2.2.1) (i:=i.2.2.2) (A.2 i hi).1.2
  obtain ⟨w,hw⟩ := existsVec P (d:=j.1.1) (h:=j.1.2.1) (i:=j.1.2.2) (B.2 j hj).1.1
  refine ⟨⟨u,relation P g,ga,?_,inDiagram.mpr ⟨i,hi,a,hu.symm⟩⟩,
    ⟨w,relation P l,gb,?_,inDiagram.mpr ⟨j,hj,hw.symm,b'⟩⟩⟩
  · unfold relation
    rw [(atoms P).1,he]
    exact A.1
  · unfold relation
    rw [(atoms P).1,he]
    exact B.1

def cert2 : List Diagram := [
  [((1,0,0),(2,0,1)),((2,2,2),(0,1,0)),((2,0,0),(2,0,0)),((2,0,2),(1,0,0))],
  [((1,0,0),(2,0,1)),((2,2,0),(2,2,2)),((2,0,0),(2,0,2))],
  [((1,0,0),(2,0,1)),((0,1,0),(2,2,1))],
  [((1,0,0),(2,0,1)),((0,0,1),(0,0,1))],
  [((1,0,0),(2,0,1)),((2,1,0),(2,2,0)),((2,0,0),(2,0,0))],
  [((1,0,0),(2,0,1)),((2,0,1),(0,0,2)),((2,0,0),(2,0,2))],
  [((1,0,0),(2,0,1)),((1,2,0),(2,1,2)),((2,0,0),(2,0,2))],
  [((1,0,0),(2,0,1)),((1,1,0),(2,1,0)),((2,0,0),(2,0,0))],
  [((1,0,0),(2,0,1)),((0,2,0),(1,2,2)),((2,0,0),(2,0,2))],
  [((1,0,0),(2,0,1)),((0,1,0),(2,1,1))],
  [((1,0,0),(2,0,1)),((0,1,0),(1,2,1))],
  [((1,0,0),(2,0,1)),((0,1,0),(1,1,1))],
  [((1,0,0),(2,0,1)),((0,1,0),(1,0,1))],
  [((1,0,0),(2,0,1)),((0,1,0),(0,2,1))],
  [((1,0,0),(2,0,1)),((0,1,0),(0,1,1))],
  [((1,0,0),(2,0,1)),((2,2,0),(1,2,0)),((2,0,0),(2,0,0))],
  [((1,0,0),(2,0,1)),((2,2,0),(1,1,2)),((2,0,0),(2,0,2))],
  [((1,0,0),(2,0,1)),((2,2,0),(1,1,0)),((2,0,0),(2,0,0))],
  [((1,0,0),(2,0,1)),((2,2,0),(1,0,2)),((2,0,0),(2,0,2))],
  [((1,0,0),(2,0,1)),((2,2,0),(0,2,2)),((2,0,0),(2,0,2))],
  [((1,0,0),(2,0,1)),((2,2,0),(0,2,0)),((2,0,0),(2,0,0))],
  [((1,0,0),(2,0,1)),((2,2,0),(0,1,2)),((2,0,0),(2,0,2))],
  [((1,0,0),(2,0,1)),((0,0,2),(1,0,0)),((2,0,0),(2,0,0))],
  [((1,0,0),(2,0,1)),((2,2,1),(0,1,0)),((2,0,0),(2,0,0)),((2,0,1),(1,0,0))],
  [((1,0,0),(2,0,1)),((2,1,2),(0,1,0)),((2,0,0),(2,0,0)),((2,0,2),(1,0,0))],
  [((1,0,0),(2,0,1)),((2,1,1),(0,1,0)),((2,0,0),(2,0,0)),((2,0,1),(1,0,0))],
  [((1,0,0),(2,0,1)),((1,2,2),(0,1,0)),((2,0,0),(2,0,0)),((2,0,2),(1,0,0))],
  [((1,0,0),(2,0,1)),((1,2,1),(0,1,0)),((2,0,0),(2,0,0)),((2,0,1),(1,0,0))],
  [((1,0,0),(2,0,1)),((1,1,2),(0,1,0)),((2,0,0),(2,0,0)),((2,0,2),(1,0,0))],
  [((1,0,0),(2,0,1)),((1,1,1),(0,1,0)),((2,0,0),(2,0,0)),((2,0,1),(1,0,0))],
  [((1,0,0),(2,0,1)),((1,0,2),(0,1,0)),((2,0,0),(2,0,0)),((2,0,2),(1,0,0))],
  [((1,0,0),(2,0,1)),((1,0,1),(0,1,0)),((2,0,0),(2,0,0)),((2,0,1),(1,0,0))],
  [((1,0,0),(2,0,1)),((0,2,2),(0,1,0)),((2,0,0),(2,0,0)),((2,0,2),(1,0,0))],
  [((1,0,0),(2,0,1)),((0,2,1),(0,1,0)),((2,0,0),(2,0,0)),((2,0,1),(1,0,0))],
  [((1,0,0),(2,0,1)),((0,1,2),(0,1,0)),((2,0,0),(2,0,0)),((2,0,2),(1,0,0))],
  [((1,0,0),(2,0,1)),((0,1,1),(0,1,0)),((2,0,0),(2,0,0)),((2,0,1),(1,0,0))]]

def cert3 : List Diagram := [
  [((1,0,0),(3,0,1)),((1,0,1),(0,0,2)),((2,0,0),(3,0,2)),((3,0,1),(0,0,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,1,0),(3,3,1))],
  [((1,0,0),(3,0,1)),((0,0,1),(0,0,1))],
  [((1,0,0),(3,0,1)),((3,3,0),(3,3,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,2,0),(3,3,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,1,0),(3,2,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((2,3,0),(3,2,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((2,2,0),(3,1,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((2,1,0),(3,1,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((1,3,0),(2,3,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,2,0),(2,3,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((0,3,0),(2,2,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(3,3,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((0,2,0),(3,2,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((0,0,2),(0,0,2)),((2,0,0),(3,0,2)),((0,0,3),(0,0,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((0,1,0),(3,2,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(3,1,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(2,3,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(2,2,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(2,1,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(2,0,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(1,3,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(1,2,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(1,1,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(1,0,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(0,3,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(0,2,1))],
  [((1,0,0),(3,0,1)),((0,1,0),(0,1,1))],
  [((1,0,0),(3,0,1)),((3,3,0),(2,2,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,3,0),(2,1,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,0),(2,1,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,3,0),(2,0,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,0),(2,0,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,3,0),(1,3,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,0),(1,3,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,3,0),(1,2,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,0),(1,2,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,3,0),(1,1,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,0),(1,1,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,3,0),(1,0,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,0),(0,3,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,0),(0,3,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,3,0),(0,2,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,0),(0,2,0)),((3,0,0),(3,0,0))],
  [((1,0,0),(3,0,1)),((3,3,0),(0,1,3)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((3,3,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((3,3,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((3,2,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((3,2,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((3,2,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((3,1,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((3,1,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((3,1,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((3,0,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,3,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,3,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,3,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,2,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,2,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,2,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,1,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,1,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,1,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,0,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,0,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((2,0,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,3,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,3,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,3,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,2,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,2,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,2,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,1,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,1,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,1,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,1,0),(3,1,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(2,3,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(2,2,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(2,1,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(2,0,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(1,3,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(1,2,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(1,1,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(1,0,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(0,3,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(0,2,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,1,0),(0,1,2)),((2,0,0),(3,0,2)),((3,0,0),(3,0,3))],
  [((1,0,0),(3,0,1)),((1,0,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((1,0,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,3,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,3,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,3,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,2,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,2,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,2,1),(0,1,0)),((3,0,0),(3,0,0)),((3,0,1),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,1,3),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,1,2),(0,1,0)),((3,0,0),(3,0,0)),((3,0,3),(1,0,0))],
  [((1,0,0),(3,0,1)),((0,1,1),(0,0,2)),((2,0,0),(3,0,2)),((3,0,1),(0,0,3)),((3,0,0),(3,0,3))]]

theorem validTwo : cert2.all (goodAt 2) = true := by decide +kernel

theorem coverTwo : ∀ d h i : Fin 3,
    d.val + h.val + i.val = 0 ∨ coversAll cert2 (d.val,h.val,i.val) = true := by decide +kernel

theorem validThree : cert3.all (goodAt 3) = true := by decide +kernel

theorem coverThree : ∀ d h i : Fin 4,
    d.val + h.val + i.val = 0 ∨ coversAll cert3 (d.val,h.val,i.val) = true := by decide +kernel

theorem smallCaps (P : presents k s m p) (hk : 2 ≤ k) (gs : List Diagram)
    (check : gs.all (goodAt k) = true)
    (covered : ∀ d h i : Fin (k+1),
      d.val + h.val + i.val = 0 ∨ coversAll gs (d.val,h.val,i.val) = true)
    (q : Sentence) (H : ∀ x, q.read m (fun _ => x) ↔ letter p x) : 2 ≤ q.depth := by
  obtain ⟨large,e⟩ := existsVec P (d:=k) (h:=0) (i:=1) (by simp [adm]; omega)
  have each (x : T) : coversAll gs (vec P x) = true := by
    have a := admissible P x
    have g := covered ⟨_,Nat.lt_succ_of_le a.1⟩ ⟨_,Nat.lt_succ_of_le a.2.1⟩
      ⟨_,Nat.lt_succ_of_le a.2.2.1⟩
    exact g.resolve_left (Nat.ne_of_gt a.2.2.2)
  have move := fun x => responding P check large e x (each x)
  by_cases d : q.depth ≤ 1
  · have same := oneRound (fun x => (move x).1) (fun x => (move x).2) q d
    obtain ⟨i,hi⟩ := (H _).mp (same.mp ((H _).mpr ⟨zero,rfl⟩))
    have f : P.atN large zero = k := congrArg (fun v : V => v.1) e
    rw [← hi,P.atSingle] at f
    split at f <;> omega
  · omega

#print axioms validAt
#print axioms responding
#print axioms validTwo
#print axioms coverTwo
#print axioms validThree
#print axioms coverThree
#print axioms smallCaps
end RankJump

/-! The same semigroup at every positive cap. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace RankJump
open H3.Alphabet H3.Oracle RankLower RankLower.Sym
universe u
variable {T : Type u} {m : Op T} {p : List Sym → T} {k : Nat}

theorem twoAtOne (P : presents 1 s m p) :
    vec P (p [zero,b]) = (1,1,0) := by
  unfold vec
  rw [P.eval (by decide),P.eval (by decide),P.eval (by decide)]
  rfl

theorem twinsOne (P : presents 1 s m p) (x : T) :
    m (p [b]) x = m (p [zero,b]) x ∧ m x (p [b]) = m x (p [zero,b]) := by
  have h := admissible P x
  simp only [adm] at h
  have t := h.2.2.2
  constructor <;> apply unique P <;> rw [prod,prod,(atoms P).2.1,twoAtOne P] <;>
    simp [mul,v,org,Nat.mul_two,Nat.two_mul] <;> omega

noncomputable def switch (p : List Sym → T) (x : T) : T := by
  classical
  exact if x=p [b] then p [zero,b] else if x=p [zero,b] then p [b] else x

theorem first (p : List Sym → T) : switch p (p [b]) = p [zero,b] := by
  classical
  rw [switch,if_pos rfl]

theorem twice (P : presents 1 s m p) (x : T) : switch p (switch p x) = x := by
  classical
  have ne : p [zero,b] ≠ p [b] := by
    intro e
    have h := twoAtOne P
    rw [e,(atoms P).2.1] at h
    contradiction
  have other : switch p (p [zero,b]) = p [b] := by rw [switch,if_neg ne,if_pos rfl]
  by_cases a : x=p [b]
  · rw [a,first,other]
  by_cases g : x=p [zero,b]
  · rw [g,other,first]
  have fixed : switch p x = x := by rw [switch,if_neg a,if_neg g]
  rw [fixed,fixed]

theorem iso (P : presents 1 s m p) : isom m m (switch p) (switch p) := by
  classical
  refine ⟨twice P,twice P,?_⟩
  intro x y
  have miss : P.atN (m x y) b = 0 := RankPair.noB P RankPair.exampleLaws x y
  have z : m x y ≠ p [b] := by
    intro e
    rw [e,P.atSingle,if_pos rfl] at miss
    contradiction
  have w : m x y ≠ p [zero,b] := by
    intro e
    rw [e,P.eval (by decide)] at miss
    contradiction
  have left (u v : T) : m (switch p u) v = m u v := by
    unfold switch
    split
    · rename_i e
      rw [e,(twinsOne P v).1]
    · split
      · rename_i e
        rw [e,(twinsOne P v).1]
      · rfl
  have right (u v : T) : m u (switch p v) = m u v := by
    unfold switch
    split
    · rename_i e
      rw [e,(twinsOne P u).2]
    · split
      · rename_i e
        rw [e,(twinsOne P u).2]
      · rfl
  rw [left,right,switch,if_neg z,if_neg w]

theorem impossible (P : presents 1 s m p) (q : Sentence)
    (h : ∀ x, q.read m (fun _ => x) ↔ letter p x) : False := by
  have g := H3.Threshold.preserves (iso P) q (fun _ => p [b])
  simp only [first] at g
  obtain ⟨i,hi⟩ := (h _).mp (g.mp ((h _).mpr ⟨b,rfl⟩))
  have e := twoAtOne P
  rw [← hi] at e
  cases i <;> simp [(atoms P).1,(atoms P).2.1,(atoms P).2.2,v] at e

theorem zeroRound {x y : T} (hx : m x x = x) (hy : m y y = y)
    (q : Sentence) (hq : q.depth = 0) :
    q.read m (fun _ => x) ↔ q.read m (fun _ => y) := by
  let R : T → T → Prop := fun a b => a=x ∧ b=y
  have g : RankLower.good m R := by
    rintro a b c d ⟨rfl,rfl⟩ ⟨e1,e2⟩
    subst c d
    exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,hx,hy⟩
  exact RankLower.ground g (fun _ => ⟨rfl,rfl⟩) q (Nat.le_of_eq hq)

theorem needOne (P : presents k s m p) (hc : 2 ≤ k) {i : Sym} (hi : s i i = i)
    (q : Sentence) (h : ∀ x, q.read m (fun _ => x) ↔ letter p x) : 1 ≤ q.depth := by
  have x : m (p [i]) (p [i]) = p [i] := by rw [P.one,hi]
  have y : m (P.fill (p [i])) (P.fill (p [i])) = P.fill (p [i]) := by
    rw [← P.center.right,← P.center.left,x,P.fillTwice]
  by_cases q0 : q.depth = 0
  · obtain ⟨j,hj⟩ := (h _).mp ((zeroRound x y q q0).mp ((h _).mpr ⟨i,rfl⟩))
    have count := P.filled (p [i]) i
    rw [← hj,P.atSingle,if_pos (P.unitPos i)] at count
    split at count <;> omega
  · omega


def identifies (k : Nat) (q : Sentence) : Prop :=
  ∀ env : Nat → Carrier Sym k, (q.read (multiply s zero k) env ↔
      ∃ i, (env 0).val i = 1 ∧ ∀ j, j ≠ i → (env 0).val j = 0)

theorem inWords (hk : 0 < k) (x : Carrier Sym k) :
    letter (encode zero k) x ↔ ∃ i, x.val i = 1 ∧ ∀ j, j≠i → x.val j=0 := by
  have P := make s zero hk
  have eq : P.atN x = x.val := by
    obtain ⟨w,hw,rfl⟩ := P.2.1 x
    rw [enc zero k _ hw]
    exact funext (P.eval hw)
  rw [numbers P,eq]

theorem necessary (hk : 2 ≤ k) (q : Sentence) (h : identifies k q) :
    (if k ≤ 3 then 2 else 1) ≤ q.depth := by
  have hp : 0 < k := by omega
  have H := fun x => (h (fun _ => x)).trans (inWords hp x).symm
  split
  · rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
    · exact smallCaps (make s zero hp) hk cert2 validTwo coverTwo q H
    · exact smallCaps (make s zero hp) hk cert3 validThree coverThree q H
  · exact needOne (make s zero hp) hk (i:=zero) rfl q H

theorem allCaps :
    (∀ q, ¬identifies 1 q) ∧
    (∃ ψ : Sentence, ψ.depth = 2 ∧ ψ.scope [0] = true ∧ ψ.scope [] = false ∧
      ∀ k, 2 ≤ k → identifies k ψ) ∧
    (∃ θ : Sentence, θ.depth = 1 ∧ θ.scope [0] = true ∧ θ.scope [] = false ∧
      ∀ k, 4 ≤ k → identifies k θ) ∧
    ∀ k, 2 ≤ k → ∀ q, identifies k q → (if k ≤ 3 then 2 else 1) ≤ q.depth := by
  refine ⟨?_,⟨RankPair.test,RankPair.rankAndScope.1,RankPair.rankAndScope.2.1,
    RankPair.rankAndScope.2.2,?_⟩,⟨one,syntaxOne.1,syntaxOne.2.1,syntaxOne.2.2,?_⟩,
    fun _ hk => necessary hk⟩
  · intro q h
    exact impossible (make s zero (by decide)) q (fun x =>
      (h (fun _ => x)).trans (inWords (by decide) x).symm)
  · intro n hn env
    have hp : 0 < n := by omega
    exact (RankPair.recognizes (make s zero hp) RankPair.exampleLaws hn env).trans (inWords hp _)
  · intro n hn env
    have hp : 0 < n := by omega
    exact (recognizes (make s zero hp) hn env).trans (inWords hp _)

#print axioms allCaps
#print axioms necessary
#print axioms iso
#print axioms impossible
#print axioms needOne
end RankJump

namespace RankLower
open H3.Alphabet H3.Oracle Sym
theorem lower (q : Sentence)
    (correct : ∀ x : Carrier Sym 2,
      q.read (multiply s zero 2) (fun _ => x) ↔
        ∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0) :
    2 ≤ q.depth :=
  RankJump.smallCaps (make s zero (by decide : 0<2)) (by decide)
    RankJump.cert2 RankJump.validTwo RankJump.coverTwo q
    (fun x => (correct x).trans (RankJump.inWords (by decide) x).symm)
#print axioms lower
end RankLower

namespace RankPair
open H3.Alphabet H3.Oracle RankLower.Sym
theorem optimal :
    (∀ x : Carrier RankLower.Sym 2, test.read (multiply RankLower.s zero 2) (fun _ => x) ↔
      ∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0) ∧
    ∀ q : Sentence, (∀ x : Carrier RankLower.Sym 2,
      q.read (multiply RankLower.s zero 2) (fun _ => x) ↔
      ∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0) → test.depth ≤ q.depth := by
  refine ⟨?_,RankLower.lower⟩
  intro x
  have P := make RankLower.s zero (by decide : 0 < 2)
  have eq : P.atN x = x.val := by
    obtain ⟨w,hw,rfl⟩ := P.2.1 x
    rw [enc zero 2 _ hw]
    exact funext (P.eval hw)
  rw [recognizes P exampleLaws (by decide), numbers P, eq]

#print axioms optimal
end RankPair

/-!
The statements below use the concrete representation of nonempty finite
multisets by capped occurrence counts. The arguments a and b witness
nonemptiness. Neither is a symbol of the first-order language.
-/
namespace ToRecognizeOne
open H3 H3.Alphabet H3.Oracle
universe u v

/-- The quantifier over the formula precedes both the cap and the magma.
Exactly one variable is free. The lower bound below excludes ranks zero and one. -/
theorem recognition :
    ∃ φ : Sentence, φ.depth = 5 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
      ∀ (k : Nat), 2 ≤ k →
        ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S) (x : Carrier S k),
          (φ.read (multiply s a k) (fun _ => x) ↔
            ∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0) := by
  refine ⟨query, Oracle.rank, Oracle.scope.1, Oracle.scope.2, ?_⟩
  intro k hk S dec s a x
  exact Threshold.universal s a hk x

/-- Both caps are initially unknown. On singleton inputs the given maps,
in both directions, are precisely the maps of a base isomorphism. -/
theorem recovery {S : Type u} {T : Type v} [DecidableEq S] [DecidableEq T]
    {k l : Nat} (hk : 0 < k) (hl : 0 < l)
    (s : Op S) (t : Op T) (a : S) (b : T)
    {f : Carrier S k → Carrier T l} {g : Carrier T l → Carrier S k}
    (h : isom (multiply s a k) (multiply t b l) f g) :
    k = l ∧ (2 ≤ k → ∃ (p : S → T) (q : T → S), isom s t p q ∧
      (∀ x, f (encode a k [x]) = encode b l [p x]) ∧
      (∀ y, g (encode b l [y]) = encode a k [q y])) := by
  have P := make s a hk
  have Q := make t b hl
  constructor
  · by_cases hc : 2 ≤ k ∨ 2 ≤ l
    · exact Alphabet.equality a b hc P Q h
    · omega
  · exact fun hc => Alphabet.recover a b (.inl hc) P Q h

/-- In the two-element constant magma every product of nonempty subsets
is the same singleton. A singleton and a nonsingleton are in one orbit. -/
theorem sharp :
    (∀ x y, Threshold.table x y = Threshold.ins [false]) ∧
    (∃ f, isom Threshold.table Threshold.table f f ∧
      f (Threshold.ins [true]) = Threshold.ins [false,true] ∧
      letter Threshold.ins (Threshold.ins [true]) ∧
      ¬letter Threshold.ins (Threshold.ins [false,true])) ∧
    ¬Threshold.canSee 1 ∧ ¬Threshold.fixedLetters 1 :=
  ⟨Threshold.powerTable.2, Threshold.noMark,
   Threshold.noDefinition, Threshold.noSymmetryRequirement⟩

/-- One three-element commutative semigroup already rules out rank one,
even when both that semigroup and the cap two are fixed. -/
theorem obstruction :
    (∀ x y, RankLower.s x y = RankLower.s y x) ∧
    (∀ x y z, RankLower.s (RankLower.s x y) z = RankLower.s x (RankLower.s y z)) ∧
    ∀ q : Sentence, (∀ x : Carrier RankLower.Sym 2,
      q.read (multiply RankLower.s RankLower.Sym.zero 2) (fun _ => x) ↔
        ∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0) → 2 ≤ q.depth :=
  ⟨RankLower.semigroup.1, RankLower.semigroup.2, RankLower.lower⟩

/-- The same rank-four formula works for every finite nonempty base.
The listing of the base never enters the syntax or its interpretation. -/
theorem finiteRecognition :
    ∃ φ : Sentence, φ.depth = 4 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
      ∀ (k : Nat), 2 ≤ k →
        ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
          (∃ L : List S, ∀ i, i ∈ L) →
          ∀ env : Nat → Carrier S k,
            (φ.read (multiply s a k) env ↔
             ∃ i, (env 0).val i = 1 ∧ ∀ j, j ≠ i → (env 0).val j = 0) :=
  RankFour.recognition

/-- Matching upper bound on the particular semigroup of obstruction. -/
theorem twoOnThree :
    ∃ φ : Sentence, φ.depth = 2 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
    ∀ x : Carrier RankLower.Sym 2,
      φ.read (multiply RankLower.s RankLower.Sym.zero 2) (fun _ => x) ↔
        ∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0 :=
  ⟨RankPair.test, RankPair.rankAndScope.1, RankPair.rankAndScope.2.1,
   RankPair.rankAndScope.2.2, RankPair.optimal.1⟩

/-- One formula covers the union of the six classes in the statement.
No translation or finite enumeration is named in the object language. -/
theorem rankFour :
    ∃ φ : Sentence, φ.depth = 4 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
      ∀ (k : Nat), 2 ≤ k →
        ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
          ((∀ t i j, s i t = s j t → i = j) ∨
           (∀ t i j, s t i = s t j → i = j) ∨
           (∃ t, ∃ L : List S, ∀ i, s i t ∈ L) ∨
           (∃ t, ∃ L : List S, ∀ i, s t i ∈ L) ∨
           (∃ e, ∀ i, s i e = i) ∨ (∃ e, ∀ i, s e i = i)) →
          ∀ env : Nat → Carrier S k,
            (φ.read (multiply s a k) env ↔
             ∃ i, (env 0).val i = 1 ∧ ∀ j, j ≠ i → (env 0).val j = 0) := by
  obtain ⟨φ,hφ,free,openVar,h⟩ := OneSide.recognition.{u}
  refine ⟨φ,hφ,free,openVar,?_⟩
  intro k hk S inst s a g
  apply h k hk S s a
  rcases g with r|l|r|l|r|l
  · exact Or.inl (Or.inr (Or.inl ⟨a,fun i _ => r i⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨a,fun i _ => l i⟩)))
  · exact Or.inl (Or.inl r)
  · exact Or.inl (Or.inr (Or.inr (Or.inl l)))
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr l)

/-- On the fixed semigroup with cc = c and every other product zero,
definition fails at cap one. The exact minimum is two at caps two and
three and one thereafter. Each upper bound uses one common formula.
RankJump.identifies quantifies over every assignment of variables. -/
theorem spectrum :
    (∀ q, ¬RankJump.identifies 1 q) ∧
    (∃ ψ : Sentence, ψ.depth = 2 ∧ ψ.scope [0] = true ∧ ψ.scope [] = false ∧
      ∀ k, 2 ≤ k → RankJump.identifies k ψ) ∧
    (∃ θ : Sentence, θ.depth = 1 ∧ θ.scope [0] = true ∧ θ.scope [] = false ∧
      ∀ k, 4 ≤ k → RankJump.identifies k θ) ∧
    ∀ k, 2 ≤ k → ∀ q, RankJump.identifies k q → (if k ≤ 3 then 2 else 1) ≤ q.depth :=
  RankJump.allCaps

#print axioms spectrum
#print axioms rankFour
#print axioms finiteRecognition
#print axioms twoOnThree
#print axioms recognition
#print axioms obstruction
#print axioms recovery
#print axioms sharp
end ToRecognizeOne

/-! Free variables and least ranks. The original syntax uses variable names.
An environment may be replaced by any other one agreeing on the free slots. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace H3.Oracle
open H3.Alphabet
universe u
variable {U : Type u} {m : Op U} {ρ σ : Nat → U} {I : List Nat}

theorem Term.coincidence (t : Term) (ok : t.holds I = true)
    (same : ∀ i ∈ I, ρ i = σ i) : t.value m ρ = t.value m σ := by
  induction t with
  | var i =>
    simp only [Term.holds,List.contains_iff] at ok
    exact same i ok
  | mul a b left right =>
    simp only [Term.holds,Bool.and_eq_true] at ok
    rw [Term.value,Term.value,left ok.1,right ok.2]

theorem insert_agree (n : Nat) (x : U) (same : ∀ i ∈ I, ρ i = σ i) :
    ∀ i ∈ n :: I, insertAt ρ n x i = insertAt σ n x i := by
  intro i h
  by_cases e : i = n
  · subst i; rw [binding,binding]
  · rw [other _ _ e,other _ _ e]
    exact same i ((List.mem_cons.mp h).resolve_left e)

theorem Sentence.coincidence (q : Sentence) (ok : q.scope I = true)
    (same : ∀ i ∈ I, ρ i = σ i) : q.read m ρ ↔ q.read m σ := by
  induction q generalizing I ρ σ with
  | eq a b =>
    simp only [scope,Bool.and_eq_true] at ok
    rw [read,read,a.coincidence ok.1 same,b.coincidence ok.2 same]
  | both p q left right =>
    simp only [scope,Bool.and_eq_true] at ok
    rw [read,read,left ok.1 same,right ok.2 same]
  | imp p q left right =>
    simp only [scope,Bool.and_eq_true] at ok
    rw [read,read,left ok.1 same,right ok.2 same]
  | neg q ih =>
    rw [scope] at ok
    rw [read,read,ih ok same]
  | all n q ih =>
    rw [scope] at ok
    rw [read,read]
    exact forall_congr' fun x => ih ok (insert_agree n x same)
  | some n q ih =>
    rw [scope] at ok
    rw [read,read]
    exact exists_congr fun x => ih ok (insert_agree n x same)

theorem Sentence.oneSlot (q : Sentence) (ok : q.scope [0] = true) (a : Nat → U) :
    q.read m a ↔ q.read m (fun _ => a 0) :=
  q.coincidence ok (fun _ hi => congrArg a (List.mem_singleton.mp hi))
#print axioms Term.coincidence
#print axioms Sentence.coincidence
#print axioms Sentence.oneSlot
end H3.Oracle

namespace RankJump
open H3.Alphabet H3.Oracle RankLower RankLower.Sym

def diagonal (k : Nat) (q : Sentence) : Prop :=
  ∀ x : Carrier Sym k, q.read (multiply s zero k) (fun _ => x) ↔
    ∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0

theorem diagonal_iff {k : Nat} {q : Sentence} (ok : q.scope [0] = true) :
    diagonal k q ↔ identifies k q := by
  constructor
  · intro h ρ
    exact (q.oneSlot ok ρ).trans (h _)
  · exact fun h x => h (fun _ => x)

/-- No restriction on free slots is needed for this negative statement.
Even if all free slots are read as the same input, the lower bounds hold. -/
theorem lowerDiagonal {k : Nat} (hk : 0 < k) (q : Sentence) (h : diagonal k q) :
    2 ≤ k ∧ (if k ≤ 3 then 2 else 1) ≤ q.depth := by
  have P := make s zero hk
  have H := fun x => (h x).trans (inWords hk x).symm
  by_cases low : k = 1
  · subst k
    exact (impossible P q H).elim
  have big : 2 ≤ k := by omega
  refine ⟨big,?_⟩
  split
  · rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
    · exact smallCaps P big cert2 validTwo coverTwo q H
    · exact smallCaps P big cert3 validThree coverThree q H
  · exact needOne P big (i:=zero) rfl q H
#print axioms diagonal_iff
#print axioms lowerDiagonal
end RankJump

namespace ToRecognizeOne
open H3.Oracle

/-- The formula is chosen after the cap and has exactly one free variable.
Its truth is required only on constant assignments, as in recognition. -/
theorem exactRank (k r : Nat) (hk : 0 < k) :
    (∃ q : Sentence, q.scope [0] = true ∧ q.scope [] = false ∧ q.depth ≤ r ∧
      RankJump.diagonal k q) ↔
      ((k = 2 ∨ k = 3) ∧ 2 ≤ r) ∨ (4 ≤ k ∧ 1 ≤ r) := by
  constructor
  · rintro ⟨q,_,_,d,h⟩
    obtain ⟨_,bound⟩ := RankJump.lowerDiagonal hk q h
    split at bound <;> omega
  · obtain ⟨_,⟨ψ,dψ,iψ,nψ,hψ⟩,⟨θ,dθ,iθ,nθ,hθ⟩,_⟩ := spectrum
    rintro (⟨_,_⟩ | ⟨g,_⟩)
    · exact ⟨ψ,iψ,nψ,by omega,(RankJump.diagonal_iff iψ).mpr (hψ k (by omega))⟩
    · exact ⟨θ,iθ,nθ,by omega,(RankJump.diagonal_iff iθ).mpr (hθ k g)⟩

#print axioms exactRank
end ToRecognizeOne

/-! The jump at four with no nested products. One existential quantifier
and one universal quantifier in parallel. No cap in the formula. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Flat
open H3.Alphabet H3.Oracle RankLower RankLower.Sym RankJump
universe u
variable {T : Type u} {m : Op T} {p : List Sym → T} {k : Nat}

def free (m : Op T) (x : T) : Prop := ∃ y, m x y = y ∧ m y y ≠ y
def check (m : Op T) (x : T) : Prop :=
  ∀ y, m x y = m x x → y ≠ x → m y y ≠ y → m y y = x

def test : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let xx := Term.mul x x
  let xy := Term.mul x y
  let yy := Term.mul y y
  .both (.some 1 (.both (.eq xy y) (.neg (.eq yy y))))
    (.all 1 (.imp (.eq xy xx) (.imp (.neg (.eq y x)) (.imp (.neg (.eq yy y)) (.eq yy x)))))

theorem parse (o : Op T) (env : Nat → T) :
    test.read o env ↔ free o (env 0) ∧ check o (env 0) := Iff.rfl

/-- A nonsingleton fixing a nonidempotent must have c-coordinate one. -/
theorem fixed {x y : V} (big : 2 ≤ org x + x.2.2) (e : mul k x y = y)
    (ne : mul k y y ≠ y) : x.2.2 = 1 := by
  have z : y.2.1 = 0 := (congrArg (fun r : V => r.2.1) e).symm
  have d : min k (org x * (org y + y.2.2) + x.2.2 * org y) = y.1 :=
    congrArg (fun r : V => r.1) e
  have g : min k (x.2.2 * y.2.2) = y.2.2 := congrArg (fun r : V => r.2.2) e
  have a : y.1 = 0 ∨ y.1 = k := by
    have low := Nat.mul_le_mul_right (org y) big
    rw [Nat.add_mul,Nat.two_mul] at low
    rw [Nat.mul_add] at d
    have : org y = y.1 := by simp [org,z]
    omega
  by_cases h : x.2.2 = 1
  · exact h
  have b : y.2.2 = 0 ∨ y.2.2 = k := by
    by_cases t : x.2.2 = 0
    · simp [t] at g
      omega
    have low := Nat.mul_le_mul_right y.2.2 (show 2 ≤ x.2.2 by omega)
    rw [Nat.two_mul] at low
    omega
  have Y : y = v y.1 y.2.2 := by simp [v,z.symm]
  exfalso
  apply ne
  exact (congrArg (fun t => mul k t t) Y).trans ((fixedFull k a b).trans Y.symm)

/-- Change the split of the non-c letters, or use [0,c] above saturation. -/
theorem rival (hk : 4 ≤ k) (x : V) (c1 : x.2.2 = 1) (big : 0 < org x) :
    ∃ y, adm k y ∧ mul k x y = mul k x x ∧ y ≠ x ∧ mul k y y ≠ y ∧ mul k y y ≠ x := by
  by_cases high : k ≤ org x
  · have h : k ≤ org x * (org x + 1) :=
      Nat.le_trans high (Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨v 1 1,by simp [adm,v];omega,?_,?_,?_,?_⟩
    · simp [mul,c1,v,org] at *
      omega
    · intro eq
      have := congrArg org eq
      simp [org,v] at this big high
      omega
    · simp [mul,org,v]
      omega
    · intro eq
      have := congrArg org eq
      simp [mul,org,v] at this high
      omega
  let n := org x
  let y : V := if x.2.1 = 0 then (0,n,1) else (n,0,1)
  have h : adm k y ∧ org y = org x ∧ y.2.2 = 1 ∧ y ≠ x := by
    unfold y n
    split <;> simp [adm,org,Prod.ext_iff] at * <;> omega
  have inc : org x < org (mul k y y) := by
    have t := Nat.le_mul_of_pos_right (org x) (show 0 < org x + 1 by omega)
    rw [mul,h.2.1,h.2.2.1,Nat.one_mul]
    simp only [org,v,Nat.add_zero] at *
    omega
  refine ⟨y,h.1,?_,h.2.2.2,fun e => ?_,fun e => ?_⟩
  · rw [mul,mul,h.2.1,h.2.2.1,c1]
  · rw [e,h.2.1] at inc
    omega
  · rw [e] at inc
    omega

theorem necessary (P : presents k s m p) (hk : 4 ≤ k) {x : T}
    (h : free m x) (u : check m x) : letter p x := by
  obtain ⟨y,e,g⟩ := h
  have live := admissible P x
  by_cases small : org (vec P x) + (vec P x).2.2 ≤ 1
  · have f := atoms P
    simp only [adm,org] at live small
    have possibilities : vec P x = v 1 0 ∨ vec P x = (0,1,0) ∨ vec P x = v 0 1 := by
      simp only [Prod.ext_iff,v]
      omega
    rcases possibilities with a|a|a
    · exact ⟨zero,unique P (f.1.trans a.symm)⟩
    · exact ⟨b,unique P (f.2.1.trans a.symm)⟩
    · exact ⟨c,unique P (f.2.2.trans a.symm)⟩
  have one : (vec P x).2.2 = 1 := by
    apply fixed (k:=k) (y:=vec P y) (by omega)
    · rw [← prod,e]
    · rw [← prod]
      exact fun q => g (unique P q)
  obtain ⟨⟨a,d,i⟩,hy,eq,diff,moves,miss⟩ := rival hk (vec P x) one (by omega)
  obtain ⟨z,hz⟩ := existsVec P hy
  have ZZ : vec P (m z z) = mul k (a,d,i) (a,d,i) := by rw [prod,hz]
  apply False.elim
  apply miss
  rw [← ZZ]
  apply congrArg (vec P)
  apply u z
  · exact unique P (by rw [prod,prod,hz,eq])
  · exact fun q => diff (hz.symm.trans (congrArg (vec P) q))
  · exact fun q => moves (ZZ.symm.trans ((congrArg (vec P) q).trans hz))

theorem sufficient (P : presents k s m p) (hk : 4 ≤ k) (i : Sym) :
    free m (p [i]) ∧ check m (p [i]) := by
  constructor
  · obtain ⟨y,hy⟩ := existsVec P (d:=2) (h:=0) (i:=0) (by simp [adm]; omega)
    refine ⟨y,unique P ?_,fun e => ?_⟩
    · rw [prod,hy]
      cases i <;> simp [mul,org,v,(atoms P).1,(atoms P).2.1,(atoms P).2.2] <;> omega
    · have h := congrArg (vec P) e
      rw [prod,hy] at h
      simp [mul,org,v] at h
      omega
  intro y eq diff ne
  have g : letter p (m (p [i]) y) := ⟨s i i,(P.one i i).symm.trans eq.symm⟩
  obtain ⟨j,rfl⟩ := ((P.singleProd (by omega) _ _).mp g).2
  rw [P.one] at ne ⊢
  rw [P.one,P.one] at eq
  have t := P.single eq
  cases i <;> cases j <;> first | rfl | exact (diff rfl).elim | exact (ne rfl).elim | contradiction | cases t

theorem recognizes (P : presents k s m p) (hk : 4 ≤ k) (env : Nat → T) :
    test.read m env ↔ letter p (env 0) := by
  rw [parse]
  exact ⟨fun h => necessary P hk h.1 h.2,by rintro ⟨i,h⟩; rw [← h]; exact sufficient P hk i⟩
#print axioms fixed
#print axioms rival
#print axioms parse
#print axioms recognizes
end Flat

/-! Two syntactic costs in addition to quantifier rank. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
namespace Economy
open H3.Alphabet H3.Oracle RankLower RankJump
universe u v
variable {T : Type u} {m : Op T} {p : List Sym → T} {k : Nat}

def ht : Term → Nat
  | .var _ => 0
  | .mul a b => max (ht a) (ht b) + 1

def height : Sentence → Nat
  | .eq a b => max (ht a) (ht b)
  | .neg q | .all _ q | .some _ q => height q
  | .both a b | .imp a b => max (height a) (height b)

/-- Counts of existential and universal quantifiers after propagating
negations inward, including through implications. -/
def polarity : Sentence → Nat × Nat
  | .eq _ _ => (0,0)
  | .neg q => ((polarity q).2,(polarity q).1)
  | .both a b => ((polarity a).1+(polarity b).1,(polarity a).2+(polarity b).2)
  | .imp a b => ((polarity a).2+(polarity b).1,(polarity a).1+(polarity b).2)
  | .some _ q => ((polarity q).1 + 1,(polarity q).2)
  | .all _ q => ((polarity q).1,(polarity q).2 + 1)

def cost : Sentence → Nat
  | .eq _ _ => 0
  | .neg q => cost q
  | .both a b | .imp a b => cost a + cost b
  | .some _ q | .all _ q => cost q + 1

theorem count (q : Sentence) :
    q.depth ≤ cost q ∧ cost q = (polarity q).1 + (polarity q).2 := by
  induction q <;> simp only [cost,polarity,Sentence.depth] <;> try omega
  exact ⟨Nat.le_refl _,trivial⟩

def namesT : Term → Bool
  | .var i => i < 2
  | .mul a b => namesT a && namesT b

def names : Sentence → Bool
  | .eq a b => namesT a && namesT b
  | .neg q => names q
  | .both a b | .imp a b => names a && names b
  | .some i q | .all i q => decide (i < 2) && names q

def shape (q : Sentence) (r n h : Nat) :=
  q.depth = r ∧ cost q = n ∧ height q = h ∧ names q = true ∧
  q.scope [0] = true ∧ q.scope [] = false

theorem flat : shape Flat.test 1 2 1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- A flat test for the exceptional letter b, on the whole class of
extensions satisfying RankPair.Laws. -/
def loose (m : Op T) (y : T) : Prop :=
  ∀ z, m y z ≠ y ∧ (m z z = m y y → ¬(z ≠ y ∧ z ≠ m y y))

def rootTest (i j : Nat) : Sentence :=
  let y := Term.var i
  let z := Term.var j
  let yy := Term.mul y y
  .all j (.both (.neg (.eq (.mul y z) y))
    (.imp (.eq (.mul z z) yy) (.neg (.both (.neg (.eq z y)) (.neg (.eq z yy))))))

def nested : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  .some 1 (.both (.eq (.mul x y) (.mul y y)) (rootTest 1 0))

theorem nestedShape : shape nested 2 2 1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

section Extension
open RankPair
variable {A : Type v} [DecidableEq A] {a d e : A} {r : Op A} {w : List A → T}

theorem looseIff (P : presents k r m w) (G : Laws r a d e) (hk : 2 ≤ k) (y : T) :
    loose m y ↔ y = w [d] := by
  constructor
  · intro h
    have t := collapse P G y
    have rr : m (m y (w [e])) (m y (w [e])) = m y y :=
      (t _).1.trans (t _).2
    have replace : m y (w [e]) = m y y :=
      Classical.byContradiction fun g => (h _).2 rr ⟨(h _).1,g⟩
    apply sole P G hk
    refine ⟨(h y).1,fun z => ⟨?_,(h z).2⟩⟩
    exact (t z).1.symm.trans (congrArg (fun u => m u z) replace)
  · rintro rfl z
    refine ⟨?_,((picked P G hk).2 z).2⟩
    intro eq
    have u := noB P G (w [d]) z
    rw [eq,P.atSingle,if_pos rfl] at u
    contradiction

theorem nestedRecognizes (P : presents k r m w) (G : Laws r a d e) (hk : 2 ≤ k)
    (env : Nat → T) : nested.read m env ↔ letter w (env 0) := by
  change (∃ y, m (env 0) y = m y y ∧ loose m y) ↔ _
  constructor
  · rintro ⟨y,h,g⟩
    rw [(looseIff P G hk _).mp g,P.one] at h
    exact ((P.singleProd hk _ _).mp ⟨_,h.symm⟩).1
  · rintro ⟨i,h⟩
    exact ⟨w [d],by rw [← h,P.one,P.one,G.rightB,G.rightB],(looseIff P G hk _).mpr rfl⟩
end Extension

/-- For a single universal quantifier it is useful to split on an
unquantified equation before choosing the clause for that quantifier. -/
def once (extra : Sentence) : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let xx := Term.mul x x
  let yy := Term.mul y y
  let xy := Term.mul x y
  let r := Sentence.both (.neg (.eq xy x))
    (.imp (.eq yy xx) (.neg (.both (.neg (.eq y x)) (.neg (.eq y xx)))))
  .all 1 (.both (.imp (.eq xx x) extra) (.imp (.neg (.eq xx x)) r))

def five : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let yy := Term.mul y y
  once (.imp (.eq (.mul x y) x) (.imp (.neg (.eq yy y)) (.eq yy x)))

def four : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let yy := Term.mul y y
  once (.imp (.eq (.mul x y) (.mul x yy)) (.eq yy (.mul y yy)))

theorem fiveShape : shape five 1 1 1 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem fourShape : shape four 1 1 2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem splitOnce (a : Sentence) (env : Nat → T) :
    (once a).read m env ↔
    (m (env 0) (env 0) = env 0 → ∀ y, a.read m (insertAt env 1 y)) ∧
    (m (env 0) (env 0) ≠ env 0 → loose m (env 0)) := by
  change (∀ y, (m (env 0) (env 0) = env 0 → a.read m (insertAt env 1 y)) ∧
    (m (env 0) (env 0) ≠ env 0 → m (env 0) y ≠ env 0 ∧
     (m y y = m (env 0) (env 0) → ¬ (y ≠ env 0 ∧ y ≠ m (env 0) (env 0))))) ↔ _
  exact ⟨fun h => ⟨fun e y => (h y).1 e,fun e y => (h y).2 e⟩,
    fun h y => ⟨fun e => h.1 e y,fun e => h.2 e y⟩⟩

open RankLower.Sym
theorem onceIff (P : presents k s m p) (hk : 2 ≤ k) (a : Sentence) (env : Nat → T)
    (criterion : m (env 0) (env 0) = env 0 →
      ((∀ y, a.read m (insertAt env 1 y)) ↔ letter p (env 0))) :
    (once a).read m env ↔ letter p (env 0) := by
  rw [splitOnce]
  by_cases idp : m (env 0) (env 0) = env 0
  · simp only [Ne,idp,not_true_eq_false,false_implies,true_implies,and_true]
    exact criterion idp
  · simp only [Ne,idp,false_implies,not_false_eq_true,true_implies,true_and,
      looseIff P RankPair.exampleLaws hk]
    constructor
    · exact fun h => ⟨b,h.symm⟩
    · rintro ⟨i,h⟩
      rw [← h] at idp ⊢
      rw [P.one] at idp
      cases i <;> first | rfl | exact (idp rfl).elim

/-- Here the extra condition is on idempotents only. -/
def cuts (m : Op T) (x : T) : Prop :=
  ∀ y, m x y = x → m y y ≠ y → m y y = x

theorem cutsFive (P : presents k s m p) (hk : 5 ≤ k) (x : T) (idp : m x x = x) :
    cuts m x ↔ letter p x := by
  constructor
  · intro h
    have idv : sq (mul k) (vec P x) = vec P x := by rw [sq,← prod,idp]
    obtain ⟨d,i,q⟩ := pure k (vec P x)
    have e := idv.symm.trans q
    have live := admissible P x
    rw [e] at idv live
    have force {a j : Nat} (ad : adm k (a,0,j)) (g : mul k (v d i) (a,0,j) = v d i)
        (bad : mul k (a,0,j) (a,0,j) ≠ (a,0,j)) (other : mul k (a,0,j) (a,0,j) ≠ v d i) :
        False := by
      obtain ⟨y,hy⟩ := existsVec P ad
      exact other (by rw [← e,← hy,← prod,h y (by apply unique P; rw [prod,e,hy,g])
        (fun eq => bad (by rw [← hy,← prod,eq]))])
    obtain ⟨a,b0⟩ := idem (by omega) idv
    simp [adm,v] at live
    rcases a with a|a|⟨a,g⟩
    · subst d
      rcases b0 with g|g|g
      · omega
      · exact ⟨c,unique P (by rw [e,g,(atoms P).2.2])⟩
      · subst i
        exfalso
        apply force (a:=0) (j:=2) <;> simp [adm,mul,org,v,Nat.mul_two] <;> omega
    · subst d
      exfalso
      rcases b0 with g|g|g
      · subst i
        apply force (a:=2) (j:=0) <;> simp [adm,mul,org,v,Nat.mul_two] <;> omega
      · subst i
        apply force (a:=1) (j:=1) <;> simp [adm,mul,org,v,Nat.mul_two] <;> omega
      · subst i
        apply force (a:=1) (j:=1) <;> simp [adm,mul,org,v,Nat.mul_two] <;> omega
    · exact ⟨zero,unique P (by rw [e,a,g,(atoms P).1])⟩
  · rintro ⟨i,rfl⟩ y eq ne
    by_cases hy : y = p [i]
    · rw [hy,idp]
    · exact (Flat.sufficient P (by omega) i).2 y (eq.trans idp.symm) hy ne

theorem fiveRecognizes (P : presents k s m p) (hk : 5 ≤ k) (env : Nat → T) :
    five.read m env ↔ letter p (env 0) :=
  onceIff P (by omega) _ env (cutsFive P hk _)
def cubic (m : Op T) (x : T) : Prop :=
  ∀ y, m x y = m x (m y y) → m y y = m y (m y y)

/-- This is the only finite step of the one-quantifier upper bound. -/
theorem cubicAtoms :
    ∀ a d i : Fin 5, ∀ j : Fin 2,
      let x := v j.val (1-j.val)
      let y : V := (a.val,d.val,i.val)
      mul 4 x y = mul 4 x (mul 4 y y) → mul 4 y y = mul 4 y (mul 4 y y) := by
  decide +kernel

theorem cubicFour (P : presents 4 s m p) (x : T) (idp : m x x = x) :
    cubic m x ↔ letter p x := by
  constructor
  · intro h
    have idv : sq (mul 4) (vec P x) = vec P x := by rw [sq,← prod,idp]
    obtain ⟨d,i,q⟩ := pure 4 (vec P x)
    have e := idv.symm.trans q
    have live := admissible P x
    rw [e] at idv live
    obtain ⟨y,hy⟩ := existsVec P (d:=1) (h:=0) (i:=1) (by unfold adm; decide)
    have notEq : mul 4 (v d i) (v 1 1) ≠ mul 4 (v d i) (mul 4 (v 1 1) (v 1 1)) := by
      intro g
      have u := congrArg (vec P) (h y (by apply unique P; rw [prod,prod,prod,e,hy];exact g))
      rw [prod,prod,prod,hy] at u
      exact (by decide : mul 4 (v 1 1) (v 1 1) ≠ mul 4 (v 1 1) (mul 4 (v 1 1) (v 1 1))) u
    obtain ⟨a,b0⟩ := idem (by decide) idv
    simp [adm,v] at live
    rcases a with a|a|⟨a,g⟩
    · subst d
      rcases b0 with g|g|g
      · omega
      · exact ⟨c,unique P (by rw [e,g,(atoms P).2.2])⟩
      · subst i; exact (notEq rfl).elim
    · subst d
      rcases b0 with g|g|g <;> subst i <;> exact (notEq rfl).elim
    · exact ⟨zero,unique P (by rw [e,a,g,(atoms P).1])⟩
  · rintro ⟨i,rfl⟩ y h
    have f := admissible P y
    have g := cubicAtoms ⟨_,Nat.lt_succ_of_le f.1⟩ ⟨_,Nat.lt_succ_of_le f.2.1⟩
      ⟨_,Nat.lt_succ_of_le f.2.2.1⟩
    have v0 := congrArg (vec P) h
    rw [prod,prod,prod] at v0
    apply unique P
    rw [prod,prod,prod]
    rw [P.one] at idp
    have ii := P.single idp
    cases i with
    | zero => rw [(atoms P).1] at v0;exact g 1 v0
    | b => contradiction
    | c => rw [(atoms P).2.2] at v0;exact g 0 v0

theorem fourRecognizes (P : presents 4 s m p) (env : Nat → T) :
    four.read m env ↔ letter p (env 0) :=
  onceIff P (by decide) _ env (cubicFour P _)

#print axioms cubicAtoms
#print axioms fourRecognizes
#print axioms count
#print axioms nestedShape
#print axioms nestedRecognizes
#print axioms flat
#print axioms fourShape
#print axioms fiveShape
#print axioms fiveRecognizes
end Economy

/-! One-way transfers between pointed structures. With flat = false
the tables of paired values are closed under all products, with no
limit on the depth of a term. With flat = true we test products of
the two original generators only. -/
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
namespace Economy
open H3.Alphabet H3.Oracle RankLower RankJump

namespace Charts
abbrev Point := V × V
def op (k l : Nat) (a z : Point) : Point := (mul k a.1 z.1, mul l a.2 z.2)
def seed (x y : Point) : Diagram := [x,y]

def graph (flat : Bool) (k l : Nat) (x y : Point) : Diagram :=
  let f := op k l
  let a := f y y
  let t := f a y
  let w := f a a
  let basic := [x,y,f x x,f x y,f y x,a]
  (if flat then basic else basic ++ [t,w,f x a,f x t,f x w]).eraseDups

def certified (flat : Bool) (k l : Nat) (x y : Point) : Bool :=
  let g := graph flat k l x y
  let src := if flat then seed x y else g
  live l y.2 &&
    (seed x y).all (fun a => g.contains a) &&
    (g.all fun a => g.all fun z => (a.1 == z.1) == (a.2 == z.2)) &&
    (src.all fun a => src.all fun z => g.contains (op k l a z))

structure Reply where
  targets : List V
  ids : List Nat

def Reply.play (r : Reply) (w : V) : V :=
  r.targets.getD (r.ids.getD (25*w.1 + 5*w.2.1 + w.2.2) 0) (0,0,0)

def Covers (flat : Bool) (l : Nat) (x : Point) (r : Reply) : Prop :=
  ∀ i j t : Fin 5, i.val+j.val+t.val = 0 ∨
    certified flat 4 l x ((i.val,j.val,t.val),r.play (i.val,j.val,t.val)) = true

def yes : Reply :=
  ⟨[(1,0,2),(1,0,3),(3,0,0),(5,0,0),(5,0,1),(5,0,2),(5,0,3)],
  [0,4,6,6,3,2,0,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,
   3,5,6,6,6,1,1,1,1,1,1,1,1,1,1,2,2,1,1,2,2,2,1,1,2,
   6,6,6,6,6,1,1,1,1,1,2,2,1,1,2,2,2,1,1,2,2,2,1,1,2,
   6,6,6,6,6,2,2,1,1,2,2,2,1,1,2,2,2,1,1,2,2,2,1,1,2,
   3,3,6,6,3,2,2,1,1,2,2,2,1,1,2,2,2,1,1,2,2,2,1,1,2]⟩

def no : Reply :=
  ⟨[(0,0,1),(0,0,5),(0,1,0),(1,0,0),(3,0,2),(4,0,1),(4,1,0),(5,0,0)],
  [0,0,2,2,3,5,4,6,6,6,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,
   1,4,6,6,6,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,
   6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,
   6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,
   7,1,6,6,7,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6,6,5,6,6,6]⟩

def flatYes : Reply :=
  ⟨[(0,0,1),(0,1,0),(1,0,0),(2,0,0),(2,0,1),(4,0,0),(4,0,1),(4,0,2)],
  [0,0,1,1,2,4,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,
   6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,
   7,1,1,1,1,1,1,1,1,1,3,1,1,1,1,3,1,1,1,1,3,1,1,1,1,
   7,1,1,1,1,3,1,1,1,1,3,1,1,1,1,3,1,1,1,1,3,1,1,1,1,
   5,2,1,1,2,3,1,1,1,1,3,1,1,1,1,3,1,1,1,1,3,1,1,1,1]⟩

def flatNo : Reply :=
  ⟨[(0,0,1),(0,0,4),(0,1,0),(1,0,0),(1,0,1),(3,1,0),(4,0,0)],
  [0,0,2,2,3,4,4,5,5,5,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,
   1,4,5,5,5,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,
   5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,
   5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,
   6,1,5,5,6,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5,5,4,5,5,5]⟩

-- Each row of a chart is checked separately.
private theorem fiveSlices (P : Fin 5 → Prop)
    (a : P ⟨0,by decide⟩) (b : P ⟨1,by decide⟩) (c : P ⟨2,by decide⟩)
    (d : P ⟨3,by decide⟩) (e : P ⟨4,by decide⟩) : ∀ i, P i := by
  intro i
  rcases i with ⟨_|_|_|_|_|m, hi⟩
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 5 m) hi)

theorem crossYes : Covers false 5 (v 0 1,v 5 1) yes := by
  unfold Covers
  apply fiveSlices
  all_goals decide +kernel
theorem crossNo : Covers false 5 (v 0 4,v 1 0) no := by
  unfold Covers
  apply fiveSlices
  all_goals decide +kernel
theorem shallowYes : Covers true 4 (v 1 0,v 4 1) flatYes := by
  unfold Covers
  apply fiveSlices
  all_goals decide +kernel
theorem shallowNo : Covers true 4 (v 0 4,v 1 0) flatNo := by
  unfold Covers
  apply fiveSlices
  all_goals decide +kernel

#print axioms crossYes
#print axioms crossNo
#print axioms shallowYes
#print axioms shallowNo
end Charts
end Economy

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
namespace Economy
open H3.Alphabet H3.Oracle RankLower RankJump
universe u v
variable {T : Type u} {U : Type v} {m : Op T} {n : Op U} {p : List Sym → T} {w : List Sym → U}
    {k l : Nat} {x : T} {y : U} {flat : Bool}

/-- One chosen move on the left has a reply on the right that works
for every quantifier-free matrix in the specified fragment. -/
def sim (flat : Bool) (m : Op T) (n : Op U) (x : T) (y : U) : Prop :=
  ∀ a, ∃ b, ∀ (i : Nat) (q : Sentence), q.depth = 0 → (flat = true → height q ≤ 1) →
    (q.read m (insertAt (fun _ => x) i a) ↔ q.read n (insertAt (fun _ => y) i b))

namespace Charts
variable {a t : Point} {e : Nat → T} {f : Nat → U}

theorem term (P : presents k s m p) (Q : presents l s n w)
    (ok : certified flat k l a t = true)
    (h : ∀ i, (vec P (e i),vec Q (f i)) ∈ seed a t)
    (r : Term) (hr : flat = true → ht r ≤ 1) :
    let z := (vec P (r.value m e),vec Q (r.value n f))
    z ∈ graph flat k l a t ∧ (ht r = 0 → z ∈ seed a t) := by
  simp only [certified,Bool.and_eq_true,List.all_eq_true,List.contains_iff] at ok
  induction r with
  | var i => exact ⟨ok.1.1.2 _ (h i),fun _ => h i⟩
  | mul r u g j =>
    rw [ht] at hr
    have left := g (by intro z;have := hr z;omega)
    have right := j (by intro z;have := hr z;omega)
    constructor
    · simp only [Term.value,prod]
      apply ok.2 (vec P (r.value m e),vec Q (r.value n f)) _ (vec P (u.value m e),vec Q (u.value n f))
      all_goals
        split
        · rename_i eq
          have small := hr eq
          first | exact left.2 (by omega) | exact right.2 (by omega)
        · first | exact left.1 | exact right.1
    · simp [ht]

theorem matrix (P : presents k s m p) (Q : presents l s n w)
    (ok : certified flat k l a t = true)
    (h : ∀ i, (vec P (e i),vec Q (f i)) ∈ seed a t)
    (q : Sentence) (hq : q.depth = 0) (u : flat = true → height q ≤ 1) :
    q.read m e ↔ q.read n f := by
  induction q with
  | eq r z =>
    rw [height] at u
    have v := (term P Q ok h r (by intro b; have := u b; omega)).1
    have g := (term P Q ok h z (by intro b; have := u b; omega)).1
    simp only [certified,Bool.and_eq_true,List.all_eq_true] at ok
    have eq := beq_iff_eq.mp (ok.1.2 _ v _ g)
    constructor
    · intro t
      apply unique Q
      apply beq_iff_eq.mp
      rw [← eq]
      exact beq_iff_eq.mpr (congrArg (vec P) t)
    · intro t
      apply unique P
      apply beq_iff_eq.mp
      rw [eq]
      exact beq_iff_eq.mpr (congrArg (vec Q) t)
  | both r z i j =>
    rw [Sentence.depth] at hq
    rw [height] at u
    exact and_congr (i (by omega) (by intro b;have := u b;omega))
      (j (by omega) (by intro b;have := u b;omega))
  | imp r z i j =>
    rw [Sentence.depth] at hq
    rw [height] at u
    exact imp_congr (i (by omega) (by intro b;have := u b;omega))
      (j (by omega) (by intro b;have := u b;omega))
  | neg q i => exact not_congr (i hq u)
  | some _ _ _ | all _ _ _ => rw [Sentence.depth] at hq;omega

theorem simulation (P : presents 4 s m p) (Q : presents l s n w) {r : Reply}
    (ok : Covers flat l (vec P x,vec Q y) r) : sim flat m n x y := by
  intro z
  have h := admissible P z
  have t := ok ⟨_,Nat.lt_succ_of_le h.1⟩ ⟨_,Nat.lt_succ_of_le h.2.1⟩
    ⟨_,Nat.lt_succ_of_le h.2.2.1⟩
  have cert : certified flat 4 l (vec P x,vec Q y) (vec P z,r.play (vec P z)) = true :=
    t.resolve_left (Nat.ne_of_gt h.2.2.2)
  have aux := cert
  simp only [certified,Bool.and_eq_true] at aux
  have liveR := aux.1.1.1
  have okR : adm l (r.play (vec P z)) := by unfold adm; exact of_decide_eq_true liveR
  obtain ⟨b,hb⟩ := existsVec Q okR
  change vec Q b = r.play (vec P z) at hb
  refine ⟨b,?_⟩
  intro i q d lim
  apply matrix P Q cert _ q d lim
  intro j
  unfold insertAt
  split <;> simp [seed,hb]

end Charts

theorem collapseTerm (idp : m x x = x) (t : Term) :
    t.value m (fun _ => x) = x := by
  induction t with
  | var => rfl
  | mul a b h g => rw [Term.value,h,g,idp]

/-- Positive and negative quantifiers are tracked separately. With no nesting
and only one polarity, truth transfers in one of the two directions. -/
theorem monotone (S : sim flat m n x y) (hx : m x x = x) (hy : n y y = y)
    (q : Sentence) (rank : q.depth ≤ 1) (sh : flat = true → height q ≤ 1) :
    ((polarity q).2 = 0 → q.read m (fun _ => x) → q.read n (fun _ => y)) ∧
    ((polarity q).1 = 0 → q.read n (fun _ => y) → q.read m (fun _ => x)) := by
  induction q with
  | eq t r =>
    simp only [Sentence.read,collapseTerm hx,collapseTerm hy]
    exact ⟨fun _ _ => trivial,fun _ _ => trivial⟩
  | neg a i =>
    have h := i rank sh
    exact ⟨fun p g u => g (h.2 p u),fun p g u => g (h.1 p u)⟩
  | both a b i j =>
    rw [Sentence.depth] at rank
    rw [height] at sh
    have l := i (by omega) (by intro t;have := sh t;omega)
    have r := j (by omega) (by intro t;have := sh t;omega)
    simp only [polarity,Sentence.read]
    exact ⟨fun _ h => ⟨l.1 (by omega) h.1,r.1 (by omega) h.2⟩,
      fun _ h => ⟨l.2 (by omega) h.1,r.2 (by omega) h.2⟩⟩
  | imp a b i j =>
    rw [Sentence.depth] at rank
    rw [height] at sh
    have l := i (by omega) (by intro t;have := sh t;omega)
    have r := j (by omega) (by intro t;have := sh t;omega)
    simp only [polarity,Sentence.read]
    exact ⟨fun _ h t => r.1 (by omega) (h (l.2 (by omega) t)),
      fun _ h t => r.2 (by omega) (h (l.1 (by omega) t))⟩
  | some i a _ =>
    rw [Sentence.depth] at rank
    simp only [polarity,Sentence.read]
    constructor
    · rintro _ ⟨z,g⟩
      obtain ⟨b,u⟩ := S z
      exact ⟨b,(u i a (by omega) sh).mp g⟩
    · intro p;omega
  | all i a _ =>
    rw [Sentence.depth] at rank
    simp only [polarity,Sentence.read]
    constructor
    · intro p;omega
    · intro _ g z
      obtain ⟨b,u⟩ := S z
      exact (u i a (by omega) sh).mpr (g b)
#print axioms Charts.simulation
#print axioms monotone
end Economy

/-! Exact quantifier counts. The cap may be fixed before the formula
or chosen afterwards. The distinction already matters for caps 4 and 5. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Economy
open H3.Alphabet H3.Oracle RankLower RankLower.Sym RankJump Charts
universe u v
variable {T : Type u} {U : Type v} {m : Op T} {n : Op U} {p : List Sym → T}
    {w : List Sym → U} {k l : Nat} {q : Sentence} {flat : Bool}

theorem idemCap (P : presents k s m p) (hk : 2 ≤ k) {x : T} {a i : Nat}
    (e : vec P x = v a i) (kind : (a = 0 ∧ i = k) ∨ (a = k ∧ i = 1)) :
    m x x = x ∧ ¬letter p x := by
  constructor
  · apply unique P
    rw [prod,e]
    rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fixedFull _ (.inl rfl) (.inr rfl)
    · exact upper (by simp [v,adm];omega)
  · rintro ⟨j,rfl⟩
    cases j <;> simp [(atoms P).1,(atoms P).2.1,(atoms P).2.2,v] at e <;> omega

def Correct (m : Op T) (p : List Sym → T) (q : Sentence) :=
  ∀ x, q.read m (fun _ => x) ↔ letter p x

theorem correct (hk : 0 < k) (H : identifies k q) :
    Correct (multiply s zero k) (encode zero k) q :=
  fun x => (H (fun _ => x)).trans (inWords hk x).symm

theorem obstruction (P : presents 4 s m p) (Q : presents l s n w) (hl : 2 ≤ l)
    (i : Sym) (ii : s i i = i) (j : V) (ij : vec P (p [i]) = j)
    (r t : Reply) (A : Covers flat l (j, v l 1) r) (B : Covers flat l (v 0 4,v 1 0) t)
    (f : Correct m p q) (g : Correct n w q)
    (d : q.depth ≤ 1) (lim : flat = true → height q ≤ 1) :
    0 < (polarity q).1 ∧ 0 < (polarity q).2 := by
  obtain ⟨X,hX⟩ := existsVec P (d:=0) (h:=0) (i:=4) (by unfold adm;decide)
  obtain ⟨Y,hY⟩ := existsVec Q (d:=l) (h:=0) (i:=1) (by simp [adm];omega)
  have a := idemCap P (by decide) (x:=X) (a:=0) (i:=4) hX (.inl ⟨rfl,rfl⟩)
  have b0 := idemCap Q hl (x:=Y) (a:=l) (i:=1) hY (.inr ⟨rfl,rfl⟩)
  have h : sim flat m n (p [i]) Y := by
    apply simulation P Q (r:=r)
    rw [ij,hY]
    exact A
  have e : sim flat m n X (w [zero]) := by
    apply simulation P Q (r:=t)
    rw [hX,(atoms Q).1]
    exact B
  constructor
  · apply Nat.pos_of_ne_zero
    intro u
    have t1 := (monotone e a.1 (Q.one zero zero) q d lim).2 u
    exact a.2 ((f X).mp (t1 ((g _).mpr ⟨zero,rfl⟩)))
  · apply Nat.pos_of_ne_zero
    intro u
    have t1 := (monotone h (by rw [P.one,ii]) b0.1 q d lim).1 u
    exact b0.2 ((g Y).mp (t1 ((f _).mpr ⟨i,rfl⟩)))

theorem bothSigns (h4 : identifies 4 q) (h5 : identifies 5 q) (rank : q.depth ≤ 1) :
    0 < (polarity q).1 ∧ 0 < (polarity q).2 := by
  have P := make s zero (by decide : 0 < 4)
  have Q := make s zero (by decide : 0 < 5)
  exact obstruction P Q (by decide) c rfl _ (atoms P).2.2 yes no crossYes crossNo
    (correct (by decide) h4) (correct (by decide) h5) rank (by simp)

theorem shallowSigns (h4 : identifies 4 q) (rank : q.depth ≤ 1) (short : height q ≤ 1) :
    0 < (polarity q).1 ∧ 0 < (polarity q).2 := by
  have P := make s zero (by decide : 0 < 4)
  exact obstruction P P (by decide) zero rfl _ (atoms P).1 flatYes flatNo shallowYes shallowNo
    (correct (by decide) h4) (correct (by decide) h4) rank (fun _ => short)

/-- No bound on term depth, Boolean structure, or the number of names. -/
theorem uniformLower (h4 : identifies 4 q) (h5 : identifies 5 q) : 2 ≤ cost q := by
  have a := count q
  by_cases u : 1 < q.depth
  · omega
  · have b0 := bothSigns h4 h5 (by omega)
    omega

theorem fourthTrade (h4 : identifies 4 q) (short : height q ≤ 1) : 2 ≤ cost q := by
  have a := count q
  by_cases u : 1 < q.depth
  · omega
  · have b0 := shallowSigns h4 (by omega) short
    omega

theorem allTwo (hk : 2 ≤ k) : identifies k nested := by
  have pos : 0 < k := by omega
  exact fun env => (nestedRecognizes (make s zero pos) RankPair.exampleLaws hk env).trans
    (inWords pos _)

theorem allFour (hk : 4 ≤ k) : identifies k Flat.test := by
  have pos : 0 < k := by omega
  exact fun env => (Flat.recognizes (make s zero pos) hk env).trans (inWords pos _)

theorem atFour : identifies 4 four := fun env =>
  (fourRecognizes (make s zero (by decide : 0 < 4)) env).trans (inWords (by decide) _)

theorem allFive (hk : 5 ≤ k) : identifies k five := by
  have pos : 0 < k := by omega
  exact fun env => (fiveRecognizes (make s zero pos) hk env).trans (inWords pos _)

def fits (k r n h : Nat) : Prop :=
  ∃ q : Sentence, q.scope [0] = true ∧ q.scope [] = false ∧ q.depth ≤ r ∧
    cost q ≤ n ∧ height q ≤ h ∧ identifies k q

def fitsFrom (k r n h : Nat) : Prop :=
  ∃ q : Sentence, q.scope [0] = true ∧ q.scope [] = false ∧ q.depth ≤ r ∧
    cost q ≤ n ∧ height q ≤ h ∧ ∀ l, k ≤ l → identifies l q

theorem under {r n0 h r' n' h' : Nat} (a : shape q r n0 h)
    (R : r ≤ r') (N : n0 ≤ n') (H : h ≤ h') :
    q.scope [0] = true ∧ q.scope [] = false ∧ q.depth ≤ r' ∧ cost q ≤ n' ∧ height q ≤ h' := by
  obtain ⟨e,f,g,_,i,j⟩ := a
  exact ⟨i,j,by omega,by omega,by omega⟩

#print axioms bothSigns
#print axioms shallowSigns
#print axioms uniformLower
#print axioms fourthTrade
#print axioms allTwo
#print axioms allFour
#print axioms atFour
#print axioms allFive
end Economy

/-! Complete trade-offs on the fixed three-element semigroup. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Economy
open H3.Alphabet H3.Oracle RankLower RankJump
universe u
variable {T : Type u} {m : Op T} {x y : T} {env ρ : Nat → T}
   {k r n h : Nat} {q : Sentence}

section Necessity

theorem noOp (env : Nat → T) (m n : Op T) (q : Sentence) (z : height q = 0) :
    q.read m env ↔ q.read n env := by
  induction q generalizing env with
  | eq a b =>
    rw [height] at z
    cases a <;> cases b <;> simp [ht] at z <;> rfl
  | both p q a b =>
    rw [height] at z
    exact and_congr (a env (by omega)) (b env (by omega))
  | imp p q a b =>
    rw [height] at z
    exact imp_congr (a env (by omega)) (b env (by omega))
  | neg p a => exact not_congr (a env z)
  | all i p a => exact forall_congr' (fun t => a (insertAt env i t) z)
  | some i p a => exact exists_congr (fun t => a (insertAt env i t) z)

theorem noOpSame (x y : T) (m : Op T) (q : Sentence) (z : height q = 0) :
    q.read m (fun _ => x) ↔ q.read m (fun _ => y) := by
  classical
  let f (a : T) := if a=x then y else if a=y then x else a
  have twice : ∀ a, f (f a) = a := by
    intro a
    unfold f
    by_cases h : x=y
    · subst y;split <;> simp_all
    by_cases e : a=x
    · subst a;simp [Ne.symm h]
    by_cases d : a=y
    · subst a;simp [Ne.symm h]
    simp [e,d]
  let left : Op T := fun a _ => a
  have g : isom left left f f := ⟨twice,twice,fun _ _ => rfl⟩
  rw [noOp _ m left _ z,noOp (fun _ => y) m left _ z]
  have eq := H3.Threshold.preserves g q (fun _ => x)
  rw [show f x = y by simp [f]] at eq
  exact eq

def usesT (j : Nat) : Term → Bool
  | .var i => i == j
  | .mul a b => usesT j a && usesT j b

/-- Only occurrences in terms count. Redundant binders may have any name. -/
def uses (j : Nat) : Sentence → Bool
  | .eq a b => usesT j a && usesT j b
  | .both p q | .imp p q => uses j p && uses j q
  | .neg p | .all _ p | .some _ p => uses j p

theorem evalAt {j : Nat} (t : Term) (a : usesT j t = true) (env : Nat → T) :
    t.value m env = t.value m (fun _ => env j) := by
  induction t with
  | var i =>
    simp only [usesT,beq_iff_eq] at a
    subst i;rfl
  | mul x y p q =>
    simp only [usesT,Bool.and_eq_true] at a
    rw [Term.value,Term.value,p a.1,q a.2]

theorem insertRel {j : Nat}
    (base : env j = ρ j ∨ (m (env j) (env j) = env j ∧ m (ρ j) (ρ j) = ρ j))
    (i : Nat) (v : T) : insertAt env i v j = insertAt ρ i v j ∨
      (m (insertAt env i v j) (insertAt env i v j) = insertAt env i v j ∧
       m (insertAt ρ i v j) (insertAt ρ i v j) = insertAt ρ i v j) := by
  by_cases e : j=i
  · subst i;simp [binding]
  · rw [other _ _ e,other _ _ e]
    exact base

theorem oneNameSame {j : Nat} (q : Sentence) (a : uses j q = true)
    (base : env j = ρ j ∨ (m (env j) (env j) = env j ∧ m (ρ j) (ρ j) = ρ j)) :
    q.read m env ↔ q.read m ρ := by
  induction q generalizing env ρ with
  | eq t u =>
    simp only [uses,Bool.and_eq_true] at a
    rw [Sentence.read,Sentence.read,evalAt t a.1 env,evalAt u a.2 env,
        evalAt t a.1 ρ,evalAt u a.2 ρ]
    rcases base with e|⟨l,r⟩
    · rw [e]
    · simp only [collapseTerm l,collapseTerm r]
  | both p q u v =>
    simp only [uses,Bool.and_eq_true] at a
    exact and_congr (u a.1 base) (v a.2 base)
  | imp p q u v =>
    simp only [uses,Bool.and_eq_true] at a
    exact imp_congr (u a.1 base) (v a.2 base)
  | neg p u => exact not_congr (u a base)
  | all i p u => exact forall_congr' (fun v => u a (insertRel base i v))
  | some i p u => exact exists_congr (fun v => u a (insertRel base i v))

open RankLower.Sym

theorem basic (hk : 2 ≤ k) (good : identifies k q) :
    1 ≤ height q ∧ (∀ j, uses j q = false) := by
  have pos : 0 < k := by omega
  have P := make s zero pos
  have H := correct pos good
  obtain ⟨y,hy⟩ := existsVec P (d:=0) (h:=0) (i:=k) (by simp [adm];omega)
  obtain ⟨idp,bad⟩ := idemCap P hk (x:=y) (a:=0) (i:=k) hy (.inl ⟨rfl,rfl⟩)
  let x := encode zero k [zero]
  let m := multiply s zero k
  have p0 : m x x = x := P.one zero zero
  have ne : ¬ (q.read m (fun _ => x) ↔ q.read m (fun _ => y)) :=
    fun d => bad ((H _).mp (d.mp ((H _).mpr ⟨zero,rfl⟩)))
  constructor
  · apply Nat.pos_of_ne_zero
    intro z;exact ne (noOpSame x y m q z)
  · intro j
    cases e : uses j q
    · rfl
    · exact (ne (oneNameSame q e (.inr ⟨p0,idp⟩))).elim
end Necessity

theorem obtainFits (a : shape q r n h) (u : identifies k q)
    {r' n' h'} (R : r ≤ r') (N : n ≤ n') (H : h ≤ h') : fits k r' n' h' := by
  obtain ⟨i,j,t,p,f⟩ := under a R N H
  exact ⟨q,i,j,t,p,f,u⟩

theorem obtainFrom (a : shape q r n h) (u : ∀ l, k ≤ l → identifies l q)
    {r' n' h'} (R : r ≤ r') (N : n ≤ n') (H : h ≤ h') : fitsFrom k r' n' h' := by
  obtain ⟨i,j,t,p,f⟩ := under a R N H
  exact ⟨q,i,j,t,p,f,u⟩

/-- Exact region when the cap is given first. -/
theorem fixedCap (k r n h : Nat) (hk : 0 < k) :
    fits k r n h ↔ 1 ≤ h ∧
    (((k = 2 ∨ k = 3) ∧ 2 ≤ r ∧ 2 ≤ n) ∨
     (k = 4 ∧ 1 ≤ r ∧ 1 ≤ n ∧ (2 ≤ h ∨ 2 ≤ n)) ∨
     (5 ≤ k ∧ 1 ≤ r ∧ 1 ≤ n)) := by
  constructor
  · rintro ⟨p,_,_,d,u,v,g⟩
    have big : 2 ≤ k := by
      by_cases a : k = 1
      · subst k;exact (ToRecognizeOne.spectrum.1 _ g).elim
      omega
    have ns := (basic big g).1
    have lo := ToRecognizeOne.spectrum.2.2.2 k big _ g
    have num := (count p).1
    have ex : k = 4 → height p ≤ 1 → 2 ≤ cost p := by
      rintro rfl h0
      exact fourthTrade g h0
    split at lo <;> omega
  · rintro ⟨s0,⟨b0,a,c0⟩|⟨rfl,a,c0,d⟩|⟨b0,a,c0⟩⟩
    · exact obtainFits nestedShape (allTwo (by omega)) a c0 s0
    · rcases d with f|f
      · exact obtainFits fourShape atFour a c0 f
      · exact obtainFits flat (allFour (by decide)) a f s0
    · exact obtainFits fiveShape (allFive b0) a c0 s0

/-- Exact region when the same formula has to work at every cap ≥ k. -/
theorem uniformCaps (k r n h : Nat) (hk : 0 < k) :
    fitsFrom k r n h ↔ 1 ≤ h ∧
    (((k = 2 ∨ k = 3) ∧ 2 ≤ r ∧ 2 ≤ n) ∨
     (k = 4 ∧ 1 ≤ r ∧ 2 ≤ n) ∨
     (5 ≤ k ∧ 1 ≤ r ∧ 1 ≤ n)) := by
  constructor
  · rintro ⟨p,a,b0,d,u,v,g⟩
    have fixed := (fixedCap k r n h hk).mp ⟨p,a,b0,d,u,v,g k (by omega)⟩
    have extra : k = 4 → 2 ≤ n := by
      intro e
      exact Nat.le_trans (uniformLower (g _ (by omega)) (g _ (by omega))) u
    omega
  · rintro ⟨s0,⟨b0,a,c0⟩|⟨rfl,a,c0⟩|⟨b0,a,c0⟩⟩
    · exact obtainFrom nestedShape (fun l hl => allTwo (by omega)) a c0 s0
    · exact obtainFrom flat (fun _ => allFour) a c0 s0
    · exact obtainFrom fiveShape (fun l hl => allFive (by omega)) a c0 s0

#print axioms basic
#print axioms fixedCap
#print axioms uniformCaps
end Economy

/-! The exact claims in the optional one-page version. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Economy
open H3.Alphabet H3.Oracle RankLower RankJump

def works (I : Nat → Prop) (q : Sentence) :=
  q.scope [0] = true ∧ q.scope [] = false ∧ ∀ k, I k → identifies k q

/-- A joint witness attains both separate minima, with a lower bound
against every other one-variable formula on the specified set of caps. -/
def best (I : Nat → Prop) (r n : Nat) (q : Sentence) :=
  works I q ∧ q.depth = r ∧ cost q = n ∧
  ∀ p : Sentence, works I p → r ≤ p.depth ∧ n ≤ cost p

theorem minimalTwo (k : Nat) (hk : k = 2 ∨ k = 3) :
    best (fun l => l = k) 2 2 nested := by
  refine ⟨⟨rfl,rfl,fun _ hl => allTwo (by change _ = k at hl;omega)⟩,rfl,rfl,?_⟩
  intro p h
  have lo := ToRecognizeOne.spectrum.2.2.2 k (by omega) p (h.2.2 k rfl)
  have := (count p).1
  split at lo <;> omega

theorem minimalOne (k : Nat) (hk : 4 ≤ k) :
    best (fun l => l = k) 1 1 (if k = 4 then four else five) := by
  have lo (p) (h : works (fun l => l = k) p) : 1 ≤ p.depth ∧ 1 ≤ cost p := by
    have d := ToRecognizeOne.spectrum.2.2.2 k (by omega) p (h.2.2 k rfl)
    have := (count p).1
    split at d <;> omega
  split
  · rename_i e
    subst k
    exact ⟨⟨rfl,rfl,by rintro _ rfl;exact atFour⟩,rfl,rfl,lo⟩
  · exact ⟨⟨rfl,rfl,by rintro _ rfl;exact allFive (by omega)⟩,rfl,rfl,lo⟩

theorem jointly (I : Nat → Prop) (low : ∀ k, I k → 4 ≤ k) (a : I 4) (b5 : I 5) :
    best I 1 2 Flat.test := by
  refine ⟨⟨rfl,rfl,fun k h => allFour (low k h)⟩,rfl,rfl,?_⟩
  intro p h
  exact ⟨ToRecognizeOne.spectrum.2.2.2 4 (by decide) p (h.2.2 _ a),
    uniformLower (h.2.2 _ a) (h.2.2 _ b5)⟩

theorem printed {T : Type _} (m : Op T) (env : Nat → T) :
    Flat.test.read m env ↔
    (∃ y, m (env 0) y = y ∧ y ≠ m y y) ∧
    ∀ y, m (env 0) y = m (env 0) (env 0) →
      y = env 0 ∨ m y y = y ∨ m y y = env 0 := by
  rw [Flat.parse]
  apply and_congr
  · exact exists_congr fun _ => and_congr Iff.rfl ne_comm
  · constructor
    · intro h y e
      by_cases t : y = env 0
      · exact Or.inl t
      by_cases u : m y y = y
      · exact Or.inr (Or.inl u)
      exact Or.inr (Or.inr (h y e t u))
    · intro h y e t u
      exact ((h y e).resolve_left t).resolve_left u

end Economy

namespace ToRecognizeOne
open Economy

/-- The two minima at every cap ≥ 2 and the two uniform ranges.
The latter two witnesses have exactly the displayed meaning, by
Economy.printed. -/
theorem quantifiers :
    (∀ k, k = 2 ∨ k = 3 → best (fun l => l = k) 2 2 nested) ∧
    (∀ k, 4 ≤ k → best (fun l => l = k) 1 1 (if k = 4 then four else five)) ∧
    best (fun k => k = 4 ∨ k = 5) 1 2 Flat.test ∧
    best (fun k => 4 ≤ k) 1 2 Flat.test :=
  ⟨minimalTwo,minimalOne,jointly _ (by intros;omega) (.inl rfl) (.inr rfl),
    jointly _ (fun _ h => h) (by decide) (by decide)⟩

#print axioms Economy.printed
#print axioms quantifiers

/-- One and the same two-quantifier formula is optimal for the two caps together. -/
theorem joint23 :
    Economy.best (fun k => k = 2 ∨ k = 3) 2 2 Economy.nested := by
  have h₂ := ToRecognizeOne.quantifiers.1 2 (Or.inl rfl)
  have h₃ := ToRecognizeOne.quantifiers.1 3 (Or.inr rfl)
  refine ⟨⟨h₂.1.1, h₂.1.2.1, ?_⟩, h₂.2.1, h₂.2.2.1, ?_⟩
  · intro k hk
    rcases hk with rfl | rfl
    · exact h₂.1.2.2 2 rfl
    · exact h₃.1.2.2 3 rfl
  · intro p hp
    exact h₂.2.2.2 p ⟨hp.1, hp.2.1, fun l hl => hp.2.2 l (Or.inl hl)⟩

#print axioms joint23
end ToRecognizeOne

/-! A rank-two test separating idempotent letters from full multiples of
a right unit. There is no left-unit axiom and no associativity axiom. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Short
open H3.Alphabet H3.Oracle
universe u v
variable {A : Type u} [DecidableEq A] {T : Type v} {k : Nat}
    {p : List A → T} {s : Op A} {m : Op T} {e : A}

def mark (m : Op T) (f : T) : Prop :=
  ∃ t, m f t ≠ f ∧ m (m f t) t = m f t ∧ ∀ y, m y t = m f t → m f y = y

theorem scale (P : presents k s m p) (er : ∀ a, s a e = a) (y : T) :
    m y (P.fill (p [e])) = P.fill y := by
  rw [← P.center.right]
  apply congrArg P.fill
  refine P.casesAdd (fun u => m u (p [e]) = u) ?_ ?_ y
  · intro i; rw [P.one,er]
  · intro u v a b; rw [P.distR,a,b]

theorem marked (P : presents k s m p) (hk : 2 ≤ k) (er : ∀ a, s a e = a) {a : A}
    (idem : m (p [a]) (p [a]) = p [a]) : mark m (p [a]) := by
  refine ⟨P.fill (p [e]),?_,?_,?_⟩
  · rw [scale P er]; exact P.filledSingle hk _
  · rw [scale P er,scale P er,P.fillTwice]
  intro y eq
  rw [scale P er,scale P er] at eq
  suffices ∀ u, P.below u (p [a]) → m (p [a]) u = u from this y (P.fillMono eq)
  intro u
  refine P.casesAdd (fun z => P.below z (p [a]) → m (p [a]) z = z) ?_ ?_ u
  · intro j h
    rw [← P.singleBack (h _ (P.unitPos j))]
    exact idem
  · intro v w hv hw h
    rw [P.distL,hv (fun i hi => h _ ((P.partMem _ _ i).mpr (.inl hi))),
        hw (fun i hi => h _ ((P.partMem _ _ i).mpr (.inr hi)))]

/-- The obstruction needs no unit at all. -/
theorem unmarked (P : presents k s m p) (hk : 2 ≤ k) (e : A) :
    ¬ mark m (P.fill (p [e])) := by
  rintro ⟨t,ne,fixed,rigid⟩
  let f := P.fill (p [e])
  let h := m f t
  have sat (v : T) : P.fill (m f v) = m f v := by
    unfold f
    rw [← P.center.left,P.fillTwice]
  obtain ⟨a,ae,pos⟩ : ∃ a, a ≠ e ∧ 0 < P.atN h a := by
    apply Classical.byContradiction
    intro bad
    have only (a) (ha : 0 < P.atN h a) : a = e := Classical.byContradiction fun g => bad ⟨a,g,ha⟩
    obtain ⟨i,hi⟩ := P.pos h
    apply ne
    rw [← sat t]
    apply P.fillEq
    intro j
    constructor
    · intro hj
      rw [only j hj]
      exact P.unitPos e
    · intro hj
      rw [← P.singleBack hj,← only i hi]
      exact hi
  have inc : P.below (m (p [a]) t) h := by
    intro j hj
    change 0 < P.atN (m (p [a]) t) j at hj
    obtain ⟨b,hb,eq⟩ := (P.inLeft a t j).mp hj
    have hv := (P.inProd h t j).mpr ⟨a,pos,b,hb,eq⟩
    change m h t = h at fixed
    rwa [fixed] at hv
  let y := P.add (p [a]) f
  have hit : m y t = h := by
    unfold y
    rw [P.distR]
    exact P.toFull inc (sat t)
  have full := sat y
  rw [show m f y = y from rigid y hit] at full
  have one : P.atN y a = 1 := by
    unfold y f
    rw [P.addN,P.filled,P.atSingle,P.atSingle,if_pos rfl,if_neg (Ne.symm ae)]
    simp
    omega
  have z := P.filled y a
  rw [full,one,if_pos (by decide)] at z
  omega

#print axioms marked
#print axioms unmarked
end Short
end

/-! One rank-three formula for the union of the two one-sided unit classes.
No identity is named in the language. No associativity is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
noncomputable section
namespace Short
open H3.Alphabet H3.Oracle
universe u v
variable {A : Type u} [DecidableEq A] {T : Type v} {k : Nat}
    {p : List A → T} {s : Op A} {m : Op T} {e : A}

def action (m : Op T) (x : T) : Prop :=
  ∃ f, ¬mark m f ∧ m f f = f ∧
    (∀ a b, m (m a b) f = m a (m b f)) ∧
    (∀ u, InRow m x u ↔ InRow m x (m u f))

theorem reflect (P : presents k s m p) (hk : 2 ≤ k) (h : OneSide.hasUnit m) :
    OneSide.hasUnit s := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨a,_⟩ := P.pos v
  obtain ⟨b,rfl⟩ := ((P.singleProd hk _ _).mp (show letter p (m (p [a]) v) from
    ⟨_,(hv _).symm⟩)).2
  exact ⟨b,fun i => P.single ((P.one i b).symm.trans (hv _))⟩

theorem passes (P : presents k s m p) (hk : 2 ≤ k) (i : A) (er : ∀ a, s a e = a) :
    action m (p [i]) := by
  refine ⟨P.fill (p [e]),unmarked P hk e,?_,?_,?_⟩
  · rw [scale P er,P.fillTwice]
  · intro u v; rw [scale P er,scale P er,P.center.right]
  · intro u
    rw [scale P er]
    exact ⟨fun w => P.center.row w,fun w => P.rowDown w (fun j hj => (P.fillMem _ j).mpr hj)⟩

theorem only (P : presents k s m p) (hk : 2 ≤ k) {x : T} (er : ∀ a, s a e = a) (h : action m x) :
    letter p x := by
  obtain ⟨f,neg,idp,op,rows⟩ := h
  have big : ¬letter p f := by
    rintro ⟨a,rfl⟩
    exact neg (marked P hk er idp)
  obtain ⟨a,satA⟩ := OneSide.saturated P hk f big idp op
  apply RankFive.only P hk
  refine ⟨a,?_⟩
  intro y z hy down eq
  obtain ⟨l,r,gl,gr,same,_⟩ := twins P a down eq
  have sameF : m l (m (p [a]) f) = m r (m (p [a]) f) := by
    calc
      _ = m l (P.fill (m (p [a]) f)) := by rw [satA]
      _ = m r (P.fill (m (p [a]) f)) := by
        rw [← P.center.right,← P.center.right,P.center.left,P.center.left,P.fillEq same]
      _ = _ := by rw [satA]
  apply (rows z).mpr
  rw [← gr,op,← sameF,← op,gl]
  exact (rows y).mp hy

def markSyntax : Sentence :=
  let f := Term.var 2
  let t := Term.var 3
  let y := Term.var 4
  let ft := Term.mul f t
  .some 3 (.both (.neg (.eq ft f)) (.both (.eq (.mul ft t) ft)
    (.all 4 (.imp (.eq (.mul y t) ft) (.eq (.mul f y) y)))))

def syntaxR : Sentence :=
  let x := Term.var 0
  let f := Term.var 2
  let u := Term.var 3
  let b := Term.var 4
  let nucleus := Sentence.all 3 (.all 4
    (.eq (.mul (.mul u b) f) (.mul u (.mul b f))))
  let first := Sentence.some 4 (.eq (.mul x b) u)
  let last := Sentence.some 4 (.eq (.mul x b) (.mul u f))
  let rows := Sentence.all 3 (.both (.imp first last) (.imp last first))
  .some 2 (.both (.neg markSyntax) (.both (.eq (.mul f f) f) (.both nucleus rows)))

theorem parse (op : Op T) (env : Nat → T) :
    syntaxR.read op env ↔ action op (env 0) := by
  unfold action
  simp only [iff_iff_implies_and_implies]
  exact ⟨fun h => h,fun h => h⟩

def guarded : Sentence := .imp OneSide.unitSyntax syntaxR

theorem sound (P : presents k s m p) (hk : 2 ≤ k) (env : Nat → T) :
    guarded.read m env ↔ (OneSide.hasUnit s → letter p (env 0)) := by
  change (OneSide.hasUnit m → syntaxR.read m env) ↔ _
  rw [parse]
  constructor
  · rintro g ⟨e,er⟩
    exact only P hk er (g (OneSide.liftUnit P ⟨e,er⟩))
  · intro g h
    obtain ⟨i,hi⟩ := g (reflect P hk h)
    obtain ⟨e,er⟩ := reflect P hk h
    rw [← hi]
    exact passes P hk i er

def test : Sentence := .both guarded (BothSides.mirror guarded)

theorem three : test.depth = 3 ∧ test.scope [0] = true ∧ test.scope [] = false :=
  ⟨rfl,rfl,rfl⟩

theorem recognize (P : presents k s m p) (hk : 2 ≤ k)
    (h : OneSide.hasUnit s ∨ OneSide.hasUnit (BothSides.rev s)) (env : Nat → T) :
    test.read m env ↔ letter p (env 0) := by
  change (guarded.read m env ∧ (BothSides.mirror guarded).read m env) ↔ _
  rw [BothSides.interpretation,sound P hk,sound (BothSides.opposite P) hk]
  exact ⟨fun z => h.elim z.1 z.2,fun z => ⟨fun _ => z,fun _ => z⟩⟩

theorem recognition :
    ∃ q : Sentence, q.depth = 3 ∧ q.scope [0] = true ∧ q.scope [] = false ∧
    ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
      ((∃ e, ∀ i, s i e = i) ∨ (∃ e, ∀ i, s e i = i)) →
      ∀ env : Nat → Carrier S k,
        (q.read (multiply s a k) env ↔
          ∃ i, (env 0).val i = 1 ∧ ∀ j, j ≠ i → (env 0).val j = 0) := by
  refine ⟨test,three.1,three.2.1,three.2.2,?_⟩
  intro n hn S inst op a H env
  have P := make op a (show 0 < n by omega)
  have val (x : Carrier S n) : P.atN x = x.val := by
    obtain ⟨l,hl,rfl⟩ := P.2.1 x
    funext i
    rw [P.eval hl,enc _ _ _ hl]
    rfl
  rw [recognize P hn H,numbers P,val]

#print axioms reflect
#print axioms three
#print axioms recognize
#print axioms recognition
end Short
end

/-! A seven-element finite commutative monoid. Extend {0,b,c} by the four
powers 1,r,r^2,r^3, with r^4=r^3. All four act as the identity on the
three old letters. Coordinates below are derived from the multiset model. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
namespace Seven
open H3.Alphabet H3.Oracle
universe u

inductive I where | z | b | c | e | r | q | d deriving DecidableEq
open I

def s : Op I
  | z,z => z
  | z,b => z
  | z,c => z
  | z,e => z
  | z,r => z
  | z,q => z
  | z,d => z
  | b,z => z
  | b,b => z
  | b,c => z
  | b,e => b
  | b,r => b
  | b,q => b
  | b,d => b
  | c,z => z
  | c,b => z
  | c,c => c
  | c,e => c
  | c,r => c
  | c,q => c
  | c,d => c
  | e,z => z
  | e,b => b
  | e,c => c
  | e,e => e
  | e,r => r
  | e,q => q
  | e,d => d
  | r,z => z
  | r,b => b
  | r,c => c
  | r,e => r
  | r,r => q
  | r,q => d
  | r,d => d
  | q,z => z
  | q,b => b
  | q,c => c
  | q,e => q
  | q,r => d
  | q,q => d
  | q,d => d
  | d,z => z
  | d,b => b
  | d,c => c
  | d,e => d
  | d,r => d
  | d,q => d
  | d,d => d

theorem monoid : (∀ a j, s a j = s j a) ∧
    (∀ a j l, s (s a j) l = s a (s j l)) ∧ (∀ a, s a e = a ∧ s e a = a) := by
  refine ⟨?_,?_,?_⟩
  · intro a j; cases a <;> cases j <;> rfl
  · intro a j l; cases a <;> cases j <;> cases l <;> rfl
  · intro a; cases a <;> exact ⟨rfl,rfl⟩

@[ext] structure V where
  z : Nat
  b : Nat
  c : Nat
  e : Nat
  r : Nat
  q : Nat
  d : Nat
  deriving DecidableEq, Repr

def op (k : Nat) (x y : V) : V :=
  ⟨min k ((x.z * y.z + (x.z * y.b + (x.z * y.c + (x.z * y.e + (x.z * y.r + (x.z * y.q + (x.z * y.d))))))) + ((x.b * y.z + (x.b * y.b + (x.b * y.c))) + ((x.c * y.z + (x.c * y.b)) + (x.e * y.z + (x.r * y.z + (x.q * y.z + (x.d * y.z))))))),
   min k ((x.b * y.e + (x.b * y.r + (x.b * y.q + (x.b * y.d)))) + (x.e * y.b + (x.r * y.b + (x.q * y.b + (x.d * y.b))))),
   min k ((x.c * y.c + (x.c * y.e + (x.c * y.r + (x.c * y.q + (x.c * y.d))))) + (x.e * y.c + (x.r * y.c + (x.q * y.c + (x.d * y.c))))),
   min k (x.e * y.e),
   min k (x.e * y.r + (x.r * y.e)),
   min k (x.e * y.q + (x.r * y.r + (x.q * y.e))),
   min k (x.e * y.d + ((x.r * y.q + (x.r * y.d)) + ((x.q * y.r + (x.q * y.q + (x.q * y.d))) + ((x.d * y.e + (x.d * y.r + (x.d * y.q + (x.d * y.d))))))))⟩

def check (k : Nat) (x : V) : Bool :=
  (x.z ≤ k) && (x.b ≤ k) && (x.c ≤ k) && (x.e ≤ k) && (x.r ≤ k) && (x.q ≤ k) && (x.d ≤ k) &&
  (0 < x.z + x.b + x.c + x.e + x.r + x.q + x.d)

def word (x : V) := List.replicate x.z z ++
  List.replicate x.b b ++
  List.replicate x.c c ++
  List.replicate x.e e ++
  List.replicate x.r r ++
  List.replicate x.q q ++
  List.replicate x.d d

def allI := [z,b,c,e,r,q,d]

section Sums
variable {A : Type} [DecidableEq A]
-- Inserting one occurrence increments exactly one summand.
private theorem increment (w : A → Nat) (l I : List A) (a : A)
    (nd : I.Nodup) (ha : a ∈ I) :
    (I.map (fun i => (a :: l).count i * w i)).sum =
      w a + (I.map (fun i => l.count i * w i)).sum := by
  induction I with
  | nil => simp at ha
  | cons j I ih =>
    obtain ⟨nj, nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    by_cases e : a = j
    · subst j
      have tail : I.map (fun i => (a :: l).count i * w i) =
          I.map (fun i => l.count i * w i) := by
        apply List.map_congr_left
        intro i hi
        rw [List.count_cons_of_ne (show a ≠ i from fun h => nj (h.symm ▸ hi))]
      rw [tail, List.count_cons_self, Nat.add_mul, Nat.one_mul]
      omega
    · rw [List.count_cons_of_ne e, ih nd' ((List.mem_cons.mp ha).resolve_left e)]
      omega

private theorem regroup (w : A → Nat) (l I : List A) (nd : I.Nodup)
    (covers : ∀ i, i ∈ l → i ∈ I) :
    (l.map w).sum = (I.map (fun i => l.count i * w i)).sum := by
  induction l with
  | nil =>
    clear covers nd
    induction I with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.sum_cons, List.count_nil, Nat.zero_mul,
        Nat.zero_add, ← ih]
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, increment w l I a nd (covers a (by simp)),
      ih (fun i h => covers i (List.mem_cons_of_mem _ h))]

private theorem rowCount (f : A → A) (r : List A) (t : A) (n : Nat) :
    n * (r.map f).count t =
      (r.map (fun j => if f j = t then n else 0)).sum := by
  induction r with
  | nil => simp
  | cons j r ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.count_cons, Nat.mul_add, ih]
    by_cases h : f j = t <;> simp [h, Nat.add_comm]

private theorem countPairs (s : Op A) (l r : List A) (t : A) :
    (pairs s l r).count t =
      (l.map (fun i => (r.map (s i)).count t)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (r.map (s i) ++ pairs s l r).count t = _
    rw [List.count_append, ih, List.map_cons, List.sum_cons]
end Sums

noncomputable section
variable {T : Type u} {p : List I → T} {m : Op T} {k : Nat}

def vec (P : presents k s m p) (x : T) : V :=
  ⟨P.atN x z,P.atN x b,P.atN x c,P.atN x e,P.atN x r,P.atN x q,P.atN x d⟩

theorem inj (P : presents k s m p) {x y : T} (h : vec P x = vec P y) : x = y := by
  simp only [vec,V.mk.injEq] at h
  apply P.ext
  intro i
  cases i <;> simp only [h]

theorem live (P : presents k s m p) (x : T) : check k (vec P x) = true := by
  obtain ⟨i,hi⟩ := P.pos x
  simp only [check,vec,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by repeat' first | exact P.bound x _ | apply And.intro, by cases i <;> omega⟩

theorem build (P : presents k s m p) (x : V) (h : check k x = true) : ∃ a, vec P a = x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have ne : word x ≠ [] := by
    apply List.length_pos_iff.mp
    simp only [word,List.length_append,List.length_replicate]
    omega
  refine ⟨p (word x),?_⟩
  apply V.ext <;> simp only [vec,P.eval ne] <;> simp [word,List.count_replicate] <;> omega

theorem coefficient (P : presents k s m p) (x y : T) (t : I) :
    P.atN (m x y) t = min k ((allI.map (fun i =>
      (allI.map (fun j => if s i j = t then P.atN x i * P.atN y j else 0)).sum)).sum) := by
  have nd : allI.Nodup := by decide
  have covers (l : List I) : ∀ i, i ∈ l → i ∈ allI := by intro i _; cases i <;> simp [allI]
  rw [P.prodN,countPairs,regroup _ _ _ nd (covers _)]
  apply congrArg (min k)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [rowCount,regroup _ _ _ nd (covers _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  by_cases h : s i j = t <;> simp [h,presents.atN,Nat.mul_comm]

theorem product (P : presents k s m p) (x y : T) :
    vec P (m x y) = op k (vec P x) (vec P y) := by
  apply V.ext <;> simp only [vec,coefficient] <;> simp [op,allI,s]

theorem comm (P : presents k s m p) (x y : T) : m x y = m y x := by
  refine P.casesAdd (fun u => m u y = m y u) ?_ ?_ x
  · intro i
    refine P.casesAdd (fun v => m (p [i]) v = m v (p [i])) ?_ ?_ y
    · intro j; rw [P.one,P.one,monoid.1]
    · intro a w' u v; rw [P.distL,P.distR,u,v]
  · intro a w' u v; rw [P.distR,P.distL,u,v]

theorem assoc (P : presents k s m p) (x y t : T) : m (m x y) t = m x (m y t) := by
  refine P.casesAdd (fun u => m (m u y) t = m u (m y t)) ?_ ?_ x
  · intro i
    refine P.casesAdd (fun v => m (m (p [i]) v) t = m (p [i]) (m v t)) ?_ ?_ y
    · intro j
      refine P.casesAdd (fun w => m (m (p [i]) (p [j])) w = m (p [i]) (m (p [j]) w)) ?_ ?_ t
      · intro l; rw [P.one,P.one,P.one,P.one,monoid.2.1]
      · intro a w' u v; rw [P.distL,P.distL (p [j]),P.distL,u,v]
    · intro a w' u v; rw [P.distL _ a,P.distR,P.distR a,P.distL,u,v]
  · intro a w' u v; rw [P.distR a,P.distR,P.distR a,u,v]

#print axioms monoid
#print axioms product
#print axioms build
#print axioms assoc
end
end Seven

/-! A common response in the one-move game. Above the ideal {0,b,c},
the same bag answers itself when its total count and its count outside
{0,b} coincide after truncation. This argument works at any positive cap. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Seven
open H3.Alphabet H3.Oracle
universe u

def lo (i : Nat) : V := ⟨i,0,0,0,0,0,0⟩
def hi (k i : Nat) : V := ⟨k,0,i,0,0,0,0⟩

def high (v : V) := 0 < v.e + v.r + v.q + v.d
def hot (v : V) := v.c + v.e + v.r + v.q + v.d
def mass (v : V) := v.z + v.b + hot v
def regular (k : Nat) (v : V) : Bool :=
  (0 < v.e + v.r + v.q + v.d) && (min k (mass v) == min k (hot v))

theorem highMul (k : Nat) (hk : 0 < k) (x y : V) (a : high x) (h : high y) :
    high (op k x y) := by
  have cases (v : V) (b : high v) : 0 < v.e ∨ 0 < v.r ∨ 0 < v.q ∨ 0 < v.d := by
    unfold high at b; omega
  unfold high
  simp only [op]
  rcases cases x a with hx | hx | hx | hx <;> rcases cases y h with hy | hy | hy | hy <;>
    have := Nat.mul_pos hx hy <;> omega

theorem mixLo (k i : Nat) (v : V) :
    op k (lo i) v = lo (min k (i * mass v)) := by
  simp [op,lo,mass,hot,Nat.mul_add,Nat.add_assoc]

theorem mixHi (k i : Nat) (v : V) (hv : 0 < mass v) :
    op k (hi k i) v = hi k (min k (i * hot v)) := by
  have large := Nat.le_mul_of_pos_right k hv
  unfold mass hot at large
  simp only [Nat.mul_add,Nat.add_assoc] at large
  apply V.ext <;> simp [op,hi,hot,Nat.mul_add,Nat.add_assoc]
  omega

theorem capMul (k i t : Nat) : min k (i * t) = min k (i * min k t) := by
  by_cases a : t ≤ k
  · rw [Nat.min_eq_right a]
  rw [Nat.min_eq_left (show k ≤ t from by omega)]
  cases i with
  | zero => simp
  | succ n =>
    have u := Nat.le_mul_of_pos_left t (Nat.succ_pos n)
    have v := Nat.le_mul_of_pos_left k (Nat.succ_pos n)
    exact (Nat.min_eq_left (Nat.le_trans (Nat.le_of_not_le a) u)).trans (Nat.min_eq_left v).symm

noncomputable section
variable {T : Type u} {p : List I → T} {m : Op T} {k : Nat}

def low (P : presents k s m p) (x y : T) :=
  ∃ i, 0 < i ∧ vec P x = lo i ∧ vec P y = hi k i

def top (P : presents k s m p) (w : T) :=
  high (vec P w) ∧ ∀ x y, low P x y → low P (m x w) (m y w)

def game (P : presents k s m p) (x y : T) := low P x y ∨ (x = y ∧ top P x)

theorem lowMul (P : presents k s m p) {x y v w : T} (h : low P x y) (u : low P v w) :
    low P (m x v) (m y w) := by
  obtain ⟨i,ip,l,r⟩ := h
  obtain ⟨j,jp,g,t⟩ := u
  refine ⟨min k (i*j),Nat.lt_min.mpr ⟨P.1,Nat.mul_pos ip jp⟩,?_,?_⟩
  · rw [product,l,g,mixLo];simp [mass,lo,hot]
  · rw [product,r,t,mixHi]
    · simp [hot,hi]
    · simp [hi,mass,hot]; omega

theorem safe (P : presents k s m p) (w : T) (h : regular k (vec P w) = true) : top P w := by
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1,?_⟩
  intro x y u
  obtain ⟨i,ip,l,r⟩ := u
  have hv : 0 < mass (vec P w) := by unfold mass hot; omega
  have eq : min k (i * mass (vec P w)) = min k (i * hot (vec P w)) :=
    (capMul _ _ _).trans (by rw [h.2,← capMul])
  refine ⟨min k (i * mass (vec P w)),Nat.lt_min.mpr ⟨P.1,Nat.mul_pos ip hv⟩,?_,?_⟩
  · rw [product,l,mixLo]
  · rw [product,r,mixHi _ _ _ hv,eq]

theorem topMul (P : presents k s m p) {x y : T} (a : top P x) (h : top P y) :
    top P (m x y) := by
  refine ⟨by rw [product];exact highMul k P.1 _ _ a.1 h.1,?_⟩
  intro v w g
  rw [← assoc P,← assoc P]
  exact h.2 _ _ (a.2 _ _ g)

theorem apart (P : presents k s m p) {x y w : T} (h : low P x y) (g : top P w) :
    x ≠ w ∧ y ≠ w := by
  obtain ⟨i,_,l,r⟩ := h
  have pos := g.1
  constructor <;> rintro rfl <;> simp [high,l,r,lo,hi] at pos

theorem good (P : presents k s m p) : RankLower.good m (game P) := by
  intro x y v w l r
  rcases l with h|⟨rfl,h⟩ <;> rcases r with g|⟨rfl,g⟩
  · refine ⟨?_,.inl (lowMul P h g)⟩
    obtain ⟨i,_,a,aa⟩ := h
    obtain ⟨j,_,f,ff⟩ := g
    constructor
    · intro e
      have t : i = j := congrArg V.z (a.symm.trans ((congrArg (vec P) e).trans f))
      apply inj P; rw [aa,ff,t]
    · intro e
      have t : i = j := congrArg V.c (aa.symm.trans ((congrArg (vec P) e).trans ff))
      apply inj P; rw [a,f,t]
  · exact ⟨iff_of_false (apart P h g).1 (apart P h g).2,.inl (g.2 _ _ h)⟩
  · rw [comm P x v,comm P x w]
    exact ⟨iff_of_false (Ne.symm (apart P g h).1) (Ne.symm (apart P g h).2),.inl (h.2 _ _ g)⟩
  · exact ⟨Iff.rfl,.inr ⟨rfl,topMul P h g⟩⟩

theorem common (P : presents k s m p) {x y : T}
    (hx : vec P x = lo 1) (hy : vec P y = hi k 1) (w : T) (h : regular k (vec P w) = true) :
    RankLower.extend m x y w w :=
  ⟨game P,good P,.inl ⟨1,Nat.zero_lt_one,hx,hy⟩,.inr ⟨rfl,safe P w h⟩⟩

#print axioms good
#print axioms common
end
end Seven

/-! Remaining moves at caps two and three. Each reply comes with a
partial matching. In an associative operation, closure on the right
under both generators suffices. The kernel checks all test inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 13000000
set_option maxRecDepth 32768
namespace Seven.Match
open H3.Alphabet
universe u

abbrev Pair := V × V
def mult (k : Nat) (x y : Pair) : Pair := (op k x.1 y.1,op k x.2 y.2)
def start (k : Nat) : Pair := (lo 1,hi k 1)

def graph (k : Nat) (t : Pair) : List Pair :=
  let x := start k
  let m := mult k
  let a := m t t
  [x,t,m x t,m x a,a,m t a,m a a]

def cert (k : Nat) (t : Pair) : Bool :=
  let g := graph k t
  g.all fun a =>
    g.contains (mult k a (start k)) && g.contains (mult k a t) &&
    g.all fun u => (a.1 == u.1) == (a.2 == u.2)

abbrev Plan := V → Pair
def trial (k : Nat) (plan : Plan) (a : V) : Bool :=
  !check k a || regular k a ||
    (check k (plan a).1 && check k (plan a).2 &&
    cert k (a,(plan a).1) && cert k ((plan a).2,a))

def covers (k : Nat) (plan : Plan) : Prop :=
  ∀ i j l h r q d : Fin (k+1),
    trial k plan ⟨i.val,j.val,l.val,h.val,r.val,q.val,d.val⟩ = true

def plan2 (t : V) : Pair :=
  let v0 : Pair := (⟨1,0,1,0,0,0,0⟩,⟨1,0,1,0,0,0,0⟩)
  let v1 : Pair := (⟨0,0,1,0,1,0,0⟩,⟨0,0,0,0,1,0,0⟩)
  let v2 : Pair := (⟨1,1,0,0,0,0,0⟩,⟨1,1,0,0,0,0,0⟩)
  let v3 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,1,0⟩)
  let v4 : Pair := (⟨2,0,1,0,0,0,0⟩,⟨0,0,2,0,0,0,0⟩)
  let v5 : Pair := (⟨2,0,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0⟩)
  let v6 : Pair := (⟨1,0,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩)
  let v7 : Pair := (⟨0,0,1,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩)
  let v8 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩)
  let v9 : Pair := (⟨1,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩)
  let v10 : Pair := (⟨1,0,0,0,0,0,0⟩,⟨0,0,2,0,0,0,0⟩)
  let v11 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨1,1,0,0,0,0,0⟩)
  let v12 : Pair := (⟨1,0,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0⟩)
  if t.c ≤ 0 then
    if t.r ≤ 0 then
      if t.z ≤ 0 then
        if t.b ≤ 1 then
          if t.e ≤ 0 then
            if t.q ≤ 0 then
              if t.d ≤ 0 then v0 else v1
            else v1
          else v1
        else
          if t.e ≤ 0 then
            if t.q ≤ 0 then
              if t.d ≤ 0 then v2 else v3
            else v3
          else v3
      else
        if t.z ≤ 1 then
          if t.b ≤ 0 then
            if t.e ≤ 0 then
              if t.q ≤ 0 then
                if t.d ≤ 0 then v4 else v3
              else v3
            else v3
          else
            if t.e ≤ 0 then
              if t.q ≤ 0 then
                if t.d ≤ 0 then v2 else v3
              else v3
            else v3
        else
          if t.q ≤ 0 then
            if t.b ≤ 0 then
              if t.e ≤ 0 then
                if t.d ≤ 0 then v5 else v6
              else v6
            else
              if t.b ≤ 1 then
                if t.e ≤ 0 then
                  if t.d ≤ 0 then v2 else v3
                else v3
              else
                if t.e ≤ 0 then
                  if t.d ≤ 0 then v2 else v6
                else v6
          else v3
    else v1
  else
    if t.c ≤ 1 then
      if t.b ≤ 0 then
        if t.z ≤ 0 then v7 else
          if t.z ≤ 1 then v8 else v9
      else v8
    else
      if t.b ≤ 0 then
        if t.z ≤ 0 then v10 else
          if t.z ≤ 1 then v11 else v12
      else v11

def plan3 (t : V) : Pair :=
  let v0 : Pair := (⟨1,0,1,0,0,0,0⟩,⟨2,0,1,0,0,0,0⟩)
  let v1 : Pair := (⟨0,0,1,0,1,0,0⟩,⟨0,0,0,0,1,0,0⟩)
  let v2 : Pair := (⟨0,0,2,0,1,0,0⟩,⟨0,1,0,1,0,0,0⟩)
  let v3 : Pair := (⟨3,0,1,0,0,0,0⟩,⟨0,0,3,0,0,0,0⟩)
  let v4 : Pair := (⟨0,0,2,0,0,0,0⟩,⟨0,0,0,0,0,1,0⟩)
  let v5 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨1,0,1,0,0,0,0⟩)
  let v6 : Pair := (⟨3,0,2,0,0,0,0⟩,⟨2,1,0,0,0,0,0⟩)
  let v7 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨0,0,0,0,0,1,0⟩)
  let v8 : Pair := (⟨3,0,0,0,0,0,0⟩,⟨3,0,0,0,0,0,0⟩)
  let v9 : Pair := (⟨1,0,0,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩)
  let v10 : Pair := (⟨1,0,2,0,0,0,0⟩,⟨2,1,0,0,0,0,0⟩)
  let v11 : Pair := (⟨2,0,0,0,0,0,0⟩,⟨2,1,0,0,0,0,0⟩)
  let v12 : Pair := (⟨0,0,2,0,1,0,0⟩,⟨0,0,0,0,1,0,0⟩)
  let v13 : Pair := (⟨0,0,1,0,0,0,0⟩,⟨0,0,1,0,0,0,0⟩)
  let v14 : Pair := (⟨0,0,2,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩)
  let v15 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨0,1,0,0,0,0,0⟩)
  let v16 : Pair := (⟨1,0,0,0,0,0,0⟩,⟨1,0,0,0,0,0,0⟩)
  let v17 : Pair := (⟨0,0,2,0,0,0,0⟩,⟨1,0,1,0,0,0,0⟩)
  let v18 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨1,1,0,0,0,0,0⟩)
  let v19 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨2,0,0,0,0,0,0⟩)
  let v20 : Pair := (⟨1,0,0,0,0,0,0⟩,⟨0,0,3,0,0,0,0⟩)
  let v21 : Pair := (⟨0,1,0,0,0,0,0⟩,⟨2,1,0,0,0,0,0⟩)
  let v22 : Pair := (⟨1,0,0,0,0,0,0⟩,⟨3,0,0,0,0,0,0⟩)
  let v23 : Pair := (⟨0,0,1,1,1,0,0⟩,⟨0,0,0,1,1,0,0⟩)
  if t.r ≤ 0 then
    if t.c ≤ 1 then
      if t.c ≤ 0 then
        if t.b ≤ 1 then
          if t.z ≤ 0 then
            if t.e ≤ 0 then
              if t.q ≤ 0 then
                if t.d ≤ 0 then v0 else
                  if t.d ≤ 1 then v1 else v2
              else
                if t.q ≤ 1 then
                  if t.d ≤ 0 then v1 else v2
                else v2
            else
              if t.e ≤ 1 then
                if t.q ≤ 0 then
                  if t.d ≤ 0 then v1 else v2
                else v2
              else v2
          else
            if t.b ≤ 0 then
              if t.z ≤ 1 then
                if t.e ≤ 0 then
                  if t.q ≤ 0 then
                    if t.d ≤ 0 then v3 else
                      if t.d ≤ 1 then v4 else v5
                  else
                    if t.q ≤ 1 then
                      if t.d ≤ 0 then v4 else v5
                    else v5
                else
                  if t.q ≤ 0 then
                    if t.e ≤ 1 then
                      if t.d ≤ 0 then v4 else v5
                    else v5
                  else v2
              else
                if t.q ≤ 0 then
                  if t.z ≤ 2 then
                    if t.e ≤ 0 then
                      if t.d ≤ 0 then v6 else
                        if t.d ≤ 1 then v7 else v5
                    else
                      if t.e ≤ 1 then
                        if t.d ≤ 0 then v7 else v5
                      else v5
                  else
                    if t.e ≤ 0 then
                      if t.d ≤ 0 then v8 else
                        if t.d ≤ 1 then v9 else v5
                    else
                      if t.e ≤ 1 then
                        if t.d ≤ 0 then v9 else v5
                      else v5
                else
                  if t.e ≤ 0 then
                    if t.q ≤ 1 then
                      if t.d ≤ 0 then v7 else v5
                    else v5
                  else v2
            else
              if t.e ≤ 0 then
                if t.q ≤ 0 then
                  if t.d ≤ 0 then
                    if t.z ≤ 1 then v10 else v11
                  else
                    if t.d ≤ 1 then v12 else v5
                else
                  if t.q ≤ 1 then
                    if t.d ≤ 0 then v12 else v5
                  else v5
              else
                if t.q ≤ 0 then
                  if t.e ≤ 1 then
                    if t.d ≤ 0 then v12 else v5
                  else v5
                else v2
        else
          if t.q ≤ 0 then
            if t.e ≤ 0 then
              if t.d ≤ 0 then
                if t.z ≤ 0 then
                  if t.b ≤ 2 then v10 else v11
                else v11
              else
                if t.d ≤ 1 then
                  if t.z ≤ 2 then v7 else
                    if t.b ≤ 2 then v7 else v9
                else v5
            else
              if t.e ≤ 1 then
                if t.d ≤ 0 then
                  if t.z ≤ 2 then v7 else
                    if t.b ≤ 2 then v7 else v9
                else v5
              else v5
          else
            if t.e ≤ 0 then
              if t.q ≤ 1 then
                if t.d ≤ 0 then v7 else v5
              else v5
            else v2
      else
        if t.b ≤ 1 then
          if t.b ≤ 0 then
            if t.z ≤ 0 then v13 else
              if t.z ≤ 1 then
                if t.e ≤ 0 then
                  if t.q ≤ 0 then
                    if t.d ≤ 0 then v14 else v5
                  else v5
                else v5
              else
                if t.z ≤ 2 then
                  if t.e ≤ 0 then
                    if t.q ≤ 0 then
                      if t.d ≤ 0 then v15 else v5
                    else v5
                  else v5
                else
                  if t.e ≤ 0 then
                    if t.q ≤ 0 then
                      if t.d ≤ 0 then v16 else v5
                    else v5
                  else v5
          else
            if t.z ≤ 0 then
              if t.e ≤ 0 then
                if t.q ≤ 0 then
                  if t.d ≤ 0 then v14 else v2
                else v2
              else v2
            else
              if t.e ≤ 0 then
                if t.q ≤ 0 then
                  if t.d ≤ 0 then v15 else v2
                else v2
              else v2
        else
          if t.e ≤ 0 then
            if t.q ≤ 0 then
              if t.d ≤ 0 then v15 else v5
            else v5
          else v5
    else
      if t.c ≤ 2 then
        if t.b ≤ 0 then
          if t.z ≤ 0 then v17 else
            if t.z ≤ 2 then v18 else v19
        else v18
      else
        if t.b ≤ 0 then
          if t.z ≤ 0 then v20 else
            if t.z ≤ 2 then v21 else v22
        else v21
  else
    if t.e ≤ 0 then
      if t.c ≤ 0 then
        if t.r ≤ 1 then
          if t.q ≤ 0 then
            if t.d ≤ 0 then
              if t.z ≤ 1 then
                if t.b ≤ 1 then
                  if t.z ≤ 0 then v1 else
                    if t.b ≤ 0 then v1 else v12
                else v12
              else v12
            else v2
          else v2
        else v2
      else v2
    else v23

/- A nonzero upper part with hot ≥ k satisfies the common rule.
   For the remaining five-coordinate prefixes we check z and b in
   separate rectangles. Each reduction is small and kernel-checked. -/
private def rectangle (k : Nat) (p : Plan) (v : V) : Prop :=
  ∀ i j : Fin (k+1), trial k p {v with z := i.val, b := j.val} = true

private def listed (v : V) (L : List V) : Bool :=
  L.any fun w => decide (v = w)

private def enough (k : Nat) (L : List V) : Prop :=
  ∀ l h r q d : Fin (k+1),
    (0 < h.val + r.val + q.val + d.val ∧
      k ≤ l.val + h.val + r.val + q.val + d.val) ∨
    listed ⟨0,0,l.val,h.val,r.val,q.val,d.val⟩ L = true

private theorem tall (k : Nat) (same : (k == k) = true) (p : Plan) (v : V)
    (h : high v) (u : k ≤ hot v) :
    trial k p v = true := by
  have b : k ≤ mass v := Nat.le_trans u (Nat.le_add_left _ _)
  have a : regular k v = true := by
    unfold high at h
    unfold regular
    rw [decide_eq_true h, Nat.min_eq_left b, Nat.min_eq_left u, same]
    rfl
  rw [trial, a, Bool.or_true]
  rfl

private def allRows (k : Nat) (p : Plan) (L : List V) : Prop :=
  ∀ v, listed v L = true → rectangle k p v

private theorem assemble (k : Nat) (same : (k == k) = true) (p : Plan) (L : List V)
    (ready : enough k L) (rows : allRows k p L) : covers k p := by
  intro i j l h r q d
  rcases ready l h r q d with ⟨hi,cap⟩ | a
  · exact tall _ same _ _ hi cap
  · exact rows _ a i j

private theorem consRow {k : Nat} {p : Plan} {v : V} {L : List V}
    (h : rectangle k p v) (t : allRows k p L) : allRows k p (v :: L) := by
  intro w hw
  change (decide (w = v) || listed w L) = true at hw
  cases e : decide (w = v) with
  | false => rw [e] at hw; exact t w hw
  | true => rw [of_decide_eq_true e]; exact h

private theorem noRow {k : Nat} {p : Plan} : allRows k p [] := by
  intro w hw
  exact Bool.noConfusion (show false = true from hw)

private def rowsTwo : List V :=
  [⟨0,0,0,0,0,0,0⟩,
   ⟨0,0,0,0,0,0,1⟩,
   ⟨0,0,0,0,0,1,0⟩,
   ⟨0,0,0,0,1,0,0⟩,
   ⟨0,0,0,1,0,0,0⟩,
   ⟨0,0,1,0,0,0,0⟩,
   ⟨0,0,2,0,0,0,0⟩]

private theorem enoughTwo : enough 2 rowsTwo := by
  unfold enough
  decide +kernel

theorem atTwo : covers 2 plan2 := by
  apply assemble 2 rfl plan2 rowsTwo enoughTwo
  unfold rowsTwo
  repeat
    refine consRow ?_ ?_
    · unfold rectangle
      decide +kernel
  exact noRow

private def rowsThree : List V :=
  [⟨0,0,0,0,0,0,0⟩,
   ⟨0,0,0,0,0,0,1⟩,
   ⟨0,0,0,0,0,0,2⟩,
   ⟨0,0,0,0,0,1,0⟩,
   ⟨0,0,0,0,0,1,1⟩,
   ⟨0,0,0,0,0,2,0⟩,
   ⟨0,0,0,0,1,0,0⟩,
   ⟨0,0,0,0,1,0,1⟩,
   ⟨0,0,0,0,1,1,0⟩,
   ⟨0,0,0,0,2,0,0⟩,
   ⟨0,0,0,1,0,0,0⟩,
   ⟨0,0,0,1,0,0,1⟩,
   ⟨0,0,0,1,0,1,0⟩,
   ⟨0,0,0,1,1,0,0⟩,
   ⟨0,0,0,2,0,0,0⟩,
   ⟨0,0,1,0,0,0,0⟩,
   ⟨0,0,1,0,0,0,1⟩,
   ⟨0,0,1,0,0,1,0⟩,
   ⟨0,0,1,0,1,0,0⟩,
   ⟨0,0,1,1,0,0,0⟩,
   ⟨0,0,2,0,0,0,0⟩,
   ⟨0,0,3,0,0,0,0⟩]

private theorem enoughThree : enough 3 rowsThree := by
  unfold enough
  decide +kernel

theorem atThree : covers 3 plan3 := by
  apply assemble 3 rfl plan3 rowsThree enoughThree
  unfold rowsThree
  repeat
    refine consRow ?_ ?_
    · unfold rectangle
      decide +kernel
  exact noRow

#print axioms atTwo
#print axioms atThree
end Seven.Match

/-! How the Boolean check implies a back-and-forth for every formula of
rank at most one. No bound on term depth and no change of vocabulary. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
noncomputable section
namespace Seven.Match
open H3.Alphabet H3.Oracle
universe u
variable {T : Type u} {p : List I → T} {m : Op T} {k : Nat}

def inside (P : presents k s m p) (t : Pair) (x y : T) : Prop :=
  (vec P x,vec P y) ∈ graph k t

def stable (P : presents k s m p) (t : Pair) (x y : T) : Prop :=
  inside P t x y ∧ ∀ a b, inside P t a b → inside P t (m a x) (m b y)

theorem valid (P : presents k s m p) {x y a b : T} {t : Pair}
    (e : (vec P x,vec P y) = start k) (f : (vec P a,vec P b) = t)
    (h : cert k t = true) : RankLower.extend m x y a b := by
  simp only [cert,List.all_eq_true,Bool.and_eq_true,List.contains_iff,beq_iff_eq] at h
  refine ⟨stable P t,?_,?_,?_⟩
  · intro i j l r ij lr
    have link : vec P i = vec P l ↔ vec P j = vec P r := by
      have g := (h _ ij.1).2 _ lr.1
      simpa only [beq_iff_eq] using (Bool.eq_iff_iff.mp g)
    refine ⟨⟨fun w => inj P (link.mp (congrArg _ w)),fun w => inj P (link.mpr (congrArg _ w))⟩,
      lr.2 _ _ ij.1,?_⟩
    intro u v hv
    rw [← assoc P,← assoc P]
    exact lr.2 _ _ (ij.2 _ _ hv)
  · constructor
    · unfold inside; rw [e]; exact List.mem_cons_self ..
    · intro i j hij
      unfold inside
      rw [product,product]
      have g := (h _ hij).1.1
      rw [← e] at g
      exact g
  · constructor
    · unfold inside; rw [f]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    · intro i j hij
      unfold inside
      rw [product,product]
      have g := (h _ hij).1.2
      change mult k (vec P i,vec P j) (vec P a,vec P b) ∈ _
      rw [f]
      exact g

theorem allInputs (P : presents k s m p) {plan : Plan} (h : covers k plan) (w : T) :
    regular k (vec P w) = true ∨
    (check k (plan (vec P w)).1 = true ∧ check k (plan (vec P w)).2 = true ∧
     cert k (vec P w,(plan (vec P w)).1) = true ∧ cert k ((plan (vec P w)).2,vec P w) = true) := by
  let t (i) : Fin (k+1) := ⟨P.atN w i,Nat.lt_succ_of_le (P.bound w i)⟩
  have u : trial k plan (vec P w) = true :=
    h (t .z) (t .b) (t .c) (t .e) (t .r) (t .q) (t .d)
  simpa only [trial,live P,Bool.not_true,Bool.false_or,Bool.or_eq_true,
      Bool.and_eq_true,and_assoc] using u

theorem moves (P : presents k s m p) {plan : Plan} (h : covers k plan) {x y : T}
    (hx : vec P x = lo 1) (hy : vec P y = hi k 1) (w : T) :
    (∃ a, RankLower.extend m x y w a) ∧ (∃ b, RankLower.extend m x y b w) := by
  rcases allInputs P h w with u | ⟨ok,ok',l,r⟩
  · have g := common P hx hy w u
    exact ⟨⟨w,g⟩,⟨w,g⟩⟩
  obtain ⟨a,ha⟩ := build P _ ok
  obtain ⟨b,hb⟩ := build P _ ok'
  have e : (vec P x,vec P y) = start k := by rw [hx,hy]; rfl
  exact ⟨⟨a,valid P e (by rw [ha]) l⟩,⟨b,valid P e (by rw [hb]) r⟩⟩

theorem barrier (P : presents k s m p) (hc : k = 2 ∨ k = 3)
    (f : Sentence) (h : f.depth ≤ 1) :
    ∃ x y, letter p x ∧ ¬letter p y ∧ vec P x = lo 1 ∧ vec P y = hi k 1 ∧
      (f.read m (fun _ => x) ↔ f.read m (fun _ => y)) := by
  obtain ⟨plan,cover⟩ : ∃ plan, covers k plan := by
    rcases hc with rfl|rfl
    · exact ⟨_,atTwo⟩
    · exact ⟨_,atThree⟩
  have hx : vec P (p [I.z]) = lo 1 := by simp [vec,lo,P.atSingle]
  obtain ⟨y,hy⟩ := build P (hi k 1) (by rcases hc with rfl|rfl <;> decide)
  have bad : ¬letter p y := by
    rintro ⟨i,rfl⟩
    have u : P.atN (p [i]) .z = k := congrArg V.z hy
    rw [P.atSingle] at u
    split at u <;> omega
  have g := moves P cover hx hy
  exact ⟨_,y,⟨I.z,rfl⟩,bad,hx,hy,RankLower.oneRound (fun w => (g w).1) (fun w => (g w).2) f h⟩

theorem lower (P : presents k s m p) (hc : k = 2 ∨ k = 3)
    (f : Sentence) (h : ∀ x, f.read m (fun _ => x) ↔ letter p x) : 2 ≤ f.depth := by
  apply Classical.byContradiction
  intro low
  obtain ⟨x,y,yes,no,_,_,eq⟩ := barrier P hc f (by omega)
  exact no ((h y).mp (eq.mp ((h x).mpr yes)))

#print axioms valid
#print axioms barrier
#print axioms lower
end Seven.Match
end

/-! Eliminate the upper letters by a single probe, using supports only.
The 128-mask check is independent of the cap. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16384
namespace Seven
open H3.Alphabet
universe u

def mask (v : V) : V :=
  ⟨min 1 v.z,min 1 v.b,min 1 v.c,min 1 v.e,min 1 v.r,min 1 v.q,min 1 v.d⟩
def probe (k : Nat) : V := ⟨0,k,0,0,k,0,0⟩
def lowVec (i j l : Nat) : V := ⟨i,j,l,0,0,0,0⟩

theorem rim (k : Nat) (pos : 0 < k) (i j : Nat) (h : i = 0 ↔ j = 0) :
    min 1 (min k i) = min 1 j := by omega

theorem cut (t : Nat) : min 1 t = 0 ↔ t = 0 := by omega

theorem maskOp (k : Nat) (pos : 0 < k) (v w : V) :
    mask (op k v w) = op 1 (mask v) (mask w) := by
  apply V.ext <;> simp only [op,mask] <;> apply rim k pos <;>
    simp only [Nat.add_eq_zero_iff,Nat.mul_eq_zero,cut]

def detects (m : Op V) (y t : V) : Bool :=
  m (m t t) t != m t t && m y (m t t) != m (m y y) (m t t)

theorem bits : ∀ i j l h r q d : Fin 2,
    detects (op 1) ⟨i,j,l,h,r,q,d⟩ (probe 1) = true →
    0 < j.val ∧ h.val + r.val + q.val + d.val = 0 := by decide +kernel

theorem power (k : Nat) (hc : k = 2 ∨ k = 3) :
    check k (probe k) = true ∧ op k (op k (probe k) (probe k)) (probe k) ≠ op k (probe k) (probe k) ∧
    op k (probe k) (probe k) = ⟨k,k,0,0,0,k,0⟩ := by
  rcases hc with rfl | rfl <;> decide

noncomputable section
variable {T : Type u} {p : List I → T} {m : Op T} {k : Nat}

theorem fullSame (P : presents k s m p) {a b : T} (h : mask (vec P a) = mask (vec P b))
    (l : P.fill a = a) (r : P.fill b = b) : a = b := by
  refine l.symm.trans ((P.fillEq ?_).trans r)
  intro i
  simp only [mask,vec,V.mk.injEq] at h
  cases i <;> omega

theorem locate (P : presents k s m p) (hc : k = 2 ∨ k = 3) (y : T)
    (h : ∀ t, m (m t t) t ≠ m t t → m y (m t t) ≠ m (m y y) (m t t)) :
    0 < (vec P y).b ∧ ¬high (vec P y) := by
  obtain ⟨ok,diff,pow⟩ := power k hc
  obtain ⟨t,et⟩ := build P _ ok
  have notFixed : m (m t t) t ≠ m t t := by
    intro e; apply diff
    have q := congrArg (vec P) e
    rwa [product,product,et] at q
  have wide : P.fill (m t t) = m t t := by
    have e : vec P (m t t) = ⟨k,k,0,0,0,k,0⟩ := by rw [product,et,pow]
    simp only [vec,V.mk.injEq] at e
    apply P.ext
    intro i
    rw [P.filled]
    cases i <;> split <;> omega
  have full (u) : P.fill (m u (m t t)) = m u (m t t) := by rw [P.center.right,wide]
  have non : mask (vec P (m y (m t t))) ≠ mask (vec P (m (m y y) (m t t))) :=
    fun eq => h t notFixed (fullSame P eq (full _) (full _))
  have em : mask (probe k) = probe 1 := by rcases hc with rfl|rfl <;> rfl
  simp only [product,maskOp k P.1,et,em] at non
  have yes : detects (op 1) (mask (vec P y)) (probe 1) = true := by
    simp only [detects,Bool.and_eq_true,bne_iff_ne]
    exact ⟨by decide,non⟩
  let v := vec P y
  let a := fun n => (⟨min 1 n,by omega⟩ : Fin 2)
  have key := bits (a v.z) (a v.b) (a v.c) (a v.e) (a v.r) (a v.q) (a v.d) yes
  dsimp only [a,v] at key
  unfold high
  omega

#print axioms maskOp
#print axioms bits
#print axioms locate
end
end Seven

/-! The seven-element commutative monoid has exact rank and exact
quantifier count two at caps two and three. The same two variable names
suffice for both. The proof of the upper bound uses the nilpotent b. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
namespace Seven
open H3.Alphabet H3.Oracle
universe u
variable {T : Type u} {p : List I → T} {m : Op T} {k : Nat}

def mark (m : Op T) (y : T) : Prop :=
  ∀ z, (m (m z z) z ≠ m z z → m y (m z z) ≠ m (m y y) (m z z)) ∧
    (m y z = m y y → ¬(z ≠ y ∧ m z z ≠ z))

def test : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let z := Term.var 0
  let yy := Term.mul y y
  let zz := Term.mul z z
  let xy := Term.mul x y
  let hit := Sentence.neg (.both (.neg (.eq xy y)) (.neg (.eq xy yy)))
  let highTest := Sentence.imp (.neg (.eq (.mul zz z) zz))
    (.neg (.eq (.mul y zz) (.mul yy zz)))
  let lowTest := Sentence.imp (.eq (.mul y z) yy)
    (.neg (.both (.neg (.eq z y)) (.neg (.eq zz z))))
  .some 1 (.both hit (.all 0 (.both highTest lowTest)))

theorem shape : Economy.shape test 2 2 2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem parse (m : Op T) (env : Nat → T) :
    test.read m env ↔ ∃ y, (m (env 0) y = y ∨ m (env 0) y = m y y) ∧ mark m y := by
  change (∃ y, ¬(m (env 0) y ≠ y ∧ m (env 0) y ≠ m y y) ∧ mark m y) ↔ _
  classical
  apply exists_congr
  intro y
  apply and_congr_left'
  by_cases g : m (env 0) y = y
  · simp [g]
  · by_cases h : m (env 0) y = m y y <;> simp [g,h]

def bottom (k : Nat) : Prop :=
  ∀ i j l : Fin (k+1),
    let x := lowVec i j l
    let v := lowVec k 1 l
    let w := lowVec k 2 l
    op k (op k x x) x = op k x x ∧
    (0 < j.val → x = lowVec 0 1 0 ∨
      ((op k x v = op k x x ∧ v ≠ x ∧ op k v v ≠ v) ∨
       (op k x w = op k x x ∧ w ≠ x ∧ op k w w ≠ w)))

theorem little (hc : k = 2 ∨ k = 3) : bottom k := by
  rcases hc with rfl|rfl <;> unfold bottom <;> decide +kernel

noncomputable section
theorem lowerPart (P : presents k s m p) (x : T) (h : ¬high (vec P x)) :
    ∃ i j l : Fin (k+1), vec P x = lowVec i j l := by
  refine ⟨⟨_,Nat.lt_succ_of_le (P.bound x .z)⟩,⟨_,Nat.lt_succ_of_le (P.bound x .b)⟩,
    ⟨_,Nat.lt_succ_of_le (P.bound x .c)⟩,?_⟩
  simp only [high,vec] at h
  apply V.ext <;> simp only [vec,lowVec] <;> first | rfl | omega

theorem base (P : presents k s m p) : vec P (p [I.b]) = lowVec 0 1 0 := by
  simp [vec,lowVec,P.atSingle]

theorem only (P : presents k s m p) (hc : k = 2 ∨ k = 3) {y : T} (h : mark m y) :
    y = p [I.b] := by
  obtain ⟨hb,hl⟩ := locate P hc y (fun z => (h z).1)
  obtain ⟨i,j,l,e⟩ := lowerPart P y hl
  have no (a : Nat) (ha : a = 1 ∨ a = 2) :
      ¬(op k (lowVec i j l) (lowVec k a l) = op k (lowVec i j l) (lowVec i j l) ∧
         lowVec k a l ≠ lowVec i j l ∧ op k (lowVec k a l) (lowVec k a l) ≠ lowVec k a l) := by
    have ok : check k (lowVec k a l) = true := by
      have := l.isLt
      simp [check,lowVec]; omega
    obtain ⟨z,hz⟩ := build P _ ok
    rw [← e,← hz,← product,← product,← product]
    rintro ⟨eq,ne,ns⟩
    exact (h z).2 (inj P eq) ⟨fun t => ne (congrArg _ t),fun t => ns (congrArg _ t)⟩
  rw [e] at hb
  rcases (little hc i j l).2 hb with g|g|g
  · exact inj P (e.trans (g.trans (base P).symm))
  · exact (no 1 (.inl rfl) g).elim
  · exact (no 2 (.inr rfl) g).elim

theorem marked (P : presents k s m p) (hc : k = 2 ∨ k = 3) : mark m (p [I.b]) := by
  intro z
  constructor
  · intro neq eq
    have up : high (vec P z) := by
      apply Classical.byContradiction
      intro h
      obtain ⟨i,j,l,e⟩ := lowerPart P z h
      apply neq
      apply inj P
      rw [product,product,e]
      exact (little hc i j l).1
    have up2 : high (vec P (m z z)) := by rw [product]; exact highMul k P.1 _ _ up up
    have g := congrArg (fun w => (vec P w).b) eq
    dsimp only at g
    rw [product P _ (m z z),product P _ (m z z),product P (p [I.b]) (p [I.b]),base] at g
    simp only [op,lowVec,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.one_mul,
      Nat.min_zero] at g
    unfold high at up2
    have := P.1
    omega
  · rw [P.one I.b I.b]
    intro eq bad
    obtain ⟨i,rfl⟩ := ((P.singleProd (by omega) _ _).mp ⟨_,eq.symm⟩).2
    have t := P.single ((P.one _ _).symm.trans eq)
    cases i with
    | z => exact bad.2 (P.one _ _)
    | b => exact bad.1 rfl
    | c => exact bad.2 (P.one _ _)
    | e | r | q | d => contradiction

theorem recognize (P : presents k s m p) (hc : k = 2 ∨ k = 3) (env : Nat → T) :
    test.read m env ↔ letter p (env 0) := by
  rw [parse]
  constructor
  · rintro ⟨y,hit,h⟩
    rw [only P hc h,P.one I.b I.b] at hit
    apply ((P.singleProd (by omega) (env 0) (p [I.b])).mp _).1
    exact hit.elim (fun t => ⟨_,t.symm⟩) (fun t => ⟨_,t.symm⟩)
  · rintro ⟨i,hi⟩
    refine ⟨_,?_,marked P hc⟩
    rw [← hi,P.one,P.one]
    cases i <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem exactTwo :
    (∃ f, Economy.shape f 2 2 2 ∧
      ∀ k, (k = 2 ∨ k = 3) → ∀ env : Nat → Carrier I k,
        f.read (multiply s I.e k) env ↔ letter (encode I.e k) (env 0)) ∧
    (∀ k, (k = 2 ∨ k = 3) → ∀ f : Sentence,
      (∀ x : Carrier I k, f.read (multiply s I.e k) (fun _ => x) ↔ letter (encode I.e k) x) →
      2 ≤ f.depth ∧ 2 ≤ Economy.cost f) := by
  refine ⟨⟨test,shape,fun _ h => recognize (make _ _ (by omega)) h⟩,?_⟩
  intro t ht f h
  have g := Match.lower (make _ _ (by omega)) ht f h
  exact ⟨g,Nat.le_trans g (Economy.count f).1⟩

#print axioms shape
#print axioms parse
#print axioms only
#print axioms marked
#print axioms exactTwo
end
end Seven

/-! The additional claims of the one-page version. In particular,
the example is a monoid of exactly seven elements. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
namespace ToRecognizeOne
open H3.Alphabet H3.Oracle

universe u

theorem three :
    ∃ q : Sentence, q.depth = 3 ∧ q.scope [0] = true ∧ q.scope [] = false ∧
    ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
      ((∃ e, ∀ i, s i e = i) ∨ (∃ e, ∀ i, s e i = i)) →
      ∀ env : Nat → Carrier S k,
        (q.read (multiply s a k) env ↔
          ∃ i, (env 0).val i = 1 ∧ ∀ j, j ≠ i → (env 0).val j = 0) :=
  Short.recognition

def index7 : Seven.I → Fin 7
  | .z => 0 | .b => 1 | .c => 2 | .e => 3 | .r => 4 | .q => 5 | .d => 6

def entry7 : Fin 7 → Seven.I
  | 0 => .z | 1 => .b | 2 => .c | 3 => .e | 4 => .r | 5 => .q | 6 => .d

def cardSeven (S : Type) :=
  ∃ (f : S → Fin 7) (g : Fin 7 → S), (∀ i, g (f i) = i) ∧ (∀ j, f (g j) = j)

def singles {S : Type} [DecidableEq S] {k : Nat} (x : Carrier S k) :=
  ∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0

theorem seven :
    ∃ (S : Type) (inst : DecidableEq S) (s : Op S) (e : S), let _ := inst; cardSeven S ∧
      (∀ i j, s i j = s j i) ∧
      (∀ i j l, s (s i j) l = s i (s j l)) ∧
      (∀ i, s i e = i ∧ s e i = i) ∧
      (∃ f, Economy.shape f 2 2 2 ∧
        ∀ k, (k = 2 ∨ k = 3) → ∀ env : Nat → Carrier S k,
          f.read (multiply s e k) env ↔ singles (env 0)) ∧
      (∀ k, (k = 2 ∨ k = 3) → ∀ f : Sentence,
        (∀ x : Carrier S k, f.read (multiply s e k) (fun _ => x) ↔ singles x) →
        2 ≤ f.depth ∧ 2 ≤ Economy.cost f) := by
  have coord (k) (hc : k = 2 ∨ k = 3) (x : Carrier Seven.I k) :
      letter (encode Seven.I.e k) x ↔ singles x := by
    have P := make Seven.s Seven.I.e (show 0 < k by omega)
    have val : P.atN x = x.val := by
      obtain ⟨l,hl,rfl⟩ := P.2.1 x
      funext j
      rw [P.eval hl,enc _ _ _ hl]; rfl
    rw [numbers P,val]; rfl
  refine ⟨Seven.I,inferInstance,Seven.s,Seven.I.e,⟨index7,entry7,?_,?_⟩,Seven.monoid.1,
    Seven.monoid.2.1,Seven.monoid.2.2,⟨Seven.test,Seven.shape,?_⟩,?_⟩
  · intro i; cases i <;> rfl
  · decide
  · intro k h env
    exact (Seven.recognize (make _ _ (by omega)) h env).trans (coord k h _)
  · intro k h f right
    exact Seven.exactTwo.2 k h f (fun x => (right x).trans (coord k h x).symm)

#print axioms three
#print axioms seven
end ToRecognizeOne
