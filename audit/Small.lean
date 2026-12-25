import ToRecognizeOne

/-! A common rank-one definition for all one- and two-element bases at caps two and three.
The two elements need not be distinct. The finite calculation uses only kernel reduction. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
namespace Small
open H3.Alphabet H3.Oracle
universe u v

def disj (p q : Sentence) : Sentence := .neg (.both (.neg p) (.neg q))

def test : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let a := Term.mul x x
  let b := Term.mul x y
  let c := Term.mul y x
  let d := Term.mul y y
  let P := Sentence.all 1 (.eq b d)
  let Q := Sentence.some 1 (.both (.neg (.eq y a)) (.eq y b))
  let R := Sentence.some 1 (.both (.eq x c) (.eq y d))
  let U := Sentence.some 1 (.both (.eq x c) (.neg (.eq a d)))
  let V := Sentence.some 1 (.both (.neg (.eq y b)) (.eq b d))
  let W := Sentence.some 1 (.both (.eq y b) (.neg (.eq y d)))
  disj P (.both Q (.both (.imp R (.neg (.both U V))) (.imp (.neg R) W)))

theorem rank : test.depth=1 ∧ test.scope [0]=true ∧ test.scope []=false :=
  ⟨rfl,rfl,rfl⟩

abbrev C := Nat × Nat
def score (k : Nat) (l : List Bool) : C := (counts k l false,counts k l true)
def word (z : C) := List.replicate z.1 false ++ List.replicate z.2 true

def all (k : Nat) (two : Bool) : List C :=
  ((List.range (k+1)).flatMap fun i =>
    (List.range (if two then k+1 else 1)).map fun j => (i,j)).filter fun t => 0 < t.1+t.2

def mult (k : Nat) (s : Op Bool) (x y : C) := score k (pairs s (word x) (word y))

def run (L : List C) (f : Op C) (x : C) : Bool :=
  let a := f x x
  let P := L.all fun y => f x y == f y y
  let Q := L.any fun y => y != a && y == f x y
  let R := L.any fun y => x == f y x && y == f y y
  let U := L.any fun y => x == f y x && a != f y y
  let V := L.any fun y => y != f x y && f x y == f y y
  let W := L.any fun y => y == f x y && y != f y y
  P || (Q && (if R then !(U && V) else W))

def table (a b c d : Bool) : Op Bool
  | false,false => a
  | false,true => b
  | true,false => c
  | true,true => d

def ok (k : Nat) (two : Bool) (s : Op Bool) : Bool :=
  let L := all k two
  L.all fun x => run L (mult k s) x == (x.1+x.2 == 1)

theorem single : ok 2 false (table false false false false) = true ∧
    ok 3 false (table false false false false) = true := by decide +kernel

theorem double : ∀ a b c d : Bool, ok 2 true (table a b c d) = true ∧
    ok 3 true (table a b c d) = true := by decide +kernel

#print axioms rank
#print axioms single
#print axioms double
end Small

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Small
open H3.Alphabet H3.Oracle
universe u v
variable {A : Type u} [DecidableEq A] {T : Type v} {k : Nat}
  {s : Op A} {m : Op T} {p : List A → T}

def tag (a i : A) : Bool := decide (i ≠ a)
def back (a b : A) : Bool → A
  | false => a
  | true => b

def direct (a b : A) (s : Op A) : Op Bool := fun i j => tag a (s (back a b i) (back a b j))

theorem backed {a b : A} (h : ∀ i, i=a ∨ i=b) (i : A) : back a b (tag a i) = i := by
  by_cases e : i=a
  · simp [e,tag,back]
  · have same := (h i).resolve_left e
    subst i
    simp [tag,back,e]

theorem lift {a b : A} (h : ∀ i, i=a ∨ i=b) (s : Op A) (l r : List A) :
    (pairs s l r).map (tag a) = pairs (direct a b s) (l.map (tag a)) (r.map (tag a)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [pairs,List.flatMap_cons,List.map_cons,List.map_append,List.map_map] at *
    rw [ih]
    congr 2
    funext j
    simp [Function.comp,direct,backed h]

theorem scoreIff (l r : List Bool) :
    score k l=score k r ↔ counts k l=counts k r := by
  constructor
  · intro e
    simp only [score,Prod.mk.injEq] at e
    funext i
    cases i
    · exact e.1
    · exact e.2
  · intro e
    rw [score,score,e]

theorem normal (l : List Bool) :
    counts k l=counts k (word (score k l)) := by
  funext i
  cases i <;> simp [word,score,counts,List.count_replicate] <;> omega

theorem mem (t : C) (two : Bool) :
    t ∈ all k two ↔ t.1≤k ∧ t.2≤k ∧ (two=false → t.2=0) ∧ 0<t.1+t.2 := by
  rcases t with ⟨i,j⟩
  cases two <;> simp [all,List.mem_flatMap]
  · constructor
    · rintro ⟨⟨a,ha,rfl,e⟩,g⟩
      omega
    · intro g
      exact ⟨⟨i,by omega,rfl,by omega⟩,by omega⟩
  · omega

noncomputable def val (P : presents k s m p) (a : A) (x : T) : C :=
  score k ((P.rep x).map (tag a))

theorem value (P : presents k s m p) (a : A) {l : List A} (hl : l ≠ []) :
    val P a (p l) = score k (l.map (tag a)) := by
  unfold val
  exact (scoreIff _ _).mpr (mapSame (tag a)
    ((P.agree (P.ne _) hl).mp (P.back _)))

theorem inj (P : presents k s m p) {a b : A} (h : ∀ i, i=a ∨ i=b) {x y : T}
    (g : val P a x=val P a y) : x=y := by
  have e := mapSame (back a b) ((scoreIff _ _).mp g)
  have q : back a b ∘ tag a = id := funext (backed h)
  simp only [List.map_map,q,List.map_id] at e
  have r := (P.agree (P.ne x) (P.ne y)).mpr e
  rwa [P.back,P.back] at r

theorem prod (P : presents k s m p) {a b : A} (h : ∀ i, i=a ∨ i=b) (x y : T) :
    val P a (m x y) = mult k (direct a b s) (val P a x) (val P a y) := by
  have g := P.mix (P.ne x) (P.ne y)
  rw [P.back,P.back] at g
  rw [g,value P a (pairNe _ (P.ne x) (P.ne y)),lift h]
  exact (scoreIff _ _).mpr (pairSame _ (normal _) (normal _))

theorem range (P : presents k s m p) {a b : A} (h : ∀ i, i=a ∨ i=b) (x : T) :
    val P a x ∈ all k (tag a b) := by
  rw [mem]
  unfold val score counts
  refine ⟨Nat.min_le_left _ _,Nat.min_le_left _ _,?_,?_⟩
  · intro r
    have q : ∀ i, tag a i=false := by
      intro i
      rcases h i with rfl|rfl
      · simp [tag]
      · exact r
    have n : true ∉ (P.rep x).map (tag a) := by simp [q]
    rw [List.count_eq_zero_of_not_mem n,Nat.min_zero]
  · obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (P.ne x)
    have n := List.count_pos_iff.mpr (List.mem_map_of_mem (f:=tag a) hi)
    have hp := P.1
    cases t : tag a i <;> rw [t] at n <;> omega

theorem onto (P : presents k s m p) (a b : A) (t : C) (ht : t ∈ all k (tag a b)) :
    ∃ x, val P a x=t := by
  rcases t with ⟨i,j⟩
  rw [mem] at ht
  dsimp only at ht
  let l := List.replicate i a ++ List.replicate j b
  have non : l ≠ [] := by
    intro e
    have z := congrArg List.length e
    simp [l] at z
    omega
  refine ⟨p l, ?_⟩
  rw [value P a non]
  have ta : tag a a=false := by simp [tag]
  cases e : tag a b
  · have z := ht.2.2.1 e
    simp [l,z,ta,score,counts,List.count_replicate,Nat.min_eq_right ht.1]
  · simp [l,ta,e,score,counts,List.count_replicate,Nat.min_eq_right ht.1,Nat.min_eq_right ht.2.1]

theorem one (P : presents k s m p) (hk : 2 ≤ k) {a b : A} (h : ∀ i, i=a ∨ i=b) (x : T) :
    (val P a x).1 + (val P a x).2 = 1 ↔ letter p x := by
  have f : val P a (p [a]) = (1,0) := by
    rw [value P a (by simp)]
    simp [tag,score,counts,show min k 1=1 by omega]
  constructor
  · intro g
    have w := (mem _ _).mp (range P h x)
    by_cases t : (val P a x).2=0
    · exact ⟨a,inj P h (by rw [f]; exact Prod.ext (by dsimp; omega) t.symm)⟩
    · have pos : tag a b=true := by
        cases e : tag a b
        · exact (t (w.2.2.1 e)).elim
        · rfl
      have q : val P a (p [b]) = (0,1) := by
        rw [value P a (by simp)]
        simp [score,pos,counts,show min k 1=1 by omega]
      exact ⟨b,inj P h (by rw [q]; exact Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
  · rintro ⟨i,rfl⟩
    rw [value P a (by simp)]
    cases e : tag a i <;> simp [score,e,counts,show min k 1=1 by omega]

theorem some (P : presents k s m p) {a b : A} (h : ∀ i, i=a ∨ i=b)
    (g : C → Bool) (f : T → Prop) (t : ∀ y, g (val P a y) = true ↔ f y) :
    (all k (tag a b)).any g = true ↔ ∃ y, f y := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z,hz,u⟩
    obtain ⟨y,rfl⟩ := onto P a b z hz
    exact ⟨y,(t y).mp u⟩
  · rintro ⟨y,hy⟩
    exact ⟨_,range P h y,(t y).mpr hy⟩

theorem every (P : presents k s m p) {a b : A} (h : ∀ i, i=a ∨ i=b)
    (g : C → Bool) (f : T → Prop) (t : ∀ y, g (val P a y) = true ↔ f y) :
    (all k (tag a b)).all g = true ↔ ∀ y, f y := by
  rw [List.all_eq_true]
  constructor
  · intro t₁ y
    exact (t y).mp (t₁ _ (range P h y))
  · intro t₁ z hz
    obtain ⟨y,rfl⟩ := onto P a b z hz
    exact (t y).mpr (t₁ y)

theorem tables (a b : A) (h : ∀ i, i=a ∨ i=b) (s : Op A) (hk : k=2 ∨ k=3) :
    ok k (tag a b) (direct a b s)=true := by
  by_cases ne : b=a
  · subst b
    have e : direct a a s = table false false false false := by
      funext i j
      have da : s a a = a := (h (s a a)).elim id id
      cases i <;> cases j <;> simp [table,direct,back,da,tag]
    rw [e,show tag a a=false by simp [tag]]
    rcases hk with rfl|rfl
    · exact single.1
    · exact single.2
  · let u := direct a b s
    have e : direct a b s = table (u false false) (u false true) (u true false) (u true true) := by
      funext i j
      cases i <;> cases j <;> rfl
    rw [e,show tag a b=true by simp [tag,ne]]
    rcases hk with rfl|rfl
    · exact (double _ _ _ _).1
    · exact (double _ _ _ _).2

theorem read (M : presents k s m p) {a b : A} (h : ∀ i, i=a ∨ i=b)
    (e : Nat → T) :
    run (all k (tag a b)) (mult k (direct a b s)) (val M a (e 0)) = true ↔ test.read m e := by
  let x := e 0
  let z := val M a x
  let L := all k (tag a b)
  let f := mult k (direct a b s)
  have eq (u v : T) : val M a u = val M a v ↔ u=v := ⟨inj M h, congrArg _⟩
  have P : (L.all fun y => f z y == f y y) = true ↔ (∀ y, m x y = m y y) := by
    apply every M h
    intro y
    simp [f,z,← prod M h,eq]
  have Q : (L.any fun y => y != f z z && y == f z y) = true ↔ (∃ y, y ≠ m x x ∧ y = m x y) := by
    apply some M h
    intro y
    simp [f,z,← prod M h,eq]
  have R : (L.any fun y => z == f y z && y == f y y) = true ↔ (∃ y, x = m y x ∧ y = m y y) := by
    apply some M h
    intro y
    simp [f,z,← prod M h,eq]
  have U : (L.any fun y => z == f y z && f z z != f y y) = true ↔ (∃ y, x = m y x ∧ m x x ≠ m y y) := by
    apply some M h
    intro y
    simp [f,z,← prod M h,eq]
  have V : (L.any fun y => y != f z y && f z y == f y y) = true ↔ (∃ y, y ≠ m x y ∧ m x y = m y y) := by
    apply some M h
    intro y
    simp [f,z,← prod M h,eq]
  have W : (L.any fun y => y == f z y && y != f y y) = true ↔ (∃ y, y=m x y ∧ y ≠ m y y) := by
    apply some M h
    intro y
    simp [f,z,← prod M h,eq]
  change run L f z = true ↔ ¬(¬(∀ y, m x y = m y y) ∧
    ¬((∃ y, y ≠ m x x ∧ y=m x y) ∧
      ((∃ y, x=m y x ∧ y=m y y) → ¬((∃ y, x=m y x ∧ m x x ≠ m y y) ∧
                                    (∃ y, y≠m x y ∧ m x y=m y y))) ∧
      (¬(∃ y, x=m y x ∧ y=m y y) → (∃ y, y=m x y ∧ y≠m y y))))
  unfold run
  dsimp only
  rw [Bool.or_eq_true,Bool.and_eq_true,P,Q]
  have deMorgan (X Y : Prop) : (¬(¬X ∧ ¬Y)) ↔ (X ∨ Y) := by
    constructor
    · intro g
      by_cases hx : X
      · exact .inl hx
      · exact .inr (Classical.byContradiction fun hn => g ⟨hx,hn⟩)
    · rintro (hx|hy) ⟨n,l⟩
      · exact n hx
      · exact l hy
  have notB (u : Bool) : (!u)=true ↔ ¬u=true := by cases u <;> decide
  rw [deMorgan]
  split
  · rename_i r
    have c := R.mp r
    rw [notB,Bool.and_eq_true,U,V]
    simp only [c,true_implies,not_true,false_implies,and_true]
  · rename_i r
    have c := mt R.mpr r
    rw [W]
    simp only [c,true_implies,not_false_eq_true,false_implies,true_and]

theorem recognize (M : presents k s m p) (hk : k=2 ∨ k=3)
    {a b : A} (h : ∀ i, i=a ∨ i=b) (e : Nat → T) :
    test.read m e ↔ letter p (e 0) := by
  rw [← read M h,← one M (by omega) h]
  have g := List.all_eq_true.mp (tables a b h s hk) _ (range M h (e 0))
  rw [beq_iff_eq.mp g,beq_iff_eq]

theorem leastBase :
    ∃ φ : Sentence, φ.depth = 1 ∧ φ.scope [0]=true ∧ φ.scope []=false ∧
      ∀ k : Nat, (k=2 ∨ k=3) →
      ∀ (S : Type u) [DecidableEq S] (s : Op S) (a b : S),
        (∀ i, i=a ∨ i=b) → ∀ env : Nat → Carrier S k,
          (φ.read (multiply s a k) env ↔
            ∃ i, (env 0).val i=1 ∧ ∀ j, j≠i → (env 0).val j=0) := by
  refine ⟨test,rank.1,rank.2.1,rank.2.2,?_⟩
  intro k hk S inst s a b h env
  have M := make s a (show 0<k by omega)
  have eq (x : Carrier S k) : M.atN x = x.val := by
    obtain ⟨w,hw,rfl⟩ := M.2.1 x
    rw [enc a k _ hw]
    exact funext (M.eval hw)
  rw [recognize M hk h, numbers M, eq]

#print axioms tables
#print axioms prod
#print axioms read
#print axioms recognize
#print axioms leastBase
end Small

namespace Small
open H3.Alphabet H3.Oracle RankLower
universe w
/-- Exactly three letters are needed to defeat rank one at either small
cap. The upper part is uniform over all bases with at most two letters. -/
theorem minimumBase (k : Nat) (hk : k=2 ∨ k=3) :
    (∃ q : Sentence, q.depth = 1 ∧ q.scope [0] = true ∧ q.scope [] = false ∧
      ∀ (A : Type w) [DecidableEq A] (op : Op A) (a b : A),
        (∀ i, i=a ∨ i=b) → ∀ ρ : Nat → Carrier A k,
          (q.read (multiply op a k) ρ ↔
            ∃ i, (ρ 0).val i=1 ∧ ∀ j, j≠i → (ρ 0).val j=0)) ∧
    (∃ x y z : Sym, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ i, i=x ∨ i=y ∨ i=z) ∧
    (∀ q : Sentence, RankJump.diagonal k q → 2 ≤ q.depth) := by
  obtain ⟨q,d,h,g,all⟩ := leastBase.{w}
  refine ⟨⟨q,d,h,g,all k hk⟩,⟨.zero,.b,.c,by decide,by decide,by decide,?_⟩,?_⟩
  · intro i; cases i <;> simp
  · intro p hp
    have bound := (RankJump.lowerDiagonal (k:=k) (by omega) p hp).2
    rwa [if_pos (show k ≤ 3 by omega)] at bound

#print axioms minimumBase
end Small
