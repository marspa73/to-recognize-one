import ToRecognizeOne

/-!
# A sharp rank-one special case
All variables in the logical tests range over the multiset magma.
The laws imposed on the base need no associativity or finiteness.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace RankOne
open H3.Alphabet H3.Oracle
universe u v
variable {A : Type u} [DecidableEq A] {T : Type v} {m : Op T}
  {s : Op A} {c : Nat} {p : List A → T}

def cancels (s : Op A) : Prop :=
  ∀ a i j, s i a = s j a → i = j

def available (s : Op A) : Prop := ∀ i, ∃ j, s i (s j i) = i

def baseTest (m : Op T) (x : T) : Prop :=
  (∃ y, m x (m y x) = x) ∧ ∀ y, m y x = m x x → y = x

def loopTest (m : Op T) (x : T) : Prop :=
  baseTest m x ∧ ∀ y, m x y = x → m y y = y

def short : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  let yx := Term.mul y x
  .both (.some 1 (.eq (.mul x yx) x))
    (.all 1 (.imp (.eq yx (.mul x x)) (.eq y x)))

def extra : Sentence :=
  let x := Term.var 0
  let y := Term.var 1
  .both short (.all 1 (.imp (.eq (.mul x y) x) (.eq (.mul y y) y)))

theorem scopeAndRank :
    short.depth = 1 ∧ short.scope [0] = true ∧ short.scope [] = false ∧
    extra.depth = 1 ∧ extra.scope [0] = true ∧ extra.scope [] = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem meanings (op : Op T) (e : Nat → T) :
    (short.read op e ↔ baseTest op (e 0)) ∧
    (extra.read op e ↔ loopTest op (e 0)) := ⟨Iff.rfl,Iff.rfl⟩

theorem countEmb (H : cancels s) (a i : A) (l : List A) :
    (l.map (fun b => s b a)).count (s i a) = l.count i := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.count_cons,List.count_cons,ih]
    by_cases e : b=i
    · subst b
      simp
    · have d : s b a ≠ s i a := fun h => e (H a b i h)
      simp [e, d, Ne.symm e, Ne.symm d]

theorem reindex (P : presents c s m p) (H : cancels s) (X : T) (a i : A) :
    P.atN (m X (p [a])) (s i a) = P.atN X i := by
  rw [P.rightN, pairAtom, countEmb H]
  exact Nat.min_eq_right (P.bound X i)

theorem preservesSize (P : presents c s m p) (H : cancels s) (X : T) (a : A) :
    P.wt (m X (p [a])) = P.wt X := by
  have g (j : A) : ((P.rep X).map fun b => s b a).count j =
      (P.rep (m X (p [a]))).count j := by
    by_cases hj : j ∈ (P.rep X).map fun b => s b a
    · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
      rw [countEmb H]
      exact (reindex P H X a b).symm
    · have z := List.count_eq_zero_of_not_mem hj
      change _ = P.atN _ _
      rw [P.rightN, pairAtom, z, Nat.min_zero]
  have b := lengthMono (fun j => Nat.le_of_eq (g j))
  rw [List.length_map] at b
  exact Nat.le_antisymm (P.small X a) b

theorem fixes (P : presents c s m p) (H : cancels s) {X U : T}
    (e : m X U = X) {a : A} (ha : 0 < P.atN U a) : m X (p [a]) = X := by
  apply P.weightEq
  · intro i
    have q := under P X ha i
    rwa [e] at q
  · exact Nat.le_of_eq (preservesSize P H X a).symm

theorem passes (P : presents c s m p) (H : cancels s) (E : available s)
    (a : A) : baseTest m (p [a]) := by
  obtain ⟨b,h⟩ := E a
  refine ⟨⟨p [b], by rw [P.one,P.one,h]⟩, ?_⟩
  intro Y eq
  apply P.ext
  intro i
  rw [← reindex P H Y a i,eq,reindex P H]

theorem saturated (P : presents c s m p) (H : cancels s) {X U : T}
    (e : m X U = X) (big : ¬letter p U) : P.fill X = X :=
  many P big e (fun _ ha => fixes P H e ha)

theorem only (P : presents c s m p) (H : cancels s) (hc : 2 ≤ c)
    {X : T} (h : baseTest m X) : letter p X := by
  obtain ⟨⟨Y,e⟩,f⟩ := h
  apply Classical.byContradiction
  intro big
  have full := saturated P H e (fun u => big (((P.singleProd hc _ _).mp u).2))
  obtain ⟨w,hw,thin⟩ := P.thin X
  have eq : m w X = m X X := by
    calc
      m w X = m w (P.fill X) := by rw [full]
      _ = m (P.fill w) X := (P.center.right _ _).symm.trans (P.center.left _ _)
      _ = m X X := by rw [P.fillEq hw,full]
  have iden := f _ eq
  obtain ⟨i,hi⟩ := P.pos X
  have sat := P.filled X i
  rw [full,if_pos hi] at sat
  rw [iden] at thin
  have := thin i
  omega

theorem rightCancel (P : presents c s m p) (H : cancels s) (E : available s)
    (hc : 2 ≤ c) (env : Nat → T) :
    short.read m env ↔ letter p (env 0) := by
  rw [(meanings m env).1]
  refine ⟨only P H hc, ?_⟩
  rintro ⟨i,e⟩
  rw [← e]
  exact passes P H E i

/-- Every loop has these laws. Only a right identity and left inverses
are needed in addition to the two cancellation laws. -/
structure Laws (s : Op A) (e : A) : Prop where
  rc : cancels s
  lc : ∀ a i j, s a i = s a j → i = j
  right : ∀ i, s i e = i
  inv : ∀ i, ∃ j, s j i = e

variable {e : A}

omit [DecidableEq A] in
theorem Laws.avail (G : Laws s e) : available s := by
  intro i
  obtain ⟨j,h⟩ := G.inv i
  exact ⟨j, by rw [h,G.right]⟩

theorem oneSupport (P : presents 1 s m p) {Y : T} {a : A}
    (h : ∀ i, 0 < P.atN Y i → i = a) : Y = p [a] := by
  obtain ⟨b,hb⟩ := P.pos Y
  rw [h b hb] at hb
  apply P.ext
  intro i
  rw [P.atSingle]
  have := P.bound Y i
  split
  · rename_i hi
    subst i
    omega
  · rename_i hi
    have n : ¬ 0 < P.atN Y i := fun w => hi (h i w).symm
    omega

theorem loopPass (P : presents c s m p) (G : Laws s e)
    (a : A) : loopTest m (p [a]) := by
  refine ⟨passes P G.rc G.avail a,?_⟩
  intro y hy
  have h (i : A) (hi : 0 < P.atN y i) : i = e := by
    have pos := (P.inLeft a y (s a i)).mpr ⟨i,hi,rfl⟩
    rw [hy] at pos
    exact G.lc a i e ((P.singleBack pos).symm.trans (G.right a).symm)
  have eq : y = p [e] := by
    by_cases hc : 2 ≤ c
    · have u : letter p (m (p [a]) y) := ⟨a,hy.symm⟩
      obtain ⟨i,hi⟩ := ((P.singleProd hc _ _).mp u).2
      have w := h i (by rw [← hi]; exact P.unitPos _)
      rw [← hi,w]
    · have := P.1
      have he : c=1 := by omega
      subst c
      exact oneSupport P h
  rw [eq,P.one,G.right]

theorem oneOnly (P : presents 1 s m p) (G : Laws s e)
    {X : T} (h : loopTest m X) : letter p X := by
  obtain ⟨⟨⟨Y,hY⟩,_⟩, f⟩ := h
  have forced (i : A) (hi : 0 < P.atN (m Y X) i) : i = e := by
    have g := f (p [i]) (fixes P G.rc hY hi)
    rw [P.one] at g
    exact G.lc i i e ((P.single g).trans (G.right i).symm)
  obtain ⟨b,hb⟩ := P.pos Y
  have hit (i : A) (hi : 0 < P.atN X i) : s b i = e :=
    forced _ ((P.inProd Y X _).mpr ⟨b,hb,i,hi,rfl⟩)
  obtain ⟨a,ha⟩ := P.pos X
  exact ⟨a, (oneSupport P (fun i h0 => G.lc b i a ((hit i h0).trans (hit a ha).symm))).symm⟩

theorem loops (P : presents c s m p) (G : Laws s e) (env : Nat → T) :
    extra.read m env ↔ letter p (env 0) := by
  rw [(meanings m env).2]
  constructor
  · intro h
    by_cases hc : 2 ≤ c
    · exact only P G.rc hc h.1
    have := P.1
    have he : c=1 := by omega
    subst c
    exact oneOnly P G h
  · rintro ⟨i,hi⟩
    rw [← hi]
    exact loopPass P G i

/-- Each right translation is bijective and each left translation
is surjective in a quasigroup. -/
theorem quasigroups (P : presents c s m p) (H : cancels s)
    (L : ∀ a b, ∃ v, s a v = b) (R : ∀ a b, ∃ v, s v a = b)
    (hc : 2 ≤ c) (env : Nat → T) :
    short.read m env ↔ letter p (env 0) := by
  apply rightCancel P H _ hc
  intro a
  obtain ⟨v,hv⟩ := L a a
  obtain ⟨w,hw⟩ := R a v
  exact ⟨w,by rw [hw,hv]⟩

/-- All idempotents satisfy the same unary quantifier-free formulas,
even with unbounded term depth. -/
theorem zeroRound {x y : T} (hx : m x x = x) (hy : m y y = y)
    (q : Sentence) (hq : q.depth = 0) :
    q.read m (fun _ => x) ↔ q.read m (fun _ => y) := by
  let R : T → T → Prop := fun a b => a=x ∧ b=y
  have g : RankLower.good m R := by
    rintro a b c d ⟨rfl,rfl⟩ ⟨e1,e2⟩
    subst c d
    exact ⟨⟨fun _ => rfl,fun _ => rfl⟩,hx,hy⟩
  exact RankLower.ground g (fun _ => ⟨rfl,rfl⟩) q (Nat.le_of_eq hq)

theorem needOne (P : presents c s m p) (hc : 2 ≤ c) {i : A} (hi : s i i = i)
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

/-- A two-element group at cap one. Its identity singleton and the whole
group are distinct idempotents. The statement holds for any presentation. -/
theorem needOneAtOne {b : List Bool → T} (P : presents 1 Bool.xor m b)
    (q : Sentence) (h : ∀ x, q.read m (fun _ => x) ↔ letter b x) : 1 ≤ q.depth := by
  have x : m (b [false]) (b [false]) = b [false] := by rw [P.one]; rfl
  have y : m (b [false,true]) (b [false,true]) = b [false,true] := by
    rw [P.mix (by simp) (by simp)]
    apply (P.agree (by decide) (by decide)).mpr
    funext i
    cases i <;> decide
  by_cases q0 : q.depth = 0
  · obtain ⟨j,hj⟩ := (h _).mp ((zeroRound x y q q0).mp ((h _).mpr ⟨false,rfl⟩))
    have eq := (P.agree (by simp) (by simp)).mp hj
    have e0 := congrFun eq false
    have e1 := congrFun eq true
    cases j
    · contradiction
    · contradiction
  · omega

theorem boolLaws : Laws Bool.xor false := by
  constructor
  · intro a i j
    cases a <;> cases i <;> cases j <;> decide
  · intro a i j
    cases a <;> cases i <;> cases j <;> decide
  · intro i
    cases i <;> rfl
  · intro i
    exact ⟨i,by cases i <;> rfl⟩

theorem sharpOnBool {k : Nat} {b : List Bool → T}
    (P : presents k Bool.xor m b) :
    (∀ x, extra.read m (fun _ => x) ↔ letter b x) ∧
    ∀ q : Sentence, (∀ x, q.read m (fun _ => x) ↔ letter b x) → 1 ≤ q.depth := by
  refine ⟨fun x => loops P boolLaws (fun _ => x),?_⟩
  by_cases hc : 2 ≤ k
  · exact needOne P hc (i:=false) rfl
  · have := P.1
    have he : k=1 := by omega
    subst k
    exact needOneAtOne P

#print axioms scopeAndRank
#print axioms meanings
#print axioms rightCancel
#print axioms quasigroups
#print axioms loops
#print axioms needOne
#print axioms sharpOnBool
end RankOne
