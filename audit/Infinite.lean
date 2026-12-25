import ToRecognizeOne

/-!
# An infinite obstruction to the particular rank-four formula

The commutative base is the set of nonnegative integers. There is
no finite truncation in the argument. The same two-element multiset
passes the finite test at every cap at least two. No lower bound
against other formulas of rank four is claimed.
-/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Unbounded
open H3.Alphabet H3.Oracle
universe u

def s (i j : Nat) : Nat := if i % 2 = j % 2 then max i j + 1 else 0
def shift (n i : Nat) : Nat := max i (2*n + i%2)
def move (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => shift n i + 1

theorem symmetry (i j : Nat) : s i j = s j i := by
  unfold s
  split <;> split <;> omega

theorem parity (n i : Nat) : shift n i % 2 = i % 2 := by
  unfold shift
  omega

theorem over (n i : Nat) : n ≤ shift n i := by
  unfold shift
  omega

theorem twice (n i : Nat) : shift n (shift n i) = shift n i := by
  change max (shift n i) (2*n+shift n i%2) = _
  rw [parity]
  unfold shift
  omega

theorem liftRight (n i j : Nat) : s i (shift n j) = move n (s i j) := by
  unfold s
  rw [parity]
  split
  · rename_i h
    rw [move]
    unfold shift
    omega
  · rfl

theorem liftLeft (n i j : Nat) : s (shift n i) j = move n (s i j) := by
  rw [symmetry,liftRight,symmetry i]

theorem liftBoth (n i j : Nat) : s (shift n i) (shift n j) = move n (s i j) := by
  rw [liftRight,← liftLeft n (shift n i) j,twice,liftLeft]

def kind : Nat → Bool
  | 0 => false
  | _+1 => true

def tail : List Nat → List Nat
  | [] => []
  | 0::l => tail l
  | (n+1)::l => n::tail l

theorem shape (l : List Nat) :
    (l.map kind).count false = l.count 0 ∧
    (l.map kind).count true = (tail l).length ∧
    ∀ i, (tail l).count i = l.count (i+1) := by
  induction l with
  | nil => simp [tail]
  | cons n l ih =>
    cases n with
    | zero => simp [tail,kind, List.count_cons,ih.1,ih.2.1,ih.2.2]
    | succ n => simp [tail,kind,List.count_cons,ih.1,ih.2.1,ih.2.2]

def pair : List Nat := [0,1]

theorem pairAt (j : Nat) :
    (s 0 j = 0 ∧ s 1 j = j+1) ∨ (s 0 j = j+1 ∧ s 1 j = 0) := by
  unfold s
  split <;> split <;> omega

theorem pairCounts (l : List Nat) :
    (pairs s pair l).count 0 = l.length ∧
    ∀ i, (pairs s pair l).count (i+1) = l.count i := by
  induction l with
  | nil => simp [pairs,pair]
  | cons j l ih =>
    simp only [pairs, pair, List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.count_append,List.map_cons,List.length_cons] at ih ⊢
    rcases pairAt j with ⟨h,u⟩|⟨h,u⟩ <;>
      simp [h,u,List.count_cons,ih.1,ih.2] <;> constructor
    all_goals first | omega | (intro i; have := ih.2 i; omega)

def balanced (k : Nat) (l : List Nat) : Prop :=
  counts k (l.map kind) false = counts k (l.map kind) true

theorem balance (k : Nat) (l : List Nat) :
    balanced k l ↔ min k (l.count 0) = min k (tail l).length := by
  simp only [balanced,counts,(shape l).1,(shape l).2.1]

theorem pairGood (k : Nat) (l : List Nat) : balanced k (pairs s pair l) := by
  apply (balance k _).mpr
  have eq : ∀ i, (tail (pairs s pair l)).count i = l.count i :=
    fun i => ((shape _).2.2 _).trans ((pairCounts l).2 _)
  have t := Nat.le_antisymm (lengthMono (fun i => Nat.le_of_eq (eq i)))
    (lengthMono (fun i => Nat.le_of_eq (eq i).symm))
  rw [(pairCounts l).1,t]

theorem tailNonempty {l : List Nat} {k : Nat} (hk : 0 < k) (hl : l ≠ [])
    (h : balanced k l) : tail l ≠ [] := by
  intro t
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil l hl
  have pos := List.count_pos_iff.mpr hi
  cases i with
  | zero =>
    have e := (balance k l).mp h
    rw [t,List.length_nil] at e
    omega
  | succ i =>
    rw [← (shape l).2.2 i,t,List.count_nil] at pos
    omega

theorem build {k : Nat} {l : List Nat} (h : balanced k l) :
    counts k (pairs s pair (tail l)) = counts k l := by
  funext i
  cases i with
  | zero =>
    unfold counts
    rw [(pairCounts _).1, (balance _ _).mp h]
  | succ i =>
    unfold counts
    rw [(pairCounts _).2,(shape _).2.2]

theorem moved (k n : Nat) (l : List Nat) :
    balanced k (l.map (move n)) ↔ balanced k l := by
  have e : kind ∘ move n = kind := by
    funext i
    cases i <;> rfl
  simp only [balanced,List.map_map,e]

variable {T : Type u} {m : Op T} {p : List Nat → T} {k : Nat}

theorem row (P : presents k s m p) (l : List Nat) (ne : l ≠ []) :
    InRow m (p pair) (p l) ↔ balanced k l := by
  have np : pair ≠ [] := by decide
  constructor
  · rintro ⟨v,e⟩
    obtain ⟨w,hw,rfl⟩ := P.2.1 v
    rw [P.mix np hw] at e
    have h := mapSame kind ((P.agree (pairNe s np hw) ne).mp e)
    unfold balanced
    rw [← h]
    exact pairGood _ _
  · intro h
    have hw := tailNonempty P.1 ne h
    exact ⟨p (tail l),(P.mix np hw).trans ((P.agree (pairNe s np hw) ne).mpr (build h))⟩

theorem pairsMove {f g : Nat → Nat} {n : Nat}
    (ok : ∀ i j, s (f i) (g j) = move n (s i j)) (l v : List Nat) :
    pairs s (l.map f) (v.map g) = (pairs s l v).map (move n) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold pairs at ih ⊢
    have e : s (f i) ∘ g = move n ∘ s i := funext (ok i)
    simp only [List.map_map] at ih
    simp only [List.map_cons,List.flatMap_cons,List.map_append,List.map_map,e,ih]

theorem shiftedProduct (P : presents k s m p) {f g : Nat → Nat} {n : Nat}
    (ok : ∀ i j, s (f i) (g j) = move n (s i j)) {l v : List Nat}
    (hl : l ≠ []) (hv : v ≠ []) :
    m (p (l.map f)) (p (v.map g)) = p ((pairs s l v).map (move n)) := by
  rw [P.mix (by simpa using hl) (by simpa using hv),pairsMove ok]

/-- The square has a positive label below all positive labels in the
shifted column. In particular the square is absent from that column. -/
theorem misses (P : presents k s m p) {v : List Nat} {i : Nat}
    (hv : v ≠ []) (hi : i ∈ v) (u : T) :
    m u (p (v.map (shift (i+1)))) ≠ m (p v) (p v) := by
  have ip : 0 < P.atN (p v) i := (P.mem hv i).mpr hi
  have hit := (P.inProd (p v) (p v) (i+1)).mpr
    ⟨i,ip,i,ip, by simp [s]⟩
  intro eq
  rw [← eq] at hit
  obtain ⟨j,_,a,ha,g⟩ := (P.inProd _ _ _).mp hit
  rw [P.mem (by simpa using hv)] at ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  have := over (i+1) b
  unfold s at g
  split at g <;> omega

theorem always (P : presents k s m p) (t : T) :
    ∃ z, RankFour.step m (p pair) t z := by
  obtain ⟨v,hv,rfl⟩ := P.2.1 t
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil v hv
  let n := i+1
  have rt (l : List Nat) (hl : l ≠ []) :
      m (p l) (p (v.map (shift n))) = p ((pairs s l v).map (move n)) := by
    simpa only [List.map_id_fun] using
      shiftedProduct P (f:=id) (g:=shift n) (n:=n) (liftRight n) hl hv
  refine ⟨p (v.map (shift n)), misses P hv hi,?_,?_⟩
  · intro u
    obtain ⟨l,hl,rfl⟩ := P.2.1 u
    have lt : m (p (l.map (shift n))) (p v) = p ((pairs s l v).map (move n)) := by
      simpa only [List.map_id_fun] using
        shiftedProduct P (f:=shift n) (g:=id) (n:=n) (liftLeft n) hl hv
    exact ⟨p (l.map (shift n)),(rt l hl).trans lt.symm,
      lt.trans (shiftedProduct P (liftBoth n) hl hv).symm⟩
  · intro u
    obtain ⟨l,hl,rfl⟩ := P.2.1 u
    have h := pairNe s hl hv
    rw [rt l hl,P.mix hl hv,row P _ h,row P _ (by simpa using h)]
    exact (moved _ _ _).symm

theorem falsePositive (P : presents k s m p) (hk : 2 ≤ k) :
    RankFour.formula.read m (fun _ => p pair) ∧ ¬letter p (p pair) := by
  constructor
  · exact (RankFour.parse _ _).mpr (fun t _ => always P t)
  · intro single
    have e := (P.singleCount hk (by decide : pair ≠ [])).mp single
    exact (by decide : pair.length ≠ 1) e

theorem failure (k : Nat) (hk : 2 ≤ k) :
    ∃ x : Carrier Nat k, RankFour.formula.read (multiply s 0 k) (fun _ => x) ∧
      ¬ (∃ i, x.val i = 1 ∧ ∀ j, j ≠ i → x.val j = 0) := by
  have hp : 0 < k := by omega
  have P := make s 0 hp
  obtain ⟨sat,no⟩ := falsePositive P hk
  refine ⟨encode 0 k pair,sat,?_⟩
  rw [numbers P] at no
  have e : P.atN (encode 0 k pair) = (encode 0 k pair).val := by
    rw [enc 0 k _ (by decide : pair ≠ [])]
    exact funext (P.eval (by decide : pair ≠ []))
  rwa [e] at no

/-- The same failure persists for the conjunction with the opposite test. -/
theorem both (P : presents k s m p) (hk : 2 ≤ k) :
    BothSides.test.read m (fun _ => p pair) ∧ ¬letter p (p pair) := by
  have e : BothSides.rev s = s := funext fun i => funext fun j => symmetry j i
  have Q := BothSides.opposite P
  rw [e] at Q
  refine ⟨(BothSides.parse _ _).mpr ?_,(falsePositive P hk).2⟩
  exact ⟨fun t _ => always P t, fun t _ => always Q t⟩

theorem unbounded (t n : Nat) : ∃ i, n < s i t := by
  refine ⟨shift n t, ?_⟩
  have g := over n t
  rw [s,if_pos (parity n t)]
  omega

theorem collisions (t : Nat) : ∃ i j, i ≠ j ∧ s i t = s j t := by
  refine ⟨t+1,t+3,by omega,?_⟩
  unfold s
  split <;> split <;> omega

theorem noRight (P : presents k s m p) (hk : 2 ≤ k) :
    ¬OneSide.hasUnit m := by
  rintro ⟨e,he⟩
  have fixed := he (p [1])
  have one : letter p (m (p [1]) e) := ⟨1,fixed.symm⟩
  obtain ⟨i,rfl⟩ := ((P.singleProd hk _ _).mp one).2
  rw [P.one] at fixed
  have eq : s 1 i = 1 := P.singleBack (by rw [fixed]; exact P.unitPos 1)
  unfold s at eq
  split at eq <;> omega

theorem allSix (P : presents k s m p) (hk : 2 ≤ k) :
    OneSide.test.read m (fun _ => p pair) ∧ ¬letter p (p pair) := by
  obtain ⟨sat,no⟩ := both P hk
  have e : BothSides.rev s = s := funext fun i => funext fun j => symmetry j i
  have Q := BothSides.opposite P
  rw [e] at Q
  let env : Nat → _ := fun _ => p pair
  refine ⟨?_,no⟩
  change BothSides.test.read m env ∧ OneSide.guarded.read m env ∧
    (BothSides.mirror OneSide.guarded).read m env
  rw [BothSides.interpretation,OneSide.sound P hk,OneSide.sound Q hk]
  exact ⟨sat,fun h => (noRight P hk h).elim,fun h => (noRight Q hk h).elim⟩

#print axioms noRight
#print axioms allSix
#print axioms both
#print axioms unbounded
#print axioms collisions
#print axioms symmetry
#print axioms liftBoth
#print axioms row
#print axioms misses
#print axioms always
#print axioms falsePositive
#print axioms failure
end Unbounded

namespace Unbounded
open H3.Alphabet

/-- This counterexample meets none of the sufficient hypotheses,
even with their stronger formulation in the proof. -/
theorem outside :
    ¬ (BothSides.good s ∨ OneSide.hasUnit s ∨ OneSide.hasUnit (BothSides.rev s)) := by
  have P := make s 0 (by decide : 0 < 2)
  obtain ⟨yes,no⟩ := allSix P (by decide)
  exact fun h => no ((OneSide.recognize P (by decide) h _).mp yes)

/-- Every choice of antecedent in either orientation fails on the same
input. In particular, deleting the marker does not fix this test. -/
theorem anyGuard {T : Type _} {k : Nat} {m : Op T} {p : List Nat → T}
    (P : presents k s m p) (hk : 2 ≤ k) :
    ¬letter p (p pair) ∧
    (∀ (G H : T → T → Prop),
      (∀ t, G (p pair) t → ∃ z, RankFour.step m (p pair) t z) ∧
      (∀ t, H (p pair) t → ∃ z, RankFour.step (BothSides.rev m) (p pair) t z)) ∧
    ¬OneSide.hasUnit m ∧ ¬OneSide.hasUnit (BothSides.rev m) := by
  have e : BothSides.rev s = s := funext fun i => funext fun j => symmetry j i
  have Q := BothSides.opposite P
  rw [e] at Q
  exact ⟨(allSix P hk).2,fun _ _ => ⟨fun t _ => always P t,fun t _ => always Q t⟩,
    noRight P hk,noRight Q hk⟩

#print axioms outside
#print axioms anyGuard
end Unbounded

namespace LocalColumn
open H3.Alphabet

def op (i j : Nat) : Nat :=
  if i = 0 ∨ j = 0 then 2 * (max i j + 1) else 2 * max i j + 1

theorem symmetric : BothSides.rev op = op := by
  funext i j
  unfold BothSides.rev op
  split <;> split <;> omega

theorem below : RankFour.injectiveBelow op := by
  refine ⟨0,?_⟩
  intro a sub i j eq
  obtain ⟨b,h⟩ := sub 1
  have ha : a = 0 := by
    unfold op at h
    split at h <;> split at h <;> omega
  subst a
  simp [op] at eq
  omega

def cancels (m : Op Nat) := ∀ a i j, m i a = m j a → i = j

theorem bound (l : List Nat) : ∃ b : Nat, ∀ a ∈ l, a ≤ b := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons t l ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨max t b,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | m
    · omega
    · have := h a m
      omega

/-- The local injectivity condition adds a commutative example outside
the union of all six printed classes. -/
theorem strict :
    BothSides.good op ∧
    ¬(RankFour.finiteColumn op ∨ RankFour.finiteColumn (BothSides.rev op) ∨
      cancels op ∨ cancels (BothSides.rev op) ∨
      OneSide.hasUnit op ∨ OneSide.hasUnit (BothSides.rev op)) := by
  have inf : ¬RankFour.finiteColumn op := by
    rintro ⟨a,L,h⟩
    obtain ⟨b,hb⟩ := bound L
    have v := hb _ (h (b+1))
    unfold op at v
    split at v <;> omega
  have bad : ¬cancels op := fun h => (by decide : (1 : Nat) ≠ 2) (h 2 1 2 rfl)
  have unit : ¬OneSide.hasUnit op := by
    rintro ⟨e,h⟩
    have v := h 0
    simp [op] at v
    omega
  rw [symmetric]
  exact ⟨Or.inr (Or.inl below),by simp [inf,bad,unit]⟩

theorem correct {k : Nat} (hk : 2 ≤ k) (env : Nat → Carrier Nat k) :
    OneSide.test.read (multiply op 0 k) env ↔ letter (encode 0 k) (env 0) :=
  OneSide.recognize (make op 0 (by omega)) hk (Or.inl strict.1) env
#print axioms strict
#print axioms correct
end LocalColumn
