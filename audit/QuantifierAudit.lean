import Exact

/-! A typed, single-free-slot spelling of the four witnesses. The cost of
translation is proved for all formulas, including negative occurrences. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace QuantifierAudit
open H3.Alphabet H3.Oracle AuditLogic RankLower RankJump
open RankLower.Sym (zero)
universe u

def count : {n : Nat} → Form n → Nat
  | _, .eq _ _ => 0
  | _, .both p q | _, .imp p q => count p + count q
  | _, .neg p => count p
  | _, .ex p | _, .all p => count p + 1

def level : {n : Nat} → Expr n → Nat
  | _, .ix _ => 0
  | _, .mul a b => max (level a) (level b) + 1

def sizeTerm : {n : Nat} → Form n → Nat
  | _, .eq a b => max (level a) (level b)
  | _, .both p q | _, .imp p q => max (sizeTerm p) (sizeTerm q)
  | _, .neg p | _, .ex p | _, .all p => sizeTerm p

theorem heights {n : Nat} (t : Expr n) : Economy.ht (Exact.term t) = level t := by
  induction t <;> simp_all only [Economy.ht,Exact.term,level]

theorem preserves {n : Nat} (q : Form n) :
    Economy.cost (Exact.translate q) = count q ∧
    Economy.height (Exact.translate q) = sizeTerm q := by
  induction q <;> simp_all only [Economy.cost,Economy.height,Exact.translate,count,sizeTerm,heights,
    and_self, and_true, true_and]

def test : Form 1 :=
  let x : Expr 2 := .ix 1
  let y : Expr 2 := .ix 0
  let xy := Expr.mul x y
  let yy := Expr.mul y y
  .both (.ex (.both (.eq xy y) (.neg (.eq yy y))))
    (.all (.imp (.eq xy (.mul x x)) (.imp (.neg (.eq y x))
      (.imp (.neg (.eq yy y)) (.eq yy x)))))

def alone (isFour : Bool) : Form 1 :=
  let x : Expr 2 := .ix 1
  let y : Expr 2 := .ix 0
  let xx := Expr.mul x x
  let xy := Expr.mul x y
  let yy := Expr.mul y y
  let onIdem : Form 2 := if isFour then .imp (.eq xy (.mul x yy)) (.eq yy (.mul y yy))
    else .imp (.eq xy x) (.imp (.neg (.eq yy y)) (.eq yy x))
  let other : Form 2 := .both (.neg (.eq xy x))
    (.imp (.eq yy xx) (.neg (.both (.neg (.eq y x)) (.neg (.eq y xx)))))
  .all (.both (.imp (.eq xx x) onIdem) (.imp (.neg (.eq xx x)) other))

def pair : Form 1 :=
  let x : Expr 2 := .ix 1
  let y : Expr 2 := .ix 0
  let v : Expr 3 := .ix 1
  let z : Expr 3 := .ix 0
  let vv := Expr.mul v v
  .ex (.both (.eq (.mul x y) (.mul y y))
    (.all (.both (.neg (.eq (.mul v z) v))
      (.imp (.eq (.mul z z) vv) (.neg (.both (.neg (.eq z v)) (.neg (.eq z vv))))))))

theorem spellings :
    Exact.translate test = Flat.test ∧ Exact.translate (alone true) = Economy.four ∧
    Exact.translate (alone false) = Economy.five := by
  simp [Exact.translate,Exact.term,test,alone,Flat.test,Economy.four,Economy.five,Economy.once]

theorem pairMeaning {T : Type u} (m : Op T) (e : Nat → T) :
    pair.eval m (fun _ => e 0) ↔ Economy.nested.read m e := by
  simp only [pair,Form.eval,Expr.eval,Economy.nested,Economy.rootTest,Sentence.read,Term.value]
  exact Iff.rfl

theorem display {T : Type u} (m : Op T) (x : T) :
    test.eval m (fun _ => x) ↔
     (∃ y, m x y = y ∧ y ≠ m y y) ∧ ∀ y, m x y = m x x →
       y = x ∨ m y y = y ∨ m y y = x := by
  have h := Exact.meaning m test (fun _ => x)
  rw [spellings.1] at h
  exact h.symm.trans (Economy.printed m (fun _ => x))

def valid (k : Nat) (q : Form 1) :=
  ∀ x, q.eval (multiply s zero k) (fun _ => x) ↔ size x = 1

theorem transport {k : Nat} (hk : 0 < k) (q : Form 1) :
    valid k q ↔ identifies k (Exact.translate q) := by
  have agree (e : Nat → Carrier Sym k) :
      (Exact.translate q).read (multiply s zero k) e ↔
        q.eval (multiply s zero k) (fun _ => e 0) := by
    rw [Exact.meaning]
    have f : Exact.ctx 1 e = (fun _ => e 0) := by funext i;simp [Exact.ctx]
    rw [f]
  exact ⟨fun h e => (agree e).trans ((h _).trans (size_one hk _)),
    fun h x => (agree (fun _ => x)).symm.trans ((h _).trans (size_one hk _).symm)⟩

def wins (I : Nat → Prop) (q : Form 1) := ∀ k, I k → valid k q

def optimal (I : Nat → Prop) (r n : Nat) (q : Form 1) :=
    wins I q ∧ q.rank = r ∧ count q = n ∧ ∀ p, wins I p → r ≤ p.rank ∧ n ≤ count p

theorem oneCap (k : Nat) (hk : 2 ≤ k) :
    let d := if k ≤ 3 then 2 else 1
    optimal (fun l => l = k) d d (if k ≤ 3 then pair else alone (k == 4)) := by
  have low (p : Form 1) (h : wins (fun l => l = k) p) :
      (if k ≤ 3 then 2 else 1) ≤ p.rank ∧ (if k ≤ 3 then 2 else 1) ≤ count p := by
    have a := ToRecognizeOne.spectrum.2.2.2 k hk _ ((transport (by omega) p).mp (h k rfl))
    have b := (Economy.count (Exact.translate p)).1
    rw [Exact.depth] at a b
    rw [(preserves p).1] at b
    exact ⟨a,Nat.le_trans a b⟩
  dsimp only
  split
  · rename_i t
    simp only [if_pos t] at low
    refine ⟨?_,rfl,rfl,low⟩
    intro l hl
    change l = k at hl
    subst l
    intro x
    exact (pairMeaning _ (fun _ => x)).trans
      ((Economy.allTwo hk _).trans (size_one (by omega) x).symm)
  · rename_i t
    simp only [if_neg t] at low
    by_cases e : k = 4
    · subst k
      refine ⟨?_,rfl,rfl,low⟩
      intro l hl
      change l = 4 at hl
      subst l
      apply (transport (by decide) (alone true)).mpr
      rw [spellings.2.1]
      exact Economy.atFour
    · rw [show (k == 4) = false from beq_eq_false_iff_ne.mpr e]
      refine ⟨?_,rfl,rfl,low⟩
      intro l hl
      change l = k at hl
      subst l
      apply (transport (by omega) (alone false)).mpr
      rw [spellings.2.2]
      exact Economy.allFive (by omega)

theorem joint (I : Nat → Prop) (caps : ∀ k, I k → 4 ≤ k) (a : I 4) (b5 : I 5) :
    optimal I 1 2 test := by
  refine ⟨?_,rfl,rfl,?_⟩
  · intro k h
    apply (transport (Nat.lt_of_lt_of_le (by decide) (caps k h)) test).mpr
    rw [spellings.1]
    exact Economy.allFour (caps k h)
  intro p h
  have u := (transport (by decide) p).mp (h 4 a)
  have v := (transport (by decide) p).mp (h 5 b5)
  have lo := ToRecognizeOne.spectrum.2.2.2 4 (by decide) _ u
  have n := Economy.uniformLower u v
  rw [Exact.depth] at lo
  rw [(preserves p).1] at n
  exact ⟨lo,n⟩

theorem printedMinima :
    (∀ k, 2 ≤ k → let d := if k ≤ 3 then 2 else 1
      optimal (fun l => l = k) d d (if k ≤ 3 then pair else alone (k == 4))) ∧
    optimal (fun k => k=4 ∨ k=5) 1 2 test ∧ optimal (fun k => 4≤k) 1 2 test :=
  ⟨oneCap,joint _ (by intros;omega) (.inl rfl) (.inr rfl),
    joint _ (fun _ h => h) (by decide) (by decide)⟩

#print axioms preserves
#print axioms spellings
#print axioms pairMeaning
#print axioms display
#print axioms transport
#print axioms printedMinima
end QuantifierAudit
