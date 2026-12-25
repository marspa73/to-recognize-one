import QuantifierAudit
import Joint

/-! Reconstruct the two new witnesses with intrinsically scoped terms.
For the seven-element monoid, push lower bounds through the translation
for arbitrary formulas. Equality to one means the sum of all counts. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
namespace UnitAudit
open AuditLogic H3.Alphabet
universe u

def gate : Form 2 :=
  let f : Expr 3 := .ix 1
  let t : Expr 3 := .ix 0
  let ft := Expr.mul f t
  .ex (.both (.neg (.eq ft f)) (.both (.eq (.mul ft t) ft)
    (.all (.imp (.eq (.mul (.ix 0) (.ix 1)) (.mul (.ix 2) (.ix 1)))
      (.eq (.mul (.ix 2) (.ix 0)) (.ix 0))))))

def guarded : Form 1 :=
  let right : Form 1 := .ex (.all (.eq (.mul (.ix 0) (.ix 1)) (.ix 0)))
  let f : Expr 2 := .ix 0
  let fixed : Form 2 := .eq (.mul f f) f
  let law : Form 2 := .all (.all
    (.eq (.mul (.mul (.ix 1) (.ix 0)) (.ix 2)) (.mul (.ix 1) (.mul (.ix 0) (.ix 2)))))
  let l : Form 3 := .ex (.eq (.mul (.ix 3) (.ix 0)) (.ix 1))
  let r : Form 3 := .ex (.eq (.mul (.ix 3) (.ix 0)) (.mul (.ix 1) (.ix 2)))
  .imp right (.ex (.both (.neg gate) (.both fixed (.both law
    (.all (.both (.imp l r) (.imp r l)))))))

def full : Form 1 := .both guarded (Symmetry.turn guarded)

theorem rank : full.rank = 3 := by rfl

theorem agreement {T : Type u} (m : Op T) (env : Nat → T) :
    guarded.eval m (fun _ => env 0) ↔ Short.guarded.read m env := by
  simp only [guarded,gate,Form.eval,Expr.eval,Short.guarded,
    OneSide.unitSyntax,Short.syntaxR,Short.markSyntax,
    H3.Oracle.Sentence.read,H3.Oracle.Term.value]
  exact Iff.rfl

theorem tests {T : Type u} (m : Op T) (env : Nat → T) :
    full.eval m (fun _ => env 0) ↔ Short.test.read m env :=
  and_congr (agreement m env)
    ((Symmetry.turnEval m _ _).trans ((agreement _ env).trans
    (BothSides.interpretation _ _ _).symm))

theorem recognition :
    ∃ φ : Form 1, φ.rank = 3 ∧
      ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
        ((∃ e, ∀ t, s t e=t) ∨ (∃ e, ∀ t, s e t=t)) →
        ∀ x, (φ.eval (multiply s a k) (fun _ => x) ↔ size x = 1) := by
  refine ⟨full,rank,?_⟩
  intro k hk S inst s a h x
  have hp : 0 < k := by omega
  exact (tests _ (fun _ => x)).trans ((Short.recognize (make s a hp) hk h
    (fun _ => x)).trans ((AuditDomain.singleton_iff hp a x).trans (size_one hp x).symm))

def two : Form 1 :=
  let x : Expr 2 := .ix 1
  let y : Expr 2 := .ix 0
  let xy := Expr.mul x y
  let hit : Form 2 := .neg (.both (.neg (.eq xy y)) (.neg (.eq xy (.mul y y))))
  let v : Expr 3 := .ix 1
  let z : Expr 3 := .ix 0
  let vv := Expr.mul v v
  let zz := Expr.mul z z
  let hi : Form 3 := .imp (.neg (.eq (.mul zz z) zz)) (.neg (.eq (.mul v zz) (.mul vv zz)))
  let lo : Form 3 := .imp (.eq (.mul v z) vv) (.neg (.both (.neg (.eq z v)) (.neg (.eq zz z))))
  .ex (.both hit (.all (.both hi lo)))

theorem meaning {T : Type u} (m : Op T) (env : Nat → T) :
    two.eval m (fun _ => env 0) ↔ Seven.test.read m env := by
  simp only [two,Form.eval,Expr.eval,Seven.test,H3.Oracle.Sentence.read,H3.Oracle.Term.value]
  exact Iff.rfl

def valid (k : Nat) (q : Form 1) :=
  ∀ x, q.eval (multiply Seven.s Seven.I.e k) (fun _ => x) ↔ size x = 1

theorem seven (k : Nat) (h : k = 2 ∨ k = 3) :
    valid k two ∧ two.rank = 2 ∧ QuantifierAudit.count two = 2 ∧
    QuantifierAudit.sizeTerm two = 2 ∧
    ∀ p : Form 1, valid k p → 2 ≤ p.rank ∧ 2 ≤ QuantifierAudit.count p := by
  have hp : 0 < k := by omega
  refine ⟨?_,rfl,rfl,by simp [two,QuantifierAudit.sizeTerm,QuantifierAudit.level] <;> decide,?_⟩
  · intro x
    exact (meaning _ (fun _ => x)).trans
      ((Seven.recognize (make _ _ hp) h _).trans ((AuditDomain.singleton_iff hp Seven.I.e x).trans (size_one hp x).symm))
  intro p v
  have good (x : Carrier Seven.I k) :
      (Exact.translate p).read (multiply Seven.s Seven.I.e k) (fun _ => x) ↔
        letter (encode Seven.I.e k) x := by
    rw [Exact.meaning]
    exact (v x).trans ((size_one hp x).trans (AuditDomain.singleton_iff hp Seven.I.e x).symm)
  have g := Seven.exactTwo.2 k h (Exact.translate p) good
  rw [Exact.depth,(QuantifierAudit.preserves p).1] at g
  exact g

#print axioms rank
#print axioms agreement
#print axioms tests
#print axioms recognition
#print axioms meaning
#print axioms seven
end UnitAudit
