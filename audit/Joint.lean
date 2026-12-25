import Symmetry

/-! A typed spelling of the joint test, including both guards for identities. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Joint
open AuditLogic H3.Alphabet
universe u

def way : Form 4 :=
  let d : Expr 5 := .ix 0
  let y : Expr 5 := .ix 1
  let h : Expr 5 := .ix 2
  let q : Expr 5 := .ix 3
  .all (.both (.imp (.eq (.mul d q) (.mul d h)) (.eq (.mul d y) (.mul d q)))
              (.imp (.eq (.mul q d) (.mul h d)) (.eq (.mul y d) (.mul q d))))

def interval : Form 4 :=
  let y : Expr 4 := .ix 0
  let h : Expr 4 := .ix 1
  let q : Expr 4 := .ix 2
  let first : Form 4 := .eq (.mul q y) (.mul q q)
  let last : Form 4 := .eq (.mul q y) (.mul q h)
  let early : Form 4 := .all (.eq (.mul (.ix 0) (.ix 1)) (.mul (.ix 0) (.ix 3)))
  let late : Form 4 := .all (.eq (.mul (.ix 0) (.ix 1)) (.mul (.ix 0) (.ix 2)))
  .imp way (.both (.imp first early) (.both (.imp last late)
    (.imp (.eq (.mul y y) (.mul q y)) (.neg (.both (.neg first) (.neg last))))))

def gate : Form 2 :=
  let q : Expr 3 := .ix 1
  let h : Expr 3 := .ix 0
  .ex (.both (.neg (.eq (.mul q q) (.mul q h))) (.both (.eq (.mul h q) (.mul q h))
    (.both (.eq (.mul h h) (.mul q h)) (.all interval))))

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

def full : Form 1 := .both Symmetry.test (.both guarded (Symmetry.turn guarded))

theorem rank : full.rank = 4 := by rfl

theorem agreement {T : Type u} (m : Op T) (env : Nat → T) :
    guarded.eval m (fun _ => env 0) ↔ OneSide.guarded.read m env := by
  simp only [guarded,gate,interval,way,Form.eval,Expr.eval, OneSide.guarded,
    OneSide.unitSyntax,OneSide.syntaxR,RankFive.markSyntax,RankFive.guardSyntax,
    H3.Oracle.Sentence.read,H3.Oracle.Term.value]
  exact Iff.rfl

theorem allTests {T : Type u} (m : Op T) (env : Nat → T) :
    full.eval m (fun _ => env 0) ↔ OneSide.test.read m env :=
  and_congr (Symmetry.agree m env) (and_congr (agreement m env)
    ((Symmetry.turnEval m _ _).trans ((agreement _ env).trans
    (BothSides.interpretation _ _ _).symm)))

theorem recognition :
    ∃ φ : Form 1, φ.rank = 4 ∧
      ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
        ((∀ t i j, s i t = s j t → i = j) ∨
         (∀ t i j, s t i = s t j → i = j) ∨
         (∃ t, Symmetry.small (fun i => s i t)) ∨ (∃ t, Symmetry.small (s t)) ∨
         (∃ e, ∀ t, s t e=t) ∨ (∃ e, ∀ t, s e t=t)) →
        ∀ x, (φ.eval (multiply s a k) (fun _ => x) ↔ size x = 1) := by
  refine ⟨full,rank,?_⟩
  intro k hk S inst s a h x
  have hp : 0 < k := by omega
  have good : BothSides.good s ∨ OneSide.hasUnit s ∨ OneSide.hasUnit (BothSides.rev s) := by
    rcases h with r | l | ⟨t,v⟩ | ⟨t,v⟩ | r | l
    · exact Or.inl (Or.inr (Or.inl ⟨a,fun i _ => r i⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨a,fun i _ => l i⟩)))
    · exact Or.inl (Or.inl ⟨t,Symmetry.listOfSmall a _ v⟩)
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨t,Symmetry.listOfSmall a _ v⟩)))
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr l)
  exact (allTests _ (fun _ => x)).trans ((OneSide.recognize (make s a hp) hk good
    (fun _ => x)).trans ((AuditDomain.singleton_iff hp a x).trans (size_one hp x).symm))

#print axioms rank
#print axioms agreement
#print axioms allTests
#print axioms recognition
end Joint
