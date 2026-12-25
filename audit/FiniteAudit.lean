import Logic

/-! A second, typed spelling of both short formulas.
Finiteness is supplied separately by a bounded injective labelling. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace FiniteAudit
open AuditLogic H3.Alphabet
universe u

def way : Form 4 :=
  let d : Expr 5 := .ix 0
  let y : Expr 5 := .ix 1
  let h : Expr 5 := .ix 2
  let q : Expr 5 := .mul (.ix 3) (.ix 3)
  .all (.both (.imp (.eq (.mul d q) (.mul d h)) (.eq (.mul d y) (.mul d q)))
              (.imp (.eq (.mul q d) (.mul h d)) (.eq (.mul y d) (.mul q d))))

def interval : Form 4 :=
  let y : Expr 4 := .ix 0
  let h : Expr 4 := .ix 1
  let q : Expr 4 := .mul (.ix 2) (.ix 2)
  let first : Form 4 := .eq (.mul q y) (.mul q q)
  let last : Form 4 := .eq (.mul q y) (.mul q h)
  let early : Form 4 := .all (.eq (.mul (.ix 0) (.ix 1)) (.mul (.ix 0) (.mul (.ix 3) (.ix 3))))
  let late : Form 4 := .all (.eq (.mul (.ix 0) (.ix 1)) (.mul (.ix 0) (.ix 2)))
  .imp way (.both (.imp first early) (.both (.imp last late)
    (.imp (.eq (.mul y y) (.mul q y)) (.neg (.both (.neg first) (.neg last))))))

def gate : Form 2 :=
  let q : Expr 3 := .mul (.ix 1) (.ix 1)
  let h : Expr 3 := .ix 0
  .ex (.both (.neg (.eq (.mul q q) (.mul q h))) (.both (.eq (.mul h q) (.mul q h))
    (.both (.eq (.mul h h) (.mul q h)) (.all interval))))

def responds : Form 3 :=
  let fresh : Form 3 := .all (.neg (.eq (.mul (.ix 0) (.ix 1)) (.mul (.ix 2) (.ix 2))))
  let matchCol : Form 3 := .all (.ex (.both
      (.eq (.mul (.ix 1) (.ix 2)) (.mul (.ix 0) (.ix 3)))
      (.eq (.mul (.ix 0) (.ix 3)) (.mul (.ix 0) (.ix 2)))))
  let l : Form 4 := .ex (.eq (.mul (.ix 4) (.ix 0)) (.mul (.ix 1) (.ix 3)))
  let r : Form 4 := .ex (.eq (.mul (.ix 4) (.ix 0)) (.mul (.ix 1) (.ix 2)))
  .both fresh (.both matchCol (.all (.both (.imp l r) (.imp r l))))

def four : Form 1 := .all (.imp gate (.ex responds))

def two : Form 1 :=
  let z : Expr 3 := .ix 0
  let v : Expr 3 := .ix 1
  let vv := Expr.mul v v
  let same : Form 3 := .eq (.mul v z) (.mul vv z)
  let roots : Form 3 := .imp (.eq (.mul z z) vv)
    (.neg (.both (.neg (.eq z v)) (.neg (.eq z vv))))
  let x : Expr 2 := .ix 1
  let y : Expr 2 := .ix 0
  .ex (.both (.eq (.mul x y) (.mul y y))
    (.both (.neg (.eq (.mul y y) y)) (.all (.both same roots))))

theorem ranks : four.rank = 4 ∧ two.rank = 2 := ⟨rfl,rfl⟩

theorem agreeFour {T : Type u} (m : Op T) (env : Nat → T) :
    four.eval m (fun _ => env 0) ↔ RankFour.formula.read m env := by
  simp only [four,gate,interval,way,responds, Form.eval,Expr.eval,
    RankFour.formula,RankFour.guard,H3.Oracle.Sentence.read,H3.Oracle.Term.value]
  exact Iff.rfl

theorem agreeTwo {T : Type u} (m : Op T) (env : Nat → T) :
    two.eval m (fun _ => env 0) ↔ RankPair.test.read m env := by
  simp only [two,Form.eval,Expr.eval, RankPair.test,H3.Oracle.Sentence.read,H3.Oracle.Term.value]
  exact Iff.rfl

theorem cover {S : Type u} (a : S) (n : Nat) (code : S → Nat)
    (low : ∀ i, code i < n) (inj : ∀ i j, code i = code j → i=j) :
    ∃ L : List S, ∀ i, i ∈ L := by
  classical
  let lookup := fun m => if h : ∃ i, code i = m then Classical.choose h else a
  refine ⟨(List.range n).map lookup,fun i => List.mem_map.mpr ⟨code i,List.mem_range.mpr (low i),?_⟩⟩
  unfold lookup
  have g : ∃ j, code j = code i := ⟨i,rfl⟩
  rw [dif_pos g]
  exact inj _ _ (Classical.choose_spec g)

theorem finiteRecognition :
    ∃ φ : Form 1, φ.rank = 4 ∧
      ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
        ∀ (n : Nat) (code : S → Nat), (∀ i, code i < n) →
        (∀ i j, code i = code j → i=j) → ∀ x,
        (φ.eval (multiply s a k) (fun _ => x) ↔ size x = 1) := by
  refine ⟨four,ranks.1,?_⟩
  intro k hk S inst s a n code low inj x
  have hp : 0 < k := by omega
  obtain ⟨L,all⟩ := cover a n code low inj
  exact (agreeFour _ (fun _ => x)).trans ((RankFour.recognize (make s a hp) hk L all
    (fun _ => x)).trans ((AuditDomain.singleton_iff hp a x).trans (size_one hp x).symm))

theorem exactExample :
    ∀ x, two.eval (multiply RankLower.s RankLower.Sym.zero 2) (fun _ => x) ↔ size x = 1 := by
  intro x
  exact (agreeTwo _ (fun _ => x)).trans ((RankPair.optimal.1 x).trans (size_one (by decide) x).symm)

#print axioms ranks
#print axioms agreeFour
#print axioms agreeTwo
#print axioms cover
#print axioms finiteRecognition
#print axioms exactExample
end FiniteAudit
