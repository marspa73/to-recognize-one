import Domain

/-! A second syntax. In a context of size n, a reference to a variable
outside the n slots is ill-typed. The newest binder occupies slot zero. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace AuditLogic
universe u v
inductive Expr : Nat → Type where
  | ix {n : Nat} (i : Fin n) : Expr n
  | mul {n : Nat} (a b : Expr n) : Expr n

inductive Form : Nat → Type where
  | eq {n : Nat} (a b : Expr n) : Form n
  | both {n : Nat} (p q : Form n) : Form n
  | imp {n : Nat} (p q : Form n) : Form n
  | neg {n : Nat} (p : Form n) : Form n
  | all {n : Nat} (p : Form (n+1)) : Form n
  | ex {n : Nat} (p : Form (n+1)) : Form n

def Expr.eval {A : Type u} (m : A → A → A) :
    {n : Nat} → Expr n → (Fin n → A) → A
  | _, .ix i, e => e i
  | _, .mul a b, e => m (a.eval m e) (b.eval m e)

def Form.eval {A : Type u} (m : A → A → A) :
    {n : Nat} → Form n → (Fin n → A) → Prop
  | _, .eq a b, e => a.eval m e = b.eval m e
  | _, .both p q, e => p.eval m e ∧ q.eval m e
  | _, .imp p q, e => p.eval m e → q.eval m e
  | _, .neg p, e => ¬ p.eval m e
  | _, .all p, e => ∀ x : A, p.eval m (Fin.cases x e)
  | _, .ex p, e => ∃ x : A, p.eval m (Fin.cases x e)

def Form.rank : {n : Nat} → Form n → Nat
  | _, .eq _ _ => 0
  | _, .both p q | _, .imp p q => max p.rank q.rank
  | _, .neg p => p.rank
  | _, .all p | _, .ex p => p.rank + 1

-- Local names denote slots, never new constants.
def guard : Form 5 :=
  let d : Expr 6 := .ix 0
  let y : Expr 6 := .ix 1
  let h : Expr 6 := .ix 2
  let z : Expr 6 := .ix 3
  .all (.both (.imp (.eq (.mul d z) (.mul d h)) (.eq (.mul d y) (.mul d z)))
              (.imp (.eq (.mul z d) (.mul h d)) (.eq (.mul y d) (.mul z d))))

def testInterval : Form 5 :=
  let y : Expr 5 := .ix 0
  let h : Expr 5 := .ix 1
  let z : Expr 5 := .ix 2
  let atStart : Form 5 := .eq (.mul z y) (.mul z z)
  let atEnd : Form 5 := .eq (.mul z y) (.mul z h)
  let startColumn : Form 5 := .all (.eq (.mul (.ix 0) (.ix 1)) (.mul (.ix 0) (.ix 3)))
  let endColumn : Form 5 := .all (.eq (.mul (.ix 0) (.ix 1)) (.mul (.ix 0) (.ix 2)))
  .imp guard (.both (.imp atStart startColumn) (.both (.imp atEnd endColumn)
    (.imp (.eq (.mul y y) (.mul z y)) (.neg (.both (.neg atStart) (.neg atEnd))))))

def marker : Form 3 :=
  let z : Expr 4 := .ix 1
  let h : Expr 4 := .ix 0
  .ex (.both (.neg (.eq (.mul z z) (.mul z h))) (.both (.eq (.mul h z) (.mul z h))
    (.both (.eq (.mul h h) (.mul z h)) (.all testInterval))))

def matching : Form 3 :=
  let bz : Expr 6 := .mul (.ix 0) (.ix 3) -- b,d,r,z,t,x
  let bt : Expr 6 := .mul (.ix 0) (.ix 4)
  .all (.ex (.all (.both (.eq (.mul (.ix 2) bz) (.mul (.ix 1) bt))
                          (.eq (.mul (.ix 1) bz) (.mul (.ix 2) bz)))))

def rows : Form 3 :=
  let row : Expr 6 := .mul (.ix 5) (.ix 0) -- a,u,b,z,t,x
  let s : Form 5 := .ex (.eq row (.mul (.ix 1) (.mul (.ix 2) (.ix 4))))
  let e : Form 5 := .ex (.eq row (.mul (.ix 1) (.mul (.ix 2) (.ix 3))))
  .all (.all (.both (.imp s e) (.imp e s)))

def test : Form 1 :=
  .all (.ex (.both (.eq (.mul (.ix 0) (.ix 0)) (.mul (.ix 0) (.ix 1)))
                  (.both (.neg marker) (.both matching rows))))

theorem depth : test.rank = 5 := by rfl

theorem agreement {A : Type u} (m : A → A → A) (env : Nat → A) :
    test.eval m (fun _ => env 0) ↔ H3.Oracle.query.read m env := by
  simp only [test, marker, testInterval, guard, matching, rows, Form.eval, Expr.eval,
    H3.Oracle.query, RankFive.formula, RankFive.markSyntax, RankFive.guardSyntax,
    H3.Oracle.matching, RankFive.rowsSyntax, H3.Oracle.Sentence.read, H3.Oracle.Term.value]
  exact Iff.rfl

open H3.Alphabet H3.Convolution

/-- The sum of the multiplicities over the positive coordinates. -/
noncomputable def size {A : Type u} [DecidableEq A] {k : Nat} (X : Carrier A k) : Nat :=
  ((support X).map X.val).sum

theorem size_one {A : Type u} [DecidableEq A] {k : Nat} (hk : 0 < k) (X : Carrier A k) :
    size X = 1 ↔ ∃ i, X.val i = 1 ∧ ∀ j, j ≠ i → X.val j = 0 := by
  have pos := inSupport hk X
  have nd := supportNodup X
  unfold size
  generalize support X = I at *
  constructor
  · intro h
    cases I with
    | nil => simp at h
    | cons a tail =>
      cases tail with
      | nil =>
        refine ⟨a, by simpa using h, ?_⟩
        intro j ne
        have hj := pos j
        simp [ne] at hj
        omega
      | cons b tail =>
        have ha := (pos a).mp (by simp)
        have hb := (pos b).mp (by simp)
        simp only [List.map_cons, List.sum_cons] at h
        omega
  · rintro ⟨i, hi, rest⟩
    have mem := (pos i).mpr (by omega)
    have only (j : A) (hj : j ∈ I) : j = i := by
      by_cases e : j = i
      · exact e
      · have hp := (pos j).mp hj
        have hz := rest j e
        omega
    cases I with
    | nil => simp at mem
    | cons a tail =>
      have ai := only a (by simp)
      subst a
      cases tail with
      | nil => simp [hi]
      | cons b tail =>
        have bi := only b (by simp)
        subst b
        simp at nd

/-- Quantifier order of the printed statement, with literal total
multiplicity and an arbitrary valuation of the free slot. -/
theorem recognition :
    ∃ φ : Form 1, φ.rank = 5 ∧
      ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u) [DecidableEq S] (s : S → S → S) (a : S)
        (env : Fin 1 → Carrier S k),
        (φ.eval (multiply s a k) env ↔ size (env 0) = 1) := by
  refine ⟨test, depth, ?_⟩
  intro k hk S inst s a env
  have he : (fun _ : Fin 1 => env 0) = env := by
    funext i
    have e : i = 0 := Fin.ext (by omega)
    rw [e]
  have h := agreement (multiply s a k) (fun _ => env 0)
  change (test.eval _ (fun _ => env 0) ↔ _) at h
  rw [he] at h
  exact h.trans ((H3.Threshold.universal s a hk (env 0)).trans
    (size_one (by omega) (env 0)).symm)

#print axioms depth
#print axioms agreement
#print axioms size_one
#print axioms recognition
end AuditLogic
