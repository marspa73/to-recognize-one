import FiniteAudit

/-! Recheck the exact minimum as an equivalence in another syntax.
Translation of all typed formulas transfers the negative results as well. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Exact
open H3.Alphabet H3.Oracle AuditLogic RankLower
open RankLower.Sym (zero)
universe u

def term : {n : Nat} → Expr n → Term
  | n, .ix i => .var (n-1-i.val)
  | _, .mul p q => .mul (term p) (term q)

def translate : {n : Nat} → Form n → Sentence
  | _, .eq a b => .eq (term a) (term b)
  | _, .both p q => .both (translate p) (translate q)
  | _, .imp p q => .imp (translate p) (translate q)
  | _, .neg p => .neg (translate p)
  | n, .ex p => .some n (translate p)
  | n, .all p => .all n (translate p)

theorem depth {n : Nat} (q : Form n) : (translate q).depth = q.rank := by
  induction q <;> simp_all only [translate,Sentence.depth,Form.rank]

def ctx {T : Type u} (n : Nat) (e : Nat → T) (i : Fin n) : T := e (n-1-i.val)

theorem push {T : Type u} (n : Nat) (e : Nat → T) (a : T) :
    ctx (n+1) (insertAt e n a) = Fin.cases a (ctx n e) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ctx,insertAt]
  · have ne : n - (j.val+1) ≠ n := by omega
    have eq : n - (j.val+1) = n-1-j.val := by omega
    simp [ctx,insertAt,ne,eq,show n - 1 - j.val ≠ n by omega]

theorem termMeaning {T : Type u} (m : Op T) {n : Nat} (x : Expr n) (e : Nat → T) :
    (term x).value m e = x.eval m (ctx n e) := by
  induction x <;> simp_all only [term,Term.value,Expr.eval,ctx]

theorem meaning {T : Type u} (m : Op T) {n : Nat} (q : Form n) (e : Nat → T) :
    (translate q).read m e ↔ q.eval m (ctx n e) := by
  induction q generalizing e with
  | eq a b => simp only [translate,Sentence.read,Form.eval,termMeaning]
  | both a b i j => simp only [translate,Sentence.read,Form.eval,i,j]
  | imp a b i j => simp only [translate,Sentence.read,Form.eval,i,j]
  | neg a i => simp only [translate,Sentence.read,Form.eval,i]
  | all a i => simp only [translate,Sentence.read,Form.eval,i,push]
  | ex a i => simp only [translate,Sentence.read,Form.eval,i,push]

def short : Form 1 :=
  let X : Expr 1 := .ix 0
  let xx := Expr.mul X X
  let y : Expr 2 := .ix 0
  let x : Expr 2 := .ix 1
  let t := Expr.mul x x
  let z := Expr.mul t y
  let j := Expr.mul y y
  let w := Expr.mul j j
  let common : Form 1 := .all (.eq (.mul x j) j)
  let hit : Form 1 := .ex (.neg (.eq (.mul z z) z))
  let cut : Form 1 := .ex (.both (.neg (.eq j w))
    (.both (.eq (.mul t j) (.mul t w))
      (.both (.neg (.eq (.mul t w) w)) (.eq (.mul w w) w))))
  .neg (.both (.neg common) (.neg (.both (.eq (.mul xx xx) xx) (.both hit cut))))

theorem rank : short.rank = 1 := by rfl

theorem agree {T : Type u} (m : Op T) (e : Nat → T) :
    short.eval m (fun _ => e 0) ↔ RankJump.one.read m e := by
  simp only [short,Form.eval,Expr.eval,RankJump.one,Sentence.read,Term.value]
  exact Iff.rfl

def possible (k r : Nat) : Prop :=
  ∃ q : Form 1, q.rank ≤ r ∧
    ∀ x, q.eval (multiply s zero k) (fun _ => x) ↔ size x = 1

theorem exactRanks (k r : Nat) (hk : 0 < k) :
    possible k r ↔ ((k=2 ∨ k=3) ∧ 2≤r) ∨ (4≤k ∧ 1≤r) := by
  obtain ⟨no,_,_,bound⟩ := ToRecognizeOne.spectrum
  have P := make s zero hk
  constructor
  · rintro ⟨q,hq,h⟩
    have correct : RankJump.identifies k (translate q) := by
      intro e
      rw [meaning]
      have f : ctx 1 e = (fun _ => e 0) := by funext i; simp [ctx]
      rw [f]
      exact (h (e 0)).trans (size_one hk _)
    by_cases small : k=1
    · subst k
      exact (no (translate q) correct).elim
    have low := bound k (by omega) (translate q) correct
    rw [depth] at low
    split at low <;> omega
  · rintro (⟨g,hr⟩|⟨g,hr⟩)
    · refine ⟨FiniteAudit.two,by rw [FiniteAudit.ranks.2]; exact hr,fun x => ?_⟩
      exact (FiniteAudit.agreeTwo _ (fun _ => x)).trans
        ((RankPair.recognizes P RankPair.exampleLaws (by omega) (fun _ => x)).trans
        ((AuditDomain.singleton_iff hk zero _).trans (size_one hk _).symm))
    · refine ⟨short,by rw [rank]; exact hr,fun x => ?_⟩
      exact (agree _ (fun _ => x)).trans ((RankJump.recognizes P g (fun _ => x)).trans
        ((AuditDomain.singleton_iff hk zero _).trans (size_one hk _).symm))

#print axioms depth
#print axioms push
#print axioms termMeaning
#print axioms meaning
#print axioms rank
#print axioms agree
#print axioms exactRanks
end Exact
