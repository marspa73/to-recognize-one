import FiniteAudit

/-! Reconstruct both orientations with intrinsically scoped indices.
Check the finite-image hypothesis by factoring a translation through Fin n. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Symmetry
open AuditLogic H3.Alphabet
universe u

def swap : {n : Nat} → Expr n → Expr n
  | _, .ix i => .ix i
  | _, .mul a b => .mul (swap b) (swap a)

def turn : {n : Nat} → Form n → Form n
  | _, .eq a b => .eq (swap a) (swap b)
  | _, .both l r => .both (turn l) (turn r)
  | _, .imp l r => .imp (turn l) (turn r)
  | _, .neg q => .neg (turn q)
  | _, .ex q => .ex (turn q)
  | _, .all q => .all (turn q)

theorem swapEval {S : Type u} (m : Op S) {n : Nat} (t : Expr n) (e : Fin n → S) :
    (swap t).eval m e = t.eval (BothSides.rev m) e := by
  induction t with
  | ix i => simp only [swap,Expr.eval]
  | mul a b i j => simp only [swap,Expr.eval,i,j,BothSides.rev]

theorem turnEval {S : Type u} (m : Op S) {n : Nat} (q : Form n) (e : Fin n → S) :
    (turn q).eval m e ↔ q.eval (BothSides.rev m) e := by
  induction q with
  | eq a b => simp only [turn,Form.eval,swapEval]
  | both a b i j => exact and_congr (i e) (j e)
  | imp a b i j => exact imp_congr (i e) (j e)
  | neg q i => exact not_congr (i e)
  | ex q i => exact exists_congr (fun x => i (Fin.cases x e))
  | all q i => exact forall_congr' (fun x => i (Fin.cases x e))

def test : Form 1 := .both FiniteAudit.four (turn FiniteAudit.four)

theorem rank : test.rank = 4 := rfl

theorem agree {S : Type u} (m : Op S) (env : Nat → S) :
    test.eval m (fun _ => env 0) ↔ BothSides.test.read m env :=
  and_congr (FiniteAudit.agreeFour m env)
    ((turnEval m _ _).trans ((FiniteAudit.agreeFour _ env).trans
    (BothSides.interpretation _ _ _).symm))

def small {S : Type u} (f : S → S) : Prop :=
  ∃ (n : Nat) (code : S → Fin n), ∀ i j, code i = code j → f i = f j

theorem listOfSmall {S : Type u} (a : S) (f : S → S) (h : small f) :
    ∃ L : List S, ∀ i, f i ∈ L := by
  classical
  obtain ⟨n,code,same⟩ := h
  let item := fun v : Nat => if g : ∃ i, (code i).val = v then f (Classical.choose g) else a
  refine ⟨(List.range n).map item,fun i => List.mem_map.mpr ⟨(code i).val,List.mem_range.mpr (code i).isLt,?_⟩⟩
  unfold item
  have g : ∃ j, (code j).val = (code i).val := ⟨i,rfl⟩
  rw [dif_pos g]
  exact same _ _ (Fin.ext (Classical.choose_spec g))

theorem recognition :
    ∃ φ : Form 1, φ.rank = 4 ∧
      ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u) [DecidableEq S] (s : Op S) (a : S),
        ((∀ t i j, s i t = s j t → i = j) ∨
         (∀ t i j, s t i = s t j → i = j) ∨
         (∃ t, small (fun i => s i t)) ∨ (∃ t, small (s t))) →
        ∀ x, (φ.eval (multiply s a k) (fun _ => x) ↔ size x = 1) := by
  refine ⟨test,rank,?_⟩
  intro k hk S inst s a h x
  have hp : 0 < k := by omega
  have good : BothSides.good s := by
    rcases h with r | l | ⟨t,u⟩ | ⟨t,u⟩
    · exact Or.inr (Or.inl ⟨a,fun i _ => r i⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨a,fun i _ => l i⟩))
    · exact Or.inl ⟨t,listOfSmall a _ u⟩
    · exact Or.inr (Or.inr (Or.inl ⟨t,listOfSmall a _ u⟩))
  exact (agree _ (fun _ => x)).trans ((BothSides.recognizes (make s a hp) hk good
    (fun _ => x)).trans ((AuditDomain.singleton_iff hp a x).trans (size_one hp x).symm))

#print axioms swapEval
#print axioms turnEval
#print axioms rank
#print axioms agree
#print axioms listOfSmall
#print axioms recognition
end Symmetry
