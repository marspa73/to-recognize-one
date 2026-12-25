import RankOne
import Units
import Logic

/-! Relate the two rank optima to concrete multisets and total size. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace SharpCases
open H3.Alphabet H3.Oracle DudakovAudit
universe u

theorem groupLaws {A : Type u} {s : Op A} {e : A} (G : GroupLaws s e) :
    RankOne.Laws s e := by
  refine ⟨fun _ _ _ h => G.cancelRight h,?_,G.right,fun a => ?_⟩
  · intro a i j h
    obtain ⟨b,_,hb⟩ := G.inverse a
    have f := congrArg (s b) h
    rwa [← G.assoc,← G.assoc,hb,G.left,G.left] at f
  · obtain ⟨v,_,h⟩ := G.inverse a
    exact ⟨v,h⟩

theorem twoGroup : GroupLaws Bool.xor false := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b c
    cases a <;> cases b <;> cases c <;> rfl
  · intro a
    cases a <;> rfl
  · intro a
    cases a <;> rfl
  · intro a
    exact ⟨a,by cases a <;> exact ⟨rfl,rfl⟩⟩

theorem groups :
    ∃ φ : Sentence, φ.depth = 1 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
      ∀ (k : Nat), 0 < k → ∀ (S : Type u) [DecidableEq S] (s : Op S) (e : S),
      GroupLaws s e → ∀ (a : S) (env : Nat → Carrier S k),
      (φ.read (multiply s a k) env ↔ AuditLogic.size (env 0) = 1) := by
  refine ⟨RankOne.extra, RankOne.scopeAndRank.2.2.2.1, RankOne.scopeAndRank.2.2.2.2.1,
    RankOne.scopeAndRank.2.2.2.2.2, ?_⟩
  intro k hk S inst s e G a env
  exact (RankOne.loops (make s a hk) (groupLaws G) env).trans
    ((AuditDomain.singleton_iff hk a _).trans (AuditLogic.size_one hk _).symm)

theorem necessaryOnTwo (k : Nat) (hk : 0 < k) (q : Sentence)
    (h : ∀ x, q.read (multiply Bool.xor false k) (fun _ => x) ↔ AuditLogic.size x = 1) :
    1 ≤ q.depth := by
  apply (RankOne.sharpOnBool (make Bool.xor false hk)).2 q
  intro x
  exact (h x).trans ((AuditLogic.size_one hk _).trans (AuditDomain.singleton_iff hk false _).symm)

theorem pointedExtensions :
    ∃ φ : Sentence, φ.depth = 2 ∧ φ.scope [0] = true ∧ φ.scope [] = false ∧
      ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u) [DecidableEq S] (s : Op S) (a b e : S),
      RankPair.Laws s a b e → ∀ (i : S) (env : Nat → Carrier S k),
      (φ.read (multiply s i k) env ↔ AuditLogic.size (env 0) = 1) := by
  refine ⟨RankPair.test, RankPair.rankAndScope.1, RankPair.rankAndScope.2.1,
    RankPair.rankAndScope.2.2, ?_⟩
  intro k hk S inst s a b e G i env
  have hp : 0 < k := by omega
  exact (RankPair.recognizes (make s i hp) G hk env).trans
    ((AuditDomain.singleton_iff hp i _).trans (AuditLogic.size_one hp _).symm)

theorem necessaryOnThree (q : Sentence)
    (h : ∀ x, q.read (multiply RankLower.s RankLower.Sym.zero 2) (fun _ => x) ↔
      AuditLogic.size x = 1) : 2 ≤ q.depth := by
  exact RankLower.lower q (fun x => (h x).trans (AuditLogic.size_one (by decide) _))

#print axioms groupLaws
#print axioms twoGroup
#print axioms groups
#print axioms necessaryOnTwo
#print axioms pointedExtensions
#print axioms necessaryOnThree
end SharpCases
