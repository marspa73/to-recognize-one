import Units
import Logic

/-! Audit note only, not a claim of priority.
Dudakov's right-inverse test can be expressed without naming the unit
on M₁ of a group: left multiplication by X is surjective. -/
set_option autoImplicit false
namespace GroupAudit
open H3.Alphabet AuditLogic DudakovAudit
universe u

def test : Form 1 :=
  .all (.ex (.eq (.mul (.ix 2) (.ix 0)) (.ix 1)))

theorem rank : test.rank = 2 := by rfl

theorem parse {T : Type u} (m : T → T → T) (X : T) :
    test.eval m (fun _ => X) ↔ ∀ Y, ∃ Z, m X Z = Y := by
  simp only [test, Form.eval, Expr.eval]
  exact Iff.rfl

theorem units {S : Type u} [DecidableEq S] {s : Op S} {e : S}
    (G : GroupLaws s e) (a : S) (X : Carrier S 1) :
    test.eval (multiply s a 1) (fun _ => X) ↔ AuditLogic.size X = 1 := by
  have one := (by decide : 0 < 1)
  rw [parse, size_one one, ← AuditDomain.singleton_iff one a X, (lemma16 G a X).1]
  constructor
  · exact fun h => h (encode a 1 [e])
  · rintro ⟨W, hw⟩ Y
    obtain ⟨assoc, identity⟩ := monoid G a
    refine ⟨multiply s a 1 W Y, ?_⟩
    rw [← assoc, hw, (identity Y).1]

#print axioms rank
#print axioms parse
#print axioms units
end GroupAudit
