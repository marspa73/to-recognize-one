import UnitAudit

/-! Literal adjoining of four powers to the three-letter example.
Use the original semigroup on the left summand. Transfer all 49
products to the operation used by the checked rank and count bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TableAudit
open RankLower
abbrev Letter := Sum Sym (Fin 4)
def times : Letter → Letter → Letter
  | .inl i,.inl j => .inl (s i j)
  | .inl i,.inr _ => .inl i
  | .inr _,.inl j => .inl j
  | .inr i,.inr j => .inr ⟨min 3 (i.val + j.val),by omega⟩

def name : Seven.I → Letter
  | .z => .inl .zero
  | .b => .inl .b
  | .c => .inl .c
  | .e => .inr 0
  | .r => .inr 1
  | .q => .inr 2
  | .d => .inr 3

def code : Letter → Seven.I
  | .inl .zero => .z
  | .inl .b => .b
  | .inl .c => .c
  | .inr 0 => .e
  | .inr 1 => .r
  | .inr 2 => .q
  | .inr 3 => .d

theorem table :
    (∀ i, code (name i) = i) ∧ (∀ j, name (code j) = j) ∧
    (∀ i j, name (Seven.s i j) = times (name i) (name j)) := by
  refine ⟨?_,?_,?_⟩
  · intro i; cases i <;> rfl
  · intro j
    cases j with
    | inl sym => cases sym <;> rfl
    | inr t => exact (by decide : ∀ u : Fin 4, name (code (.inr u)) = .inr u) t
  · intro i j; cases i <;> cases j <;> rfl

#print axioms table
end TableAudit
