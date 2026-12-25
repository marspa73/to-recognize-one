import ToRecognizeOne

/-!
Independent check of the group observation in S. M. Dudakov,
Izvestiya: Mathematics 89 (2025), Lemma 16, p. 232.
The product, carrier, and singleton predicate are those of ToRecognizeOne.
No finiteness or commutativity assumption on the group is used.
-/

set_option autoImplicit false

namespace DudakovAudit
open H3.Alphabet
universe u v

/-- Group axioms stated in terms of the binary operation and its identity. -/
structure GroupLaws {A : Type u} (s : Op A) (e : A) : Prop where
  assoc : ∀ x y z, s (s x y) z = s x (s y z)
  left : ∀ x, s e x = x
  right : ∀ x, s x e = x
  inverse : ∀ x, ∃ y, s x y = e ∧ s y x = e

variable {A : Type u} {s : Op A} {e : A}

theorem GroupLaws.cancelRight (G : GroupLaws s e) {x y z : A}
    (h : s x z = s y z) : x = y := by
  obtain ⟨w, hz, _⟩ := G.inverse z
  calc
    x = s x e := (G.right x).symm
    _ = s (s x z) w := by rw [G.assoc, hz]
    _ = s (s y z) w := by rw [h]
    _ = y := by rw [G.assoc, hz, G.right]

section Presentation
variable [DecidableEq A] {T : Type v} {m : Op T} {p : List A → T}

/-- At cap one the support determines every coefficient. -/
private theorem supportExt (P : presents 1 s m p) {X Y : T}
    (h : ∀ i, 0 < P.atN X i ↔ 0 < P.atN Y i) : X = Y := by
  apply P.ext
  intro i
  have hx := P.bound X i
  have hy := P.bound Y i
  have hi := h i
  omega

theorem associative (G : GroupLaws s e) (P : presents 1 s m p) (X Y Z : T) :
    m (m X Y) Z = m X (m Y Z) := by
  apply supportExt P
  intro i
  simp only [P.inProd]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, s y z, ⟨y, hy, z, hz, rfl⟩, (G.assoc x y z).symm⟩
  · rintro ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨s x y, ⟨x, hx, y, hy, rfl⟩, z, hz, G.assoc x y z⟩

theorem identity (G : GroupLaws s e) (P : presents 1 s m p) (X : T) :
    m (p [e]) X = X ∧ m X (p [e]) = X := by
  constructor
  · apply supportExt P
    intro i
    simp [P.inLeft, G.left]
  · apply supportExt P
    intro i
    simp [P.inRight, G.right]

/-- A single right inverse already suffices, as in the first-order test. -/
theorem fromRight (G : GroupLaws s e) (P : presents 1 s m p)
    {X Y : T} (h : m X Y = p [e]) : letter p X := by
  obtain ⟨b, hb⟩ := P.pos Y
  have forced (i : A) (hi : 0 < P.atN X i) : s i b = e := by
    have hit := (P.inProd X Y (s i b)).mpr ⟨i, hi, b, hb, rfl⟩
    rw [h] at hit
    exact (P.singleBack hit).symm
  obtain ⟨a, ha⟩ := P.pos X
  refine ⟨a, supportExt P ?_⟩
  intro i
  constructor
  · intro hi
    rw [← P.singleBack hi]
    exact ha
  · intro hi
    have eq : a = i := G.cancelRight ((forced a ha).trans (forced i hi).symm)
    rw [← eq]
    exact P.unitPos a

theorem toInverse (G : GroupLaws s e) (P : presents 1 s m p)
    {X : T} (h : letter p X) : ∃ Y, m X Y = p [e] ∧ m Y X = p [e] := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, hx, hy⟩ := G.inverse x
  exact ⟨p [y], by rw [P.one, hx], by rw [P.one, hy]⟩

end Presentation

variable [DecidableEq A]

/-- The concrete cap-one operation is associative and has the singleton
of the group identity as a two-sided identity. The argument a is arbitrary. -/
theorem monoid (G : GroupLaws s e) (a : A) :
    (∀ X Y Z : Carrier A 1,
      multiply s a 1 (multiply s a 1 X Y) Z = multiply s a 1 X (multiply s a 1 Y Z)) ∧
    (∀ X : Carrier A 1,
      multiply s a 1 (encode a 1 [e]) X = X ∧ multiply s a 1 X (encode a 1 [e]) = X) := by
  have P := make s a (by decide : 0 < 1)
  exact ⟨associative G P, identity G P⟩

/-- Dudakov's one-sided equation and the usual two-sided unit condition
both recognize exactly the singletons of the concrete carrier. -/
theorem lemma16 (G : GroupLaws s e) (a : A) (X : Carrier A 1) :
    (letter (encode a 1) X ↔ ∃ Y, multiply s a 1 X Y = encode a 1 [e]) ∧
    (letter (encode a 1) X ↔ ∃ Y, multiply s a 1 X Y = encode a 1 [e] ∧
                                  multiply s a 1 Y X = encode a 1 [e]) := by
  have P := make s a (by decide : 0 < 1)
  constructor
  · constructor
    · intro h
      obtain ⟨Y, hy, _⟩ := toInverse G P h
      exact ⟨Y, hy⟩
    · rintro ⟨Y, hy⟩
      exact fromRight G P hy
  · constructor
    · exact toInverse G P
    · rintro ⟨Y, hy, _⟩
      exact fromRight G P hy

#print axioms monoid
#print axioms lemma16
end DudakovAudit
