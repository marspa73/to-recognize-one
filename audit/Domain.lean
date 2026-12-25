import ToRecognizeOne

/-!
An independent domain check for the concrete capped multiset model.
The support need only be covered by a finite list. It may be in any order,
contain repeated indices, or include indices at which the vector is zero.
There is no finite enumeration of the ambient magma in this argument.
-/
namespace AuditDomain
open H3.Alphabet
universe u
variable {A : Type u} {k : Nat}

/-- Intrinsic description of a nonempty finite multiset with cap k. -/
def bounded (k : Nat) (x : A → Nat) : Prop :=
  (∀ i, x i ≤ k) ∧ (∃ i, x i ≠ 0) ∧
  ∃ I : List A, ∀ i, x i ≠ 0 → i ∈ I

variable [DecidableEq A]

/-- Build the occurrence list from a support cover, without using the
representation, trimming or choice functions of the underlying proof. -/
theorem enumerate (x : A → Nat) (I : List A)
    (cover : ∀ i, x i ≠ 0 → i ∈ I) :
    ∃ l : List A, ∀ i, l.count i = x i := by
  induction I generalizing x with
  | nil =>
    refine ⟨[], ?_⟩
    intro i
    by_cases e : x i = 0
    · simp [e]
    · exact (List.not_mem_nil (cover i e)).elim
  | cons a I ih =>
    let y : A → Nat := fun i => if i = a then 0 else x i
    have inTail (i : A) (hi : y i ≠ 0) : i ∈ I := by
      by_cases e : i = a
      · simp [y, e] at hi
      · have hx : x i ≠ 0 := by simpa [y, e] using hi
        exact (List.mem_cons.mp (cover i hx)).resolve_left e
    obtain ⟨t, ht⟩ := ih y inTail
    refine ⟨List.replicate (x a) a ++ t, ?_⟩
    intro i
    rw [List.count_append, ht, List.count_replicate]
    by_cases e : i = a
    · simp [e, y]
    · simp [y, e, Ne.symm e]

/-- The concrete carrier has exactly the vectors stated in the paper. -/
theorem carrier_iff (hk : 0 < k) (x : A → Nat) :
    (∃ X : Carrier A k, X.val = x) ↔ bounded k x := by
  constructor
  · rintro ⟨⟨_, l, hl, rfl⟩, rfl⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
    refine ⟨fun i => Nat.min_le_left _ _, ⟨a, ?_⟩, ⟨l, ?_⟩⟩
    · have hh := List.count_pos_iff.mpr ha
      change min k (l.count a) ≠ 0
      omega
    · intro i hi
      apply List.count_pos_iff.mp
      change min k (l.count i) ≠ 0 at hi
      omega
  · rintro ⟨le, ⟨a, ha⟩, ⟨I, cover⟩⟩
    obtain ⟨l, hl⟩ := enumerate x I cover
    have ne : l ≠ [] := by
      intro h
      exact ha ((hl a).symm.trans (by simp [h]))
    have eq : counts k l = x := by
      funext i
      exact (congrArg (min k) (hl i)).trans (Nat.min_eq_right (le i))
    exact ⟨⟨x, l, ne, eq⟩, rfl⟩

/-- The default letter for empty-list encoding never affects multiplication. -/
theorem no_parameter (s : Op A) (a b : A) (k : Nat) :
    multiply s a k = multiply s b k := by
  funext x y
  have h := pairNe s (rawSpec x).1 (rawSpec y).1
  exact Subtype.ext ((enc a k _ h).trans (enc b k _ h).symm)

/-- The abstract letter predicate says exactly one occurrence in total,
even at cap one. A representative list itself need not have length one. -/
theorem singleton_iff (hk : 0 < k) (a : A) (X : Carrier A k) :
    letter (encode a k) X ↔ ∃ i, X.val i = 1 ∧ ∀ j, j ≠ i → X.val j = 0 := by
  have one (i : A) : (encode a k [i]).val i = 1 := by
    rw [enc a k [i] (by simp)]
    simp [counts, Nat.min_eq_right hk]
  have zero (i j : A) (h : j ≠ i) : (encode a k [i]).val j = 0 := by
    rw [enc a k [i] (by simp)]
    simp [counts, Ne.symm h]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, one i, zero i⟩
  · rintro ⟨i, hi, hj⟩
    refine ⟨i, Subtype.ext ?_⟩
    funext j
    by_cases e : j = i
    · subst j
      exact (one i).trans hi.symm
    · exact (zero i j e).trans (hj j e).symm

#print axioms enumerate
#print axioms carrier_iff
#print axioms no_parameter
#print axioms singleton_iff
end AuditDomain
