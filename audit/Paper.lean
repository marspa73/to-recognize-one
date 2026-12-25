import Logic

/-!
The paper stated without a list representation, a distinguished element,
a decidable equality argument or a supplied inverse. Multiplication is
specified solely by its coefficients, in arbitrary support orders.
-/
set_option autoImplicit false
namespace PaperAudit
open scoped Classical
noncomputable section
universe u v

abbrev M (S : Type u) (k : Nat) := {x : S → Nat // AuditDomain.bounded k x}

variable {S : Type u} {T : Type v} {k l : Nat}

def enumerates (X : M S k) (I : List S) : Prop :=
  I.Nodup ∧ ∀ i, i ∈ I ↔ 0 < X.val i

def convolution (s : S → S → S) (m : M S k → M S k → M S k) : Prop :=
  ∀ (X Y : M S k) (r : S) (I J : List S), enumerates X I → enumerates Y J →
    (m X Y).val r = min k (I.map (fun i =>
      (J.map (fun j => if s i j = r then X.val i * Y.val j else 0)).sum)).sum

def delta (hk : 0 < k) (x : S) : M S k :=
  ⟨fun y => if y = x then 1 else 0, by
    refine ⟨?_, ⟨x, by simp⟩, ⟨[x], ?_⟩⟩
    · intro i
      change (if i = x then 1 else 0) ≤ k
      split <;> omega
    · intro i hi
      simpa using hi⟩

open H3.Alphabet H3.Convolution

def pack (hk : 0 < k) (X : M S k) : Carrier S k :=
  ⟨X.val, by
    obtain ⟨Y,h⟩ := (AuditDomain.carrier_iff hk X.val).mpr X.property
    exact h ▸ Y.property⟩

def unpack (hk : 0 < k) (X : Carrier S k) : M S k :=
  ⟨X.val, (AuditDomain.carrier_iff hk X.val).mp ⟨X,rfl⟩⟩

theorem has_support (hk : 0 < k) (X : M S k) :
    enumerates X (support (pack hk X)) :=
  ⟨supportNodup _, inSupport hk _⟩

private theorem once {I : List S} (hn : I.Nodup) (i : S) : I.count i ≤ 1 := by
  induction I with
  | nil => simp
  | cons a I ih =>
    obtain ⟨h, ht⟩ := List.nodup_cons.mp hn
    by_cases e : a = i
    · subst a
      rw [List.count_cons_self, List.count_eq_zero.mpr h]
      decide
    · rw [List.count_cons_of_ne e]
      exact ih ht

private theorem perm {X : M S k} {I J : List S} (a : enumerates X I) (b : enumerates X J) :
    I.Perm J := by
  apply List.perm_iff_count.mpr
  intro i
  have u := once a.1 i
  have v := once b.1 i
  have r := (List.count_pos_iff (a := i) (l := I)).trans (a.2 i)
  have t := (List.count_pos_iff (a := i) (l := J)).trans (b.2 i)
  omega

private theorem sumPerm {I J : List Nat} (h : I.Perm J) : I.sum = J.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-- The coefficient specification is satisfiable for every magma. -/
theorem exists_product (hk : 0 < k) (s : S → S → S) (ne : Nonempty S) :
    ∃ m : M S k → M S k → M S k, convolution s m := by
  obtain ⟨a⟩ := ne
  refine ⟨fun X Y => unpack hk (multiply s a k (pack hk X) (pack hk Y)), ?_⟩
  intro X Y r I J hi hj
  change (multiply s a k (pack hk X) (pack hk Y)).val r = _
  rw [coefficient s a hk]
  apply congrArg (min k)
  have e := perm (has_support hk X) hi
  have f := perm (has_support hk Y) hj
  refine (sumPerm (e.map _)).trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact sumPerm (f.map _)

theorem unique_product (hk : 0 < k) (s : S → S → S)
    {m n : M S k → M S k → M S k} (h : convolution s m) (g : convolution s n) : m = n := by
  funext X Y
  apply Subtype.ext
  funext r
  exact (h X Y r _ _ (has_support hk X) (has_support hk Y)).trans
    (g X Y r _ _ (has_support hk X) (has_support hk Y)).symm

theorem bridge (hk : 0 < k) (s : S → S → S) (a : S)
    {m : M S k → M S k → M S k} (h : convolution s m) :
    isom (multiply s a k) m (unpack hk) (pack hk) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro X Y
  apply Subtype.ext
  funext r
  exact (coefficient s a hk X Y r).trans
    (h _ _ r _ _ (has_support hk (unpack hk X)) (has_support hk (unpack hk Y))).symm

theorem point (hk : 0 < k) (a x : S) :
    unpack hk (encode a k [x]) = delta hk x := by
  apply Subtype.ext
  change (encode a k [x]).val = _
  rw [enc a k _ (by simp)]
  funext y
  by_cases e : y = x
  · subst y
    simp [counts, delta, Nat.min_eq_right hk]
  · simp [counts, delta, e, Ne.symm e]

theorem total (hk : 0 < k) (a : S) (X : M S k) {I : List S} (hi : enumerates X I) :
    letter (fun L => unpack hk (encode a k L)) X ↔ (I.map X.val).sum = 1 := by
  have hs : AuditLogic.size (pack hk X) = (I.map X.val).sum :=
    sumPerm ((perm (has_support hk X) hi).map X.val)
  rw [← hs, AuditLogic.size_one hk, ← AuditDomain.singleton_iff hk a (pack hk X)]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x, congrArg (pack hk) hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x, congrArg (unpack hk) hx⟩

/-- Existential before cap and magma. No decidability hypothesis.
Every operation with the printed coefficients and every support order. -/
theorem recognition :
    ∃ φ : AuditLogic.Form 1, φ.rank = 5 ∧
      ∀ (k : Nat), 2 ≤ k → ∀ (S : Type u), Nonempty S → ∀ (s : S → S → S)
        (m : M S k → M S k → M S k), convolution s m →
        ∀ (X : M S k) (I : List S), enumerates X I →
          (φ.eval m (fun _ => X) ↔ (I.map X.val).sum = 1) := by
  refine ⟨AuditLogic.test, AuditLogic.depth, ?_⟩
  intro c hc A ne s m h X I hi
  obtain ⟨a⟩ := ne
  have pos : 0 < c := by omega
  have P := (bridge pos s a h).carry (make s a pos)
  exact (AuditLogic.agreement m (fun _ => X)).trans
    ((H3.Oracle.recognize hc P (fun _ => X)).trans (total pos a X hi))

/-- Start with a bijective homomorphism, with no condition on singletons,
no equality of caps, and no inverse included in the data. -/
theorem recovery (hk : 0 < k) (hl : 0 < l) (neS : Nonempty S) (neT : Nonempty T)
    (s : S → S → S) (t : T → T → T)
    {m : M S k → M S k → M S k} {n : M T l → M T l → M T l}
    (hm : convolution s m) (hn : convolution t n)
    (f : M S k → M T l)
    (inj : ∀ x y, f x = f y → x = y)
    (surj : ∀ y, ∃ x, f x = y)
    (prod : ∀ x y, f (m x y) = n (f x) (f y)) :
    k = l ∧ (2 ≤ k → ∃ (p : S → T) (q : T → S),
      (∀ x, q (p x) = x) ∧ (∀ y, p (q y) = y) ∧
      (∀ x y, p (s x y) = t (p x) (p y)) ∧
      (∀ x y, q (t x y) = s (q x) (q y)) ∧
      (∀ x, f (delta hk x) = delta hl (p x)) ∧
      (∀ y, f (delta hk (q y)) = delta hl y)) := by
  obtain ⟨a⟩ := neS
  obtain ⟨b⟩ := neT
  let g := fun y => Classical.choose (surj y)
  have right (y) : f (g y) = y := Classical.choose_spec (surj y)
  have iso : isom m n f g := ⟨fun x => inj _ _ (right (f x)), right, prod⟩
  have P := (bridge hk s a hm).carry (make s a hk)
  have Q := (bridge hl t b hn).carry (make t b hl)
  constructor
  · by_cases h : 2 ≤ k ∨ 2 ≤ l
    · exact equality a b h P Q iso
    · omega
  · intro h
    obtain ⟨p,q,e,fp,gq⟩ := recover a b (.inl h) P Q iso
    have onPoints (x : S) : f (delta hk x) = delta hl (p x) := by
      rw [← point hk a, ← point hl b]
      exact fp x
    refine ⟨p,q,e.1,e.2.1,e.2.2,?_,onPoints,?_⟩
    · intro x y
      apply e.inj
      rw [e.2.1, e.2.2, e.2.1, e.2.1]
    · intro y
      rw [onPoints, e.2.1]

/-- A specific two-element table. No formula can define the size-one
vectors on this table even if the formula need not work anywhere else. -/
theorem bad_table :
    (∀ X Y, H3.Threshold.table X Y = H3.Threshold.ins [false]) ∧
    AuditLogic.size (H3.Threshold.ins [true]) = 1 ∧
    AuditLogic.size (H3.Threshold.ins [false,true]) ≠ 1 ∧
    (∀ φ : H3.Oracle.Sentence,
      (φ.read H3.Threshold.table (fun _ => H3.Threshold.ins [true]) ↔
       φ.read H3.Threshold.table (fun _ => H3.Threshold.ins [false,true]))) := by
  have one := (by decide : 0 < 1)
  have test (X : Carrier Bool 1) :
      AuditLogic.size X = 1 ↔ letter H3.Threshold.ins X :=
    (AuditLogic.size_one one X).trans (AuditDomain.singleton_iff one false X).symm
  exact ⟨ToRecognizeOne.sharp.1, (test _).mpr ⟨true,rfl⟩,
    fun h => H3.Threshold.pairNotSingle ((test _).mp h), H3.Threshold.indistinguishable⟩

#print axioms has_support
#print axioms exists_product
#print axioms unique_product
#print axioms bridge
#print axioms point
#print axioms total
#print axioms recognition
#print axioms recovery
#print axioms bad_table

end
end PaperAudit
