import TableAudit
import Paper

/-! All three ranks and both minimization problems in the printed model.
Test every convolution with the displayed coefficients in every order.
No equality decision or distinguished letter occurs in the public statements.
The transport applies to all competing one-input formulas, not just witnesses. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
namespace Printed
open AuditLogic PaperAudit H3.Alphabet
noncomputable section
universe u v

section
variable {A : Type u} {B : Type v} {m : Op A} {n : Op B} {f : A → B} {g : B → A}

theorem term (iso : isom m n f g) {d : Nat} (t : Expr d) (e : Fin d → A) :
    t.eval n (fun i => f (e i)) = f (t.eval m e) := by
  induction t <;> simp_all only [Expr.eval,iso.2.2]

theorem extend {d : Nat} (f : A → B) (e : Fin d → A) (x : A) :
    (fun i : Fin (d+1) => f (Fin.cases x e i)) = Fin.cases (f x) (fun i => f (e i)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem invariant (iso : isom m n f g) {d : Nat} (q : Form d) (e : Fin d → A) :
    q.eval n (fun i => f (e i)) ↔ q.eval m e := by
  induction q with
  | eq a b =>
    simp only [Form.eval,term iso]
    exact ⟨fun h => iso.inj h,congrArg f⟩
  | neg _ ih => exact not_congr (ih e)
  | both _ _ i j => exact and_congr (i e) (j e)
  | imp _ _ i j => exact imp_congr (i e) (j e)
  | all p ih =>
    simp only [Form.eval]
    constructor
    · intro h x
      apply (ih (Fin.cases x e)).mp
      rw [extend]
      exact h (f x)
    · intro h y
      have t := (ih (Fin.cases (g y) e)).mpr (h (g y))
      rw [extend,iso.2.1] at t
      exact t
  | ex p ih =>
    simp only [Form.eval]
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨g y,(ih (Fin.cases (g y) e)).mp ?_⟩
      rw [extend,iso.2.1]
      exact hy
    · rintro ⟨x,hx⟩
      have t := (ih (Fin.cases x e)).mpr hx
      rw [extend] at t
      exact ⟨f x,t⟩
end

def works {S : Type u} (s : Op S) (k : Nat) (q : Form 1) : Prop :=
  ∀ m : Op (M S k), convolution s m →
    ∀ (X : M S k) (I : List S), enumerates X I →
    (q.eval m (fun _ => X) ↔ (I.map X.val).sum = 1)

section
open scoped Classical
variable {S : Type u} {k : Nat}
theorem sum (pos : 0 < k) (a : S) (X : M S k) {I : List S} (hi : enumerates X I) :
    size (pack pos X) = 1 ↔ (I.map X.val).sum = 1 := by
  rw [size_one pos,← AuditDomain.singleton_iff pos a (pack pos X),← total pos a X hi]
  exact ⟨fun ⟨i,h⟩ => ⟨i,congrArg (unpack pos) h⟩,
         fun ⟨i,h⟩ => ⟨i,congrArg (pack pos) h⟩⟩

theorem model (pos : 0 < k) (s : Op S) (a : S) (q : Form 1) :
    works s k q ↔ ∀ x, q.eval (multiply s a k) (fun _ => x) ↔ size x = 1 := by
  constructor
  · intro h x
    obtain ⟨m,hm⟩ := exists_product pos s ⟨a⟩
    have hi := has_support pos (unpack pos x)
    exact (invariant (bridge pos s a hm) q (fun _ => x)).symm.trans
      ((h m hm _ _ hi).trans (sum pos a _ hi).symm)
  · intro h m hm X I hi
    exact (invariant (bridge pos s a hm) q (fun _ => pack pos X)).trans
      ((h (pack pos X)).trans (sum pos a _ hi))
end

def fourCases {S : Type u} (s : Op S) : Prop :=
  (∀ t i j, s i t = s j t → i = j) ∨
  (∀ t i j, s t i = s t j → i = j) ∨
  (∃ t, Symmetry.small (fun i => s i t)) ∨ (∃ t, Symmetry.small (s t))

def hasIdentity {S : Type u} (s : Op S) : Prop :=
  (∃ e, ∀ t, s t e = t) ∨ (∃ e, ∀ t, s e t = t)

theorem bounds :
    ∃ five four three : Form 1, five.rank = 5 ∧ four.rank = 4 ∧ three.rank = 3 ∧
      ∀ k : Nat, 2 ≤ k → ∀ (S : Type u), Nonempty S → ∀ s : Op S,
      works s k five ∧ (fourCases s → works s k four) ∧ (hasIdentity s → works s k three) := by
  classical
  obtain ⟨p,hp,h⟩ := PaperAudit.recognition.{u}
  obtain ⟨q,hq,j⟩ := Symmetry.recognition.{u}
  obtain ⟨t,ht,l⟩ := UnitAudit.recognition.{u}
  refine ⟨p,q,t,hp,hq,ht,?_⟩
  intro k hk S ne s
  obtain ⟨a⟩ := ne
  have pos : 0 < k := by omega
  exact ⟨h k hk S ⟨a⟩ s,fun cond => (model pos s a q).mpr (j k hk S s a cond),
    fun cond => (model pos s a t).mpr (l k hk S s a cond)⟩

def wins {S : Type u} (s : Op S) (K : Nat → Prop) (q : Form 1) :=
  ∀ k, K k → works s k q

def best {S : Type u} (s : Op S) (K : Nat → Prop) (r n : Nat) (q : Form 1) :=
  wins s K q ∧ q.rank = r ∧ QuantifierAudit.count q = n ∧
    ∀ p : Form 1, wins s K p → r ≤ p.rank ∧ n ≤ QuantifierAudit.count p

open RankLower
theorem equivalent (K : Nat → Prop) (hk : ∀ k, K k → 0 < k) (q : Form 1) :
    wins s K q ↔ QuantifierAudit.wins K q := by
  have h (k) (p : K k) : works s k q ↔ QuantifierAudit.valid k q := by
    have a := model (hk k p) s Sym.zero q
    have eq : (fun i j : Sym => Classical.propDecidable (i=j)) = (inferInstance : DecidableEq Sym) := Subsingleton.elim _ _
    rw [eq] at a
    exact a
  exact ⟨fun v k p => (h k p).mp (v k p),fun v k p => (h k p).mpr (v k p)⟩

theorem carry (K : Nat → Prop) (hk : ∀ k, K k → 0 < k) (r n : Nat) (q : Form 1)
    (h : QuantifierAudit.optimal K r n q) : best s K r n q :=
  ⟨(equivalent K hk q).mpr h.1,h.2.1,h.2.2.1,
    fun p w => h.2.2.2 p ((equivalent K hk p).mp w)⟩

theorem threeLetters :
    (∀ k, 2 ≤ k → let d := if k ≤ 3 then 2 else 1
      ∃ q, best s (fun l => l=k) d d q) ∧
    best s (fun k => k=4 ∨ k=5) 1 2 QuantifierAudit.test ∧
    best s (fun k => 4 ≤ k) 1 2 QuantifierAudit.test ∧
    ¬∃ q, works s 1 q := by
  obtain ⟨h,i,j⟩ := QuantifierAudit.printedMinima
  refine ⟨?_, carry _ (by intros;omega) _ _ _ i, carry _ (by intros;omega) _ _ _ j, ?_⟩
  · intro k hk
    exact ⟨_,carry (fun l => l=k) (by intros;omega) _ _ _ (h k hk)⟩
  · rintro ⟨q,hq⟩
    have u : QuantifierAudit.valid 1 q := by
      exact (equivalent (fun k => k=1) (by intros;omega) q).mp
        (fun k e => by change k=1 at e; subst k; exact hq) 1 rfl
    have f : Exact.possible 1 q.rank := ⟨q,Nat.le_refl _,u⟩
    have := (Exact.exactRanks 1 q.rank (by decide)).mp f
    omega

theorem sevenLetters :
    (∀ k, k=2 ∨ k=3 → best Seven.s (fun l => l=k) 2 2 UnitAudit.two) ∧
    best Seven.s (fun k => k=2 ∨ k=3) 2 2 UnitAudit.two := by
  have single (k) (hk : k=2 ∨ k=3) : best Seven.s (fun l => l=k) 2 2 UnitAudit.two := by
    have h (p : Form 1) : works Seven.s k p ↔ UnitAudit.valid k p := by
      have a := model (show 0 < k by omega) Seven.s Seven.I.e p
      have eq : (fun i j : Seven.I => Classical.propDecidable (i=j)) = (inferInstance : DecidableEq Seven.I) := Subsingleton.elim _ _
      rw [eq] at a
      exact a
    obtain ⟨ok,r,n,_,lower⟩ := UnitAudit.seven k hk
    refine ⟨?_,r,n,?_⟩
    · intro l e; change l=k at e; subst l; exact (h _).mpr ok
    · exact fun p v => lower p ((h p).mp (v k rfl))
  have both := single 2 (Or.inl rfl)
  exact ⟨single,⟨fun k hk => (single k hk).1 k rfl,both.2.1,both.2.2.1,
    fun p hp => both.2.2.2 p (fun l e => hp l (Or.inl e))⟩⟩

#print axioms invariant
#print axioms sum
#print axioms model
#print axioms bounds
#print axioms equivalent
#print axioms threeLetters
#print axioms sevenLetters
end
end Printed
