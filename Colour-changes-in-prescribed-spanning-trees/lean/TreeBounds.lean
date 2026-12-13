import Std

/-!
# Mixed vertices in a prescribed spanning tree
Lean 4.19.0, standard library only.

The host labels are 0,...,n-1. A tip has one vertex. A join keeps both
trees and adds the edge between their roots, retaining the left root.
Thus a shape is a nonempty ordered rooted tree, with no identifications.
The order and root only name the vertices. All label permutations are allowed.
-/
namespace TreeBounds

inductive Tree (α : Type) where
  | tip (x : α)
  | join (l r : Tree α)
open Tree
abbrev Shape := Tree Unit
abbrev Copy := Tree Nat
abbrev Colour := Nat → Nat → Bool

def root : Copy → Nat
  | tip v => v
  | join l _ => root l

def labels : Copy → List Nat
  | tip v => [v]
  | join l r => labels l ++ labels r

def shape : Copy → Shape
  | tip _ => tip ()
  | join l r => join (shape l) (shape r)

def order : Shape → Nat
  | tip _ => 1
  | join l r => order l + order r

theorem label_count (t : Copy) : (labels t).length = order (shape t) := by
  induction t <;> simp_all [labels, shape, order]

def Spans (s : Shape) (t : Copy) : Prop :=
  shape t = s ∧ (labels t).Perm (List.range (order s))

theorem distinct {s : Shape} {t : Copy} (h : Spans s t) : (labels t).Nodup :=
  h.2.nodup_iff.mpr List.nodup_range

/-- The two flags say which colours have already been seen at the root.
At each join the new edge is charged to both ends. Only tips score. -/
def score (c : Colour) : Copy → Bool → Bool → Nat
  | tip _, red, blue => if red && blue then 1 else 0
  | join l r, red, blue =>
    let e := c (root l) (root r)
    score c l (red || !e) (blue || e) + score c r (!e) e

def mixed (c : Colour) (t : Copy) := score c t false false

def Symmetric (c : Colour) := ∀ i j, c i j = c j i

/-- The universal guarantee F(n) ≤ k, without using an extremum operator. -/
def Guarantee (n k : Nat) : Prop :=
  ∀ s : Shape, order s = n → ∀ c : Colour, Symmetric c →
    ∃ t : Copy, Spans s t ∧ mixed c t ≤ k

/-- Number vertices consecutively, in preorder. -/
def number : Shape → Nat → Copy
  | tip _, i => tip i
  | join l r, i => join (number l i) (number r (i + order l))

theorem number_shape (s : Shape) (i : Nat) : shape (number s i) = s := by
  induction s generalizing i <;> simp_all [number, shape]

theorem number_labels (s : Shape) (i : Nat) :
    List.range i ++ labels (number s i) = List.range (i + order s) := by
  induction s generalizing i <;>
    simp_all [number, labels, order, List.range_succ, ← List.append_assoc, Nat.add_assoc]

theorem numbered (s : Shape) : Spans s (number s 0) := by
  refine ⟨number_shape _ _, ?_⟩
  exact List.Perm.of_eq (by simpa using number_labels s 0)

/-- Any proper hanging subtree has at least one leaf that cannot score. -/
theorem score_bound (c : Colour) (t : Copy) (a b : Bool) :
    score c t a b + (if a && b then 0 else 1) ≤ (labels t).length := by
  induction t generalizing a b with
  | tip x => cases a <;> cases b <;> simp [score, labels]
  | join l r ih jh =>
    simp only [score, labels, List.length_append]
    generalize c (root l) (root r) = e
    have hl := ih (a || !e) (b || e)
    have hr := jh (!e) e
    simp [Bool.not_and_self] at hr
    split <;> omega

theorem upper (n : Nat) : Guarantee n (n - 2) := by
  intro s hs c _
  refine ⟨number s 0, numbered s, ?_⟩
  have hlen := (numbered s).2.length_eq
  rw [List.length_range, hs] at hlen
  generalize number s 0 = t at hlen ⊢
  cases t with
  | tip v => simp [mixed, score]
  | join l r =>
    let e := c (root l) (root r)
    have hl := score_bound c l (!e) e
    have hr := score_bound c r (!e) e
    simp [e, mixed, score, labels, Bool.not_and_self] at hl hr hlen ⊢
    omega

/-- The host consists of two red cliques with all cross-edges blue. -/
def bit (v : Nat) : Bool := decide (v % 2 = 1)
def cut (x y : Nat) : Bool := bit x != bit y
theorem cut_symm : Symmetric cut := fun _ _ => bne_comm

def away (z : Bool) (x : Nat) : Bool := bit x != z

theorem balance (n : Nat) (z : Bool) :
    n / 2 ≤ (List.range n).countP (away z) := by
  match n with
  | 0 | 1 => simp
  | n + 2 =>
    have ih := balance n z
    have h : (n + 1) % 2 = 1 ↔ ¬ n % 2 = 1 := by omega
    rw [List.range_succ, List.range_succ]
    simp only [List.countP_append, List.countP_singleton]
    cases z <;> by_cases j : n % 2 = 1 <;> simp [away, bit, h, j] at * <;> omega

def leaf : Shape := tip ()
def forkShape : Shape := join (join leaf leaf) leaf

/-- r extra single leaves, followed by m three-vertex branches. -/
def star : Nat → Shape
  | 0 => leaf
  | r+1 => join (star r) leaf

def fan (r : Nat) : Nat → Shape
  | 0 => star r
  | m+1 => join (fan r m) forkShape

theorem star_size (r : Nat) : order (star r) = r + 1 := by
  induction r <;> simp_all [star, leaf, order]

theorem fan_size (r m : Nat) : order (fan r m) = r + 3*m + 1 := by
  induction m <;> simp_all [fan, star_size, order, forkShape, leaf] <;> omega

theorem tip_of_shape {t : Copy} (h : shape t = leaf) : ∃ x, t = tip x := by
  cases t <;> simp_all [shape, leaf]

theorem join_of_shape {t : Copy} {s u : Shape} (h : shape t = join s u) :
    ∃ l r, t = join l r ∧ shape l = s ∧ shape r = u := by
  cases t <;> simp_all [shape]
  exact ⟨_, _, ⟨rfl, rfl⟩, h⟩

/-- If the middle vertex is not mixed, both its leaves are on the hub side. -/
theorem branch (p : Nat) (t : Copy) (h : shape t = forkShape) :
    (labels t).countP (away (bit p)) ≤
    1 + 2 * score cut t (!cut p (root t)) (cut p (root t)) := by
  obtain ⟨a,b,rfl,ha,hb⟩ := join_of_shape h
  obtain ⟨u,v,rfl,hu,hv⟩ := join_of_shape ha
  obtain ⟨x,rfl⟩ := tip_of_shape hu
  obtain ⟨y,rfl⟩ := tip_of_shape hv
  obtain ⟨z,rfl⟩ := tip_of_shape hb
  simp [labels, List.countP_cons, score, root, cut, away, Bool.not_and_self]
  generalize bit p = a, bit x = b, bit y = d, bit z = e
  revert a b d e
  decide

theorem star_bound {r : Nat} {t : Copy} (h : shape t = star r) :
    (labels t).countP (away (bit (root t))) ≤ r := by
  induction r generalizing t with
  | zero =>
    obtain ⟨x,rfl⟩ := tip_of_shape h
    simp [labels, root, away]
  | succ r ih =>
    obtain ⟨a,b,rfl,ha,hb⟩ := join_of_shape h
    obtain ⟨x,rfl⟩ := tip_of_shape hb
    simp only [root, labels, List.countP_append, List.countP_singleton]
    have := ih ha
    split <;> omega

/-- The flags at the hub are arbitrary, so the bound survives each graft. -/
theorem fan_bound {m r : Nat} {t : Copy} (h : shape t = fan r m) (a b : Bool) :
    (labels t).countP (away (bit (root t))) ≤ r + m + 2 * score cut t a b := by
  induction m generalizing t a b with
  | zero =>
    have hh := star_bound (r := r) h
    omega
  | succ m ih =>
    obtain ⟨l,u,rfl,hl,hu⟩ := join_of_shape h
    have h₁ := ih hl (a || !cut (root l) (root u)) (b || cut (root l) (root u))
    have h₂ := branch (root l) u hu
    simp only [labels, List.countP_append, root, score]
    omega

/-- Every spanning labelling of the witness in the balanced cut obeys the
finite inequality, with no implicit assumptions about the hub's image. -/
theorem witness (r m : Nat) (t : Copy) (h : Spans (fan r m) t) :
    (r + 3*m + 1) / 2 ≤ r + m + 2 * mixed cut t := by
  have hb := balance (order (fan r m)) (bit (root t))
  rw [← h.2.countP_eq _, fan_size] at hb
  exact Nat.le_trans hb (fan_bound h.1 false false)

theorem lower (n k : Nat) (hn : 0 < n) (g : Guarantee n k) :
    n ≤ 12*k + 9 := by
  let s := fan ((n - 1) % 3) ((n - 1) / 3)
  have he : order s = n := by unfold s; rw [fan_size]; omega
  obtain ⟨t,ht,hk⟩ := g s he cut cut_symm
  have := witness _ _ t ht
  omega

/-- Exact finite bounds implying the linear order of growth. -/
theorem linear_order (n : Nat) (hn : 0 < n) :
    Guarantee n (n - 2) ∧ (∀ k, Guarantee n k → n ≤ 12*k + 9) :=
  ⟨upper n, fun k => lower n k hn⟩

end TreeBounds

-- The binary construction and the splitting argument share this child count.
namespace SplitTree
open TreeBounds

def width : Shape → Nat
  | .tip _ => 0
  | .join l _ => width l + 1

def Limited (D : Nat) : Shape → Prop
  | .tip _ => True
  | .join l r => Limited D l ∧ Limited D r ∧ width l < D

end SplitTree

#print axioms TreeBounds.distinct
#print axioms TreeBounds.witness
#print axioms TreeBounds.linear_order
