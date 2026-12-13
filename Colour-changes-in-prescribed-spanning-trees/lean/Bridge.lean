import TreeBounds
import Digits

namespace Bridge
open TreeBounds TreeBounds.Tree Subcubic Subcubic.Lab

/-- Each nonempty child is attached through a new subdivision vertex. -/
def hang (p : Shape) (s : Lab) (q : Shape) : Shape :=
  match s with
  | .nil => p
  | .node .. => join p (join leaf q)

/-- The empty case is a placeholder discarded by `hang`. -/
def core : Lab → Shape
  | .nil => leaf
  | .node _ _ l r => hang (hang leaf l (core l)) r (core r)

/-- The binary case uses the same child bound as the splitting lemma. -/
abbrev out := SplitTree.width
abbrev Binary := SplitTree.Limited 2

def full (s : Lab) (keep : Bool) : Shape :=
  if keep then join leaf (core s) else core s

private theorem core_binary (s : Lab) : Binary (core s) := by
  unfold Binary
  induction s with
  | nil => exact True.intro
  | node x y l r ih jh =>
    rw [core]
    cases l <;> cases r <;> simp [hang, SplitTree.Limited, leaf, SplitTree.width, ih, jh]

theorem full_binary (s : Lab) (keep : Bool) : Binary (full s keep) := by
  have h := core_binary s
  unfold Binary at *
  cases keep <;> simp [full, SplitTree.Limited, leaf, SplitTree.width, h]

private theorem hang_size (p : Shape) (s : Lab) :
    order (hang p s (core s)) = order p + 2 * size s := by
  induction s generalizing p with
  | nil => simp [hang, size]
  | node x y l r ih jh =>
    rw [hang, order, order, core, jh, ih]
    simp only [leaf, order, size]
    omega

theorem full_size (x y : Bool) (l r : Lab) (keep : Bool) :
    order (full (node x y l r) keep) =
      2 * size (node x y l r) - (if keep then 0 else 1) := by
  cases keep <;> simp [full, core, order, hang_size, leaf, size] <;> omega

#print axioms full_binary
#print axioms full_size

def side (s i : Nat) := decide (i < s)

def col (z : Nat → Bool) (i j : Nat) : Bool := z i != z j

theorem side_count (s n : Nat) (h : s ≤ n) :
    (List.range n).countP (side s) = s := by
  suffices (List.range n).countP (side s) = min n s by omega
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
    simp only [side, decide_eq_true_eq]
    split <;> omega

theorem col_sym (z : Nat → Bool) : Symmetric (col z) :=
  fun _ _ => bne_comm

theorem choose_order {n : Nat} (hn : 0 < n) :
    ∃ (x y : Bool) (l r : Lab) (keep : Bool),
      balanced (node x y l r) ∧
      2 * size (node x y l r) - (if keep then 0 else 1) = n ∧
      (size (node x y l r) + 1) / 3 ≤ n := by
  obtain ⟨t, ht, hb⟩ := Subcubic.has_shape ((n + 1) / 2)
  cases t with
  | nil =>
    simp only [size] at ht
    exact False.elim (by omega)
  | node x y l r =>
    refine ⟨x, y, l, r, decide (n % 2 = 0), hb, ?_, ?_⟩
    · simp only [decide_eq_true_eq]
      split <;> omega
    · omega

theorem monotone {k j : Nat} (h : k ≤ j) :
    (18*k+22)*4^k ≤ (18*j+22)*4^j :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) h)

/-!
Convert an arbitrary labelling of the actual subdivided tree to the paired
bit model in Digits. A child branch contributes a bit only if it exists.
We keep track of both colour flags at the root of each partially built tree.
-/

def weight (z : Nat → Bool) (t : Copy) : Int := ↑((labels t).countP z)

theorem weight_tip (z : Nat → Bool) (i : Nat) : weight z (tip i) = num (z i) := by
  cases h : z i <;> simp [weight, labels, num, h]

theorem weight_join (z : Nat → Bool) (u v : Copy) :
    weight z (join u v) = weight z u + weight z v := by
  simp [weight,labels,List.countP_append]

def incoming : Lab → Option Bool
  | nil => none
  | node _ y _ _ => some y

def red (x a : Bool) : Option Bool → Bool
  | none => a
  | some y => a || !(x != y)

def blue (x b : Bool) : Option Bool → Bool
  | none => b
  | some y => b || (x != y)

def atRoot (x a b : Bool) (l r : Option Bool) : Nat :=
  if red x (red x a r) l && blue x (blue x b r) l then 1 else 0

def link (y : Bool) (s : Option Bool) := chg y (s.getD y)

private theorem with_parent (x y : Bool) (l r : Option Bool) :
    atRoot x (!(y != x)) (y != x) l r = max (link y l) (link y r) := by
  cases l <;> cases r <;> decide +revert

private theorem no_parent (x : Bool) (l r : Lab) :
    atRoot x false false (incoming l) (incoming r) = rawRoot l r := by
  cases l <;> cases r <;> simp only [incoming, rawRoot] <;> decide +revert

private theorem link_bit (y : Bool) (t : Lab) :
    link y (incoming t) = chg y (ybit y t) := by
  cases t <;> rfl

private theorem through_subdivision (a y x : Bool) :
    (if ((! (a != y) || !(y != x)) && ((a != y) || (y != x))) then 1 else 0)
      = chg a x := by decide +revert

def charge (x : Bool) (s : Lab) : Nat := cost s + chg x (xbit x s)

/-- A real parent edge supplies the same two flags at an interior vertex
and at the root of the even-order tree. -/
private theorem parent_cost (x y : Bool) (l r : Lab) :
    atRoot x (!(y != x)) (y != x) (incoming l) (incoming r) + charge x l + charge x r =
      cost (node x y l r) := by
  rw [with_parent, link_bit, link_bit, cost]
  simp only [charge]
  omega

/-- Removing the last branch of a labelled tree recovers the prefix,
the labels on the branch, and the two updates at the old root. -/
def Attaches (z : Nat → Bool) (s : Lab) : Prop :=
  ∀ (p : Shape) (t : Copy), shape t = hang p s (core s) →
    ∃ (u : Copy) (q : Lab), shape u = p ∧ root t = root u ∧ size q = size s ∧
      balanced q ∧ weight z t = weight z u + mass q ∧
      ∀ a b, score (col z) t a b =
        score (col z) u (red (z (root u)) a (incoming q))
            (blue (z (root u)) b (incoming q)) + charge (z (root u)) q

/-- Strip two branches in reverse order. The formula for arbitrary flags
serves both a free root and a root attached to a subdivision vertex. -/
theorem peel (z : Nat → Bool) (i j : Bool) (l r : Lab)
    (hl : Attaches z l) (hr : Attaches z r)
    (t : Copy) (ht : shape t = core (node i j l r)) :
    ∃ L R : Lab, size L = size l ∧ size R = size r ∧
      balanced L ∧ balanced R ∧
      weight z t = num (z (root t)) + mass L + mass R ∧
      ∀ a b, score (col z) t a b = atRoot (z (root t)) a b (incoming L) (incoming R)
          + charge (z (root t)) L + charge (z (root t)) R := by
  obtain ⟨u,R,hu,rt,sr,br,wr,fr⟩ := hr (hang leaf l (core l)) t ht
  obtain ⟨v,L,hv,ru,sl,bl,wl,fl⟩ := hl leaf u hu
  obtain ⟨a,rfl⟩ := tip_of_shape hv
  refine ⟨L,R,sl,sr,bl,br,?_,?_⟩
  · rw [wr, wl, weight_tip, rt, ru]; rfl
  · intro f g
    rw [fr,fl,rt,ru]
    rfl

theorem attaches (z : Nat → Bool) (s : Lab) (hs : balanced s) : Attaches z s := by
  induction s with
  | nil =>
    intro p t ht
    refine ⟨t,nil,ht,rfl,rfl,True.intro,?_,?_⟩
    · simp [mass]
    · simp [charge,cost,chg,xbit,red,blue,incoming]
  | node i j l r ih jh =>
    obtain ⟨h1,h2,bl,br⟩ := hs
    intro p t ht
    obtain ⟨u,w,rfl,hu,hw⟩ := join_of_shape
      (s := p) (u := join leaf (core (node i j l r))) ht
    obtain ⟨v,q,rfl,hv,hq⟩ := join_of_shape hw
    obtain ⟨y,rfl⟩ := tip_of_shape hv
    obtain ⟨L,R,sl,sr,hL,hR,wt,ft⟩ := peel z i j l r (ih bl) (jh br) q hq
    let x := z (root q)
    refine ⟨u, node x (z y) L R, hu,rfl,?_,?_,?_,?_⟩
    · simp only [size,sl,sr]
    · exact ⟨by omega, by omega, hL,hR⟩
    · rw [weight_join, weight_join, weight_tip, wt, mass]
      dsimp [x]
      omega
    · intro a b
      simp only [score, root, col, incoming, red, blue, charge, xbit, x]
      rw [through_subdivision, ft, parent_cost]
      omega

/-- The lower bound applies to every labelled copy of this shape in the
given cut, as soon as the number of ones has the required value. -/
theorem in_cut (z : Nat → Bool) (x y : Bool) (l r : Lab) (keep : Bool)
    (hs : balanced (node x y l r))
    (t : Copy) (ht : shape t = full (node x y l r) keep)
    (hw : weight z t = (↑((size (node x y l r) + 1)/3 : Nat) : Int)) :
    order (full (node x y l r) keep) ≤
      (18 * mixed (col z) t + 22) * 4 ^ mixed (col z) t := by
  rw [full_size]
  obtain ⟨h1,h2,bl,br⟩ := hs
  have al := attaches z l bl
  have ar := attaches z r br
  cases keep with
  | false =>
    obtain ⟨L,R,sl,sr,hL,hR,wt,ft⟩ := peel z x y l r al ar t ht
    have hc : mixed (col z) t = oddCost (z (root t)) L R := by
      rw [mixed,ft,no_parent]
      simp only [oddCost,charge]
      omega
    rw [hc, size, ← sl, ← sr]
    apply odd_order _ _ _ ⟨by omega, by omega, hL, hR⟩
    rw [← wt, hw, sl, sr]
    rfl
  | true =>
    obtain ⟨u,q,rfl,hu,hq⟩ := join_of_shape
      (s := leaf) (u := core (node x y l r)) ht
    obtain ⟨v,rfl⟩ := tip_of_shape hu
    obtain ⟨L,R,sl,sr,hL,hR,wt,ft⟩ := peel z x y l r al ar q hq
    have hc : mixed (col z) (join (tip v) q) = cost (node (z (root q)) (z v) L R) := by
      simp only [mixed, score, root, Bool.false_or, col, Bool.not_and_self,
        Bool.false_eq_true, if_false, Nat.zero_add]
      rw [ft, parent_cost]
    rw [hc, size, ← sl, ← sr]
    apply even_order _ _ _ _ ⟨by omega, by omega, hL, hR⟩
    rw [weight_join, weight_tip, wt, size] at hw
    rw [sl, sr, mass]
    omega

/-- A single binary shape and a single symmetric host colouring work
against all permutations of the vertices, for every positive order. -/
theorem binary_witness (n : Nat) (hn : 0 < n) :
    ∃ (s : Shape) (c : Colour), Binary s ∧ order s = n ∧ Symmetric c ∧
      ∀ t : Copy, Spans s t → n ≤ (18 * mixed c t + 22) * 4 ^ mixed c t := by
  obtain ⟨x,y,l,r,keep,hb,he,hs⟩ := choose_order hn
  let M := size (node x y l r) + 1
  let z := side (M / 3)
  let s := full (node x y l r) keep
  have horder : order s = n := (full_size x y l r keep).trans he
  refine ⟨s, col z, full_binary _ _, horder, col_sym _, ?_⟩
  intro t ht
  have hweight : weight z t = (↑(M / 3 : Nat) : Int) := by
    rw [weight,ht.2.countP_eq z,horder,side_count _ _ hs]
  exact horder ▸ in_cut z x y l r keep hb t ht.1 hweight

/-- Every two-colouring guarantee for trees with at most two children
per vertex must satisfy the finite inequality in Proposition 5.3. -/
theorem binary_bound (n k : Nat) (hn : 0 < n)
    (g : ∀ s : Shape, Binary s → order s = n → ∀ c : Colour, Symmetric c →
      ∃ t : Copy, Spans s t ∧ mixed c t ≤ k) :
    n ≤ (18*k+22)*4^k := by
  obtain ⟨s,c,bs,os,sc,all⟩ := binary_witness n hn
  obtain ⟨t,ht,hk⟩ := g s bs os c sc
  exact Nat.le_trans (all t ht) (monotone hk)

#print axioms in_cut
#print axioms binary_witness
#print axioms binary_bound

end Bridge

