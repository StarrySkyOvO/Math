import Std

/-!
An integer formulation of the sparse dyadic approximation lemma.
All denominators are cleared by multiplying by a common power of two.
The signed powers in a representation need not be distinct.
-/

namespace Digits

/-- `Sparse r s` means that `s` is the sum of at most `r` signed powers of two. -/
inductive Sparse : Nat → Int → Prop where
  | zero {r : Nat} : Sparse r 0
  | add {r e : Nat} {z s : Int} (hz : z.natAbs = 2 ^ e) (hs : Sparse r s) :
      Sparse (r + 1) (z + s)

theorem Sparse.weaken {r : Nat} {s : Int} (hs : Sparse r s) : Sparse (r+1) s := by
  induction hs <;> constructor <;> assumption

/-- To build the witness used in `scaled_bound`, choose a common denominator
`D = 2^d`. List the signed integer numerators of the dyadic corrections, one
per contributing vertex. A correction ±2^(-j) gives ±2^(d-j), and twice
such a correction gives ±2^(d-j+1). Zero entries and repeated powers are
permitted. The bound `k` on the list length need not be attained. -/
theorem Sparse.of_list {k : Nat} {xs : List Int} (hlen : xs.length ≤ k)
    (hp : ∀ z ∈ xs, z = 0 ∨ ∃ e : Nat, z.natAbs = 2^e) : Sparse k xs.sum := by
  induction k generalizing xs with
  | zero => simp at hlen; subst xs; exact .zero
  | succ k ih =>
    cases xs with
    | nil => exact .zero
    | cons z zs =>
      obtain ⟨hz,hzs⟩ := List.forall_mem_cons.mp hp
      have ht := ih (xs := zs) (by simpa using hlen) hzs
      rcases hz with rfl | ⟨e, he⟩
      · simpa using ht.weaken
      · exact .add he ht

theorem Sparse.times_four {r : Nat} {s : Int} (hs : Sparse r s) : Sparse r (4*s) := by
  induction hs with
  | zero => rw [Int.mul_zero]; exact .zero
  | @add r e z s hz _ ih =>
    rw [Int.mul_add]
    refine .add (e := e+2) ?_ ih
    rw [Int.natAbs_mul, hz, Nat.pow_add, Nat.mul_comm]
    rfl

private theorem carry {z w : Int} {b : Nat} (hz : z.natAbs = b) (hw : w.natAbs = b)
    (hn : z+w ≠ 0) : (z+w).natAbs = b*2 := by omega

/-- If the sum is large, one can exhibit a large summand, possibly after
carrying or cancelling equal powers. The remainder uses one less term. -/
theorem Sparse.extract {r : Nat} {s : Int} (hs : Sparse r s) (d : Nat)
    (h : 2^d ≤ s.natAbs) :
    ∃ (e : Nat) (z : Int), d ≤ e ∧ z.natAbs = 2^e ∧ Sparse (r-1) (s-z) := by
  induction r generalizing s d with
  | zero =>
    cases hs
    exact False.elim ((Nat.not_lt.mpr h) (Nat.two_pow_pos d))
  | succ r ih =>
    induction d with
    | zero =>
      cases hs with
      | zero => simp at h
      | @add _ e z t hz ht =>
        exact ⟨e, z, Nat.zero_le _, hz, by rwa [Int.add_comm z, Int.add_sub_cancel]⟩
    | succ d id =>
      rw [Nat.pow_succ] at h
      obtain ⟨e, z, he, hz, ht⟩ := id (by omega)
      by_cases he' : d+1 ≤ e
      · exact ⟨e, z, he', hz, ht⟩
      have : e = d := by omega
      subst e
      change Sparse r (s-z) at ht
      have ht' : 2^d ≤ (s-z).natAbs := by omega
      cases r with
      | zero =>
        generalize s-z = t at ht ht'
        cases ht
        exact False.elim ((Nat.not_lt.mpr ht') (Nat.two_pow_pos d))
      | succ p =>
        obtain ⟨f, w, hf, hw, hu⟩ := ih ht d ht'
        change Sparse p (s-z-w) at hu
        by_cases hf' : d+1 ≤ f
        · refine ⟨f, w, hf', hw, ?_⟩
          rw [show s-w=z+(s-z-w) by omega]
          exact .add hz hu
        have : f = d := by omega
        subst f
        by_cases hzw : z+w = 0
        · rw [show s-z-w=s by omega] at hu
          obtain ⟨g, u, hg, hup, hv⟩ := ih hu.weaken (d+1) (by rw [Nat.pow_succ]; exact h)
          exact ⟨g, u, hg, hup, hv.weaken⟩
        · refine ⟨d+1, z+w, Nat.le_refl _, ?_, ?_⟩
          · rw [Nat.pow_succ]
            exact carry hz hw hzw
          · rw [show s-(z+w)=s-z-w by omega]
            exact hu.weaken

private theorem num_large (a : Int) (D : Nat) (ha : a % 3 ≠ 0) :
    D ≤ (a * (D : Int)).natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_ofNat]
  exact Nat.le_mul_of_pos_left D (by omega)

/-- If `s` is the sum of at most `r` signed powers of two and 3 does not
divide `a`, the distance from `s / 2^d` to `a / 3` is at least `1 / (3·4^r)`. -/
theorem third_bound {r d : Nat} {a s : Int} (ha : a % 3 ≠ 0) (hs : Sparse r s) :
    2^d ≤ 4^r * (a * (↑(2^d : Nat) : Int) - 3*s).natAbs := by
  induction r generalizing a s with
  | zero =>
    cases hs
    simpa using num_large a (2^d) ha
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    by_cases small : (4*s).natAbs < 2^d
    · apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
      have h := num_large a (2^d) ha
      omega
    obtain ⟨e, z, he, hz, ht⟩ := hs.times_four.extract d (by omega)
    obtain ⟨u, hu⟩ : (↑(2^d : Nat) : Int) ∣ z :=
      Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_ofNat, hz]; exact Nat.pow_dvd_pow 2 he)
    have next := ih (a := 4*a-3*u) (by omega) ht
    have eq : (4*a-3*u) * (↑(2^d : Nat) : Int) - 3 * (4*s-z) =
        4*(a * (↑(2^d : Nat) : Int) - 3*s) := by
      rw [hu, Int.sub_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm u]
      omega
    rwa [eq, Int.natAbs_mul] at next

/-- The arithmetic conclusion of the tree argument. Here `M` is the scale,
`S` is the size of one class, `b` is the integer part of the model sum,
and `s / 2^d` is the contribution of at most `k` signed dyadic powers.
The graph-theoretic construction supplying these hypotheses is separate. -/
theorem scaled_bound {k d M n : Nat} {S b s : Int}
    (hn : n ≤ 2*M) (hs : Sparse k s)
    (hround : (3*S - (M : Int)).natAbs ≤ 2)
    (herr : ((S - (M : Int)*b) * (↑(2^d : Nat) : Int) - (M : Int)*s).natAbs
        ≤ (3*k+3) * 2^d) :
    n ≤ (18*k + 22) * 4^k := by
  let D : Nat := 2^d
  let x : Int := (1-3*b)*(D : Int) - 3*s
  have hlow : D ≤ 4^k * x.natAbs :=
    third_bound (a := 1-3*b) (d := d) (by omega) hs
  have hx : (M : Int) * x =
      ((M : Int) - 3*S) * (D : Int) +
      3 * ((S - (M : Int)*b) * (D : Int) - (M : Int)*s) := by
    unfold x
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_one,
      Int.one_mul, Int.mul_left_comm (M : Int) 3]
    omega
  have hsmall : (((M : Int) - 3*S) * (D : Int)).natAbs ≤ 2 * D := by
    rw [Int.natAbs_mul, Int.natAbs_ofNat]
    exact Nat.mul_le_mul_right D (by omega)
  have hhigh : M * x.natAbs ≤ (9*k+11) * D := by
    rw [← Int.natAbs_ofNat M, ← Int.natAbs_mul, hx]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul (3 : Int)]
    apply Nat.le_trans (Nat.add_le_add hsmall (Nat.mul_le_mul_left 3 herr))
    rw [← Nat.mul_assoc 3, ← Nat.add_mul]
    exact Nat.mul_le_mul_right D (by omega)
  have hM : M ≤ (9*k+11) * 4^k := by
    apply Nat.le_of_mul_le_mul_right (c := D) _ (Nat.two_pow_pos d)
    rw [Nat.mul_comm _ (4^k), Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left M hlow)
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hhigh)
  rw [show 18*k+22 = 2*(9*k+11) by omega, Nat.mul_assoc]
  exact Nat.le_trans hn (Nat.mul_le_mul_left 2 hM)

/-!
The remaining lemmas take local, signed contributions as input. The first
coordinate in each pair is an exact integer contribution. The second is a
signed integer numerator at the common denominator `2^d`.
-/

/-- Sum the individual approximation errors by the triangle inequality.
This auxiliary estimate holds at any integer scale and denominator. -/
theorem sum_errors {M D : Nat} {xs : List (Int × Int)}
    (hlocal : ∀ p ∈ xs, (p.1 * (D : Int) - (M : Int)*p.2).natAbs ≤ 3*D) :
    ((xs.map Prod.fst).sum * (D : Int) - (M : Int)*(xs.map Prod.snd).sum).natAbs
      ≤ xs.length * (3*D) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hhead,hrest⟩ := List.forall_mem_cons.mp hlocal
    have htail := ih hrest
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
        Int.add_mul, Int.mul_add, List.length_cons, Nat.succ_mul]
    omega

/-- The lower-bound certificate with a general baseline. The exact count
`S` is `B` plus the sum of the first coordinates. The baseline approximates
`M*b`. Each correction approximates `M` times a signed dyadic power or zero.
All approximation errors are expressed after clearing denominators. -/
theorem correction_bound {k d M n : Nat} {S B b : Int} {xs : List (Int × Int)}
    (hn : n ≤ 2*M) (hround : (3*S - (M : Int)).natAbs ≤ 2)
    (hcount : S = B + (xs.map Prod.fst).sum) (hlen : xs.length ≤ k)
    (hbase : ((B - (M : Int)*b) * (↑(2^d : Nat) : Int)).natAbs ≤ 3 * 2^d)
    (hsign : ∀ p ∈ xs, p.2 = 0 ∨ ∃ e : Nat, p.2.natAbs = 2^e)
    (hlocal : ∀ p ∈ xs, (p.1 * (↑(2^d : Nat) : Int) - (M : Int)*p.2).natAbs
        ≤ 3 * 2^d) :
    n ≤ (18*k + 22) * 4^k := by
  have hs : Sparse k (xs.map Prod.snd).sum :=
    Sparse.of_list (by simpa using hlen) (List.forall_mem_map.mpr hsign)
  apply scaled_bound (d := d) (b := b) hn hs hround
  let D : Nat := 2^d
  rw [hcount, show B + (xs.map Prod.fst).sum - (M : Int)*b =
    B - (M : Int)*b + (xs.map Prod.fst).sum by omega, Int.add_mul, Int.add_sub_assoc]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  have htotal := Nat.le_trans (sum_errors hlocal) (Nat.mul_le_mul_right (3*D) hlen)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 3 k, Nat.add_comm (k * _)]
  exact Nat.add_le_add hbase htotal

/-- Specialization to the tree baseline. Here `x` labels the root, `y` is
the auxiliary parent label, and `δ` is zero or the label of the extra leaf.
This version also checks the rounding of the target class size. -/
theorem root_bound {k d M n : Nat} {x y δ : Int} {xs : List (Int × Int)}
    (hn : n ≤ 2*M)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hδ : δ = 0 ∨ δ = 1)
    (hcount : (↑(M/3 : Nat) : Int) =
        x * ((M : Int)-1) + y * ((M : Int)-2) + δ + (xs.map Prod.fst).sum)
    (hlen : xs.length ≤ k)
    (hsign : ∀ p ∈ xs, p.2 = 0 ∨ ∃ e : Nat, p.2.natAbs = 2^e)
    (hlocal : ∀ p ∈ xs, (p.1 * (↑(2^d : Nat) : Int) - (M : Int)*p.2).natAbs
        ≤ 3 * 2^d) :
    n ≤ (18*k + 22) * 4^k := by
  apply correction_bound (d := d) (b := x+y) hn (by omega) hcount hlen _ hsign hlocal
  rw [Int.natAbs_mul, Int.natAbs_ofNat]
  apply Nat.mul_le_mul_right
  rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.mul_comm x (M : Int),
      Int.mul_comm y (M : Int)]
  omega

#print axioms Sparse.of_list
#print axioms third_bound
#print axioms scaled_bound
#print axioms sum_errors
#print axioms correction_bound
#print axioms root_bound

end Digits

namespace Subcubic

/-- The exact sum of at most `k` local corrections and their dyadic numerators. -/
def Good (M D k : Nat) (s : Int) : Prop :=
  ∃ xs : List (Int × Int), s = (xs.map Prod.fst).sum ∧ xs.length ≤ k ∧
    (∀ p ∈ xs, p.2 = 0 ∨ ∃ e : Nat, p.2.natAbs = 2^e) ∧
    (∀ p ∈ xs, (p.1 * (D : Int) - (M : Int)*p.2).natAbs ≤ 3*D)

theorem Good.zero (M D : Nat) : Good M D 0 0 := ⟨[], by simp⟩

private theorem int_sum_append (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.cons_append, List.sum_cons, ih, Int.add_assoc]

theorem Good.add {M D k j : Nat} {s t : Int}
    (hs : Good M D k s) (ht : Good M D j t) : Good M D (k+j) (s+t) := by
  obtain ⟨xs, rfl, hlx, hpx, hex⟩ := hs
  obtain ⟨ys, rfl, hly, hpy, hey⟩ := ht
  refine ⟨xs ++ ys, ?_, ?_, List.forall_mem_append.mpr ⟨hpx,hpy⟩,
    List.forall_mem_append.mpr ⟨hex,hey⟩⟩
  · rw [List.map_append, int_sum_append]
  · simpa using Nat.add_le_add hlx hly

/-- A subtree size, increased by one, approximates its dyadic target
with error at most one after division by `D` when `D > 0`. -/
def Near (M D e t : Nat) : Prop :=
  (((t : Int)+1)*D - (M : Int)*(↑(2^e : Nat) : Int)).natAbs ≤ D

theorem descend {M D e l r : Nat} (h : Near M D (e+1) (l+r+1))
    (h1 : l ≤ r+1) (h2 : r ≤ l+1) : Near M D e l ∧ Near M D e r := by
  have scale {a b : Nat} (hle : a ≤ b+1) : (a : Int)*D ≤ ((b : Int)+1)*D :=
    Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hleft := scale h1
  have hright := scale h2
  unfold Near at *
  rw [Nat.pow_succ, Int.ofNat_mul, ← Int.mul_assoc] at h
  simp only [Int.ofNat_add, Int.ofNat_one, Int.add_mul, Int.one_mul] at h hleft hright ⊢
  constructor <;> omega

def num (a : Bool) : Int := if a then 1 else 0
def diff (a b : Bool) (l : Nat) : Int := (num b - num a) * (l : Int)
def chg (a b : Bool) : Nat := if a == b then 0 else 1

private theorem both_signs {M D e : Nat} {s : Int}
    (h : (s * (D : Int) - (M : Int)*(↑(2^e : Nat) : Int)).natAbs ≤ 3*D) :
    Good M D 1 s ∧ Good M D 1 (-s) := by
  let z : Int := ↑(2^e : Nat)
  refine ⟨⟨[(s,z)], ?_⟩, ⟨[(-s,-z)], ?_⟩⟩ <;>
    simp [z, Int.neg_mul, Int.mul_neg, Int.natAbs_neg]
  · exact ⟨.inr ⟨e, rfl⟩, h⟩
  · exact ⟨.inr ⟨e, rfl⟩, by omega⟩

/-- A single child correction costs one term, for either sign. -/
theorem near_single {M D e l : Nat} (h : Near M D e l) :
    Good M D 1 (l : Int) ∧ Good M D 1 (-(l : Int)) := by
  apply both_signs (e := e)
  unfold Near at h
  rw [Int.add_mul, Int.one_mul] at h
  omega

/-- Two matching corrections share one numerator at the parent scale. -/
theorem near_pair {M D e l r : Nat} (h : Near M D e (l+r+1)) :
    Good M D 1 ((l : Int)+r) ∧ Good M D 1 (-((l : Int)+r)) := by
  apply both_signs (e := e)
  unfold Near at h
  simp only [Int.ofNat_add, Int.ofNat_one, Int.add_mul, Int.one_mul] at h
  rw [Int.add_mul]
  omega

theorem pair {M D e l r : Nat} (h : Near M D (e+1) (l+r+1))
    (hl : Near M D e l) (hr : Near M D e r) (a b c : Bool) :
    Good M D (max (chg a b) (chg a c)) (diff a b l + diff a c r) := by
  obtain ⟨lp, ln⟩ := near_single hl
  obtain ⟨rp, rn⟩ := near_single hr
  obtain ⟨bp, bn⟩ := near_pair h
  cases a <;> cases b <;> cases c <;>
    simp [chg, diff, num, ← Int.neg_add, Good.zero, lp, ln, rp, rn, bp, bn]

theorem single {M D e l : Nat} (hl : Near M D e l) (a b : Bool) :
    Good M D (chg a b) (diff a b l) := by
  obtain ⟨lp, ln⟩ := near_single hl
  cases a <;> cases b <;> simp [chg, diff, num, Good.zero, lp, ln]

theorem root_near (m d : Nat) : Near (m+1) (2^d) d m := by simp [Near]

/-!
A paired node contains an original vertex x and the subdividing vertex y
immediately above it. The root's y is an actual leaf for even order and
a virtual parent for odd order. Empty branches inherit both parent bits,
which contributes neither weight nor a spurious mixed vertex.
-/
inductive Lab where
  | nil
  | node (x y : Bool) (l r : Lab)
open Lab

def size : Lab → Nat
  | nil => 0
  | node _ _ l r => size l + size r + 1

def balanced : Lab → Prop
  | nil => True
  | node _ _ l r => size l ≤ size r + 1 ∧ size r ≤ size l + 1 ∧ balanced l ∧ balanced r

def xbit (a : Bool) : Lab → Bool
  | nil => a
  | node x _ _ _ => x

def ybit (b : Bool) : Lab → Bool
  | nil => b
  | node _ y _ _ => y

def mass : Lab → Int
  | nil => 0
  | node x y l r => num x + num y + mass l + mass r

/-- Count separately each mixed subdivision vertex below the current node.
At the original vertex, count a single change even when both bits differ. -/
def cost : Lab → Nat
  | nil => 0
  | node x y l r =>
    cost l + cost r + (chg x (xbit x l) + chg x (xbit x r)) +
    max (chg y (ybit y l)) (chg y (ybit y r))

def err (t : Lab) (a b : Bool) : Int :=
  mass t - (num (xbit a t) + num (ybit b t)) * (size t : Int)

theorem err_node (x y a b : Bool) (l r : Lab) :
    err (node x y l r) a b =
    err l x y + err r x y +
    (diff x (xbit x l) (size l) + diff x (xbit x r) (size r)) +
    (diff y (ybit y l) (size l) + diff y (ybit y r) (size r)) := by
  simp only [err, mass, xbit, ybit, size, diff, Int.natCast_add, Int.natCast_one,
    Int.mul_add, Int.add_mul, Int.sub_mul, Int.mul_one]
  omega

theorem Good.increase {M D k j : Nat} {s : Int} (hs : Good M D k s)
    (h : k ≤ j) : Good M D j s := by
  obtain ⟨xs,hx,hn,ha,hb⟩ := hs
  exact ⟨xs,hx,Nat.le_trans hn h,ha,hb⟩

/-- For any balanced labelled binary tree the discrepancy is the sum of at
most cost(t) local corrections, each within three of a signed dyadic term. -/
theorem decompose (t : Lab) (a b : Bool) {M D e : Nat}
    (ht : balanced t) (he : size t ≤ e) (hn : Near M D e (size t)) :
    Good M D (cost t) (err t a b) := by
  induction t generalizing a b e with
  | nil => simpa [cost,err,mass,size] using Good.zero M D
  | node x y l r ih jh =>
    simp only [size] at he hn
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
    obtain ⟨h1,h2,bl,br⟩ := ht
    obtain ⟨hl,hr⟩ := descend hn h1 h2
    have sub := (ih x y bl (by omega) hl).add (jh x y br (by omega) hr)
    have gx := pair hn hl hr x (xbit x l) (xbit x r)
    rw [err_node, cost]
    exact (sub.add (gx.increase (by omega))).add (pair hn hl hr _ _ _)

/-- The root's incoming bit can be chosen so that dropping the virtual
parent leaves its mixed status unchanged. We count a mismatch of the two
real child bits only when both children are present. -/
def virtual : Lab → Lab → Bool
  | nil, r => ybit false r
  | node _ y _ _, _ => y

def rawRoot : Lab → Lab → Nat
  | node _ y _ _, node _ z _ _ => chg y z
  | _, _ => 0

theorem virtual_ok (l r : Lab) :
    max (chg (virtual l r) (ybit (virtual l r) l))
        (chg (virtual l r) (ybit (virtual l r) r)) = rawRoot l r := by
  cases l <;> cases r <;> simp [virtual,ybit,rawRoot,chg]

theorem bit01 (x : Bool) : num x = 0 ∨ num x = 1 := by cases x <;> simp [num]

/-- `keep` records whether the root's incoming vertex is real (even n).
For odd n the ghost bit may be chosen by `virtual_ok`. -/
theorem obstruction (x y : Bool) (l r : Lab) (keep : Bool)
    (ht : balanced (node x y l r))
    (hS : mass (node x y l r) - (if keep then 0 else num y) =
      (↑((size (node x y l r) + 1) / 3 : Nat) : Int)) :
    2 * size (node x y l r) - (if keep then 0 else 1) ≤
    (18 * cost (node x y l r) + 22) * 4 ^ cost (node x y l r) := by
  let t := node x y l r
  let d := size t
  obtain ⟨xs,hs,hlen,hsgn,hloc⟩ :=
    decompose t false false ht (Nat.le_refl d) (root_near d d)
  apply Digits.root_bound (M := d+1) (d := d) (x := num x) (y := num y)
    (δ := if keep then num y else 0) (xs := xs) _ (bit01 _) (bit01 _) _ _
    hlen hsgn hloc
  · exact Nat.le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_left _ (Nat.le_succ d))
  · cases keep <;> simp [bit01 y]
  · change mass t - (num x + num y) * (d : Int) = _ at hs
    rw [← hS, ← hs]
    simp only [t, d, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_sub,
      Int.add_mul, Int.mul_one]
    split <;> omega

/-- If the top subdivision is absent, test only the children at the root. -/
def oddCost (x : Bool) (l r : Lab) : Nat :=
  cost l + cost r + (chg x (xbit x l) + chg x (xbit x r)) + rawRoot l r

theorem odd_order (x : Bool) (l r : Lab)
    (ht : balanced (node x false l r))
    (hS : num x + mass l + mass r =
      (↑((size l + size r + 2) / 3 : Nat) : Int)) :
    2 * (size l + size r + 1) - 1 ≤ (18 * oddCost x l r + 22) * 4 ^ oddCost x l r := by
  have h := obstruction x (virtual l r) l r false ht (by
    simp only [mass,size,Bool.false_eq_true,if_false]
    omega)
  simpa only [cost, size, virtual_ok, Bool.false_eq_true, if_false, oddCost] using h

theorem even_order (x y : Bool) (l r : Lab)
    (ht : balanced (node x y l r))
    (hS : mass (node x y l r) = (↑((size l + size r + 2) / 3 : Nat) : Int)) :
    2 * (size l + size r + 1) ≤
      (18 * cost (node x y l r) + 22) * 4 ^ cost (node x y l r) := by
  apply obstruction x y l r true ht
  simpa [size] using hS

/-- A balanced shape exists at each original order, including the empty
tree as a child. The two labels have no effect on the predicate. -/
theorem has_shape (m : Nat) : ∃ t, size t = m ∧ balanced t := by
  match m with
  | 0 => exact ⟨nil, rfl, True.intro⟩
  | j + 1 =>
    obtain ⟨l,hl,bl⟩ := has_shape (j / 2)
    obtain ⟨r,hr,br⟩ := has_shape (j - j / 2)
    exact ⟨node false false l r, by simp only [size]; omega, by omega, by omega, bl, br⟩
termination_by m
decreasing_by all_goals omega

#print axioms odd_order
#print axioms even_order
#print axioms has_shape

#print axioms decompose
#print axioms virtual_ok
#print axioms obstruction
end Subcubic

