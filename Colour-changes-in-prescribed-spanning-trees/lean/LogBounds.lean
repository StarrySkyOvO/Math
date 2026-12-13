import Greedy
import Bridge

/-!
# Logarithmic upper and lower bounds

For rooted ordered trees with at most D children per vertex, D ≥ 2,
the main result is `LogBounds.logarithmic`. It uses only integer estimates.
One dyadic phase takes at most 8*D cuts. Each cut costs at most two changes.
Every unrooted tree of degree at most D can be rooted to fit the upper
bound. Binary shapes have maximum degree at most three.
-/
namespace LogBounds
open TreeBounds TreeBounds.Tree SplitTree

def Fits (s : Shape) (c : Colour) (V : List Nat) (k : Nat) : Prop :=
  ∃ t : Copy, shape t = s ∧ (labels t).Perm V ∧ mixed c t ≤ k

theorem Fits.weaken {s c V k j} (g : Fits s c V k) (h : k ≤ j) : Fits s c V j := by
  exact g.imp fun _ ht => ⟨ht.1, ht.2.1, Nat.le_trans ht.2.2 h⟩

theorem arbitrary_labels (s : Shape) (V : List Nat) (h : V.length = order s) :
    ∃ t : Copy, shape t = s ∧ labels t = V := by
  induction s generalizing V with
  | tip a =>
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp h
    exact ⟨tip v,rfl,rfl⟩
  | join l r ih jh =>
    rw [order] at h
    obtain ⟨u,hu,lu⟩ := ih (V.take (order l)) (by rw [List.length_take]; omega)
    obtain ⟨v,hv,lv⟩ := jh (V.drop (order l)) (by rw [List.length_drop]; omega)
    exact ⟨join u v, by simp [shape,hu,hv], by simp [labels,lu,lv]⟩

theorem trivial_fit (s : Shape) (V : List Nat) (c : Colour)
    (h : V.length = order s) {k : Nat} (small : order s ≤ k) : Fits s c V k := by
  obtain ⟨t,ht,rfl⟩ := arbitrary_labels s V h
  exact ⟨t,ht,.refl _,Nat.le_trans (Nat.le_of_add_right_le (score_bound c t false false))
    (h.symm ▸ small)⟩

/-- When t > N, removing at least t/(8D) vertices consumes one unit
of the phase budget. The residual host consists of exactly the unused labels. -/
theorem phase {D N k : Nat} (hd : 1 ≤ D) (hk : 8 ≤ k)
    (base : ∀ (s : Shape) (c : Colour) (V : List Nat),
      Limited D s → Symmetric c → V.Nodup → V.length = order s → order s ≤ N →
      Fits s c V k)
    (f : Nat) (s : Shape) (c : Colour) (V : List Nat)
    (hs : Limited D s) (hc : Symmetric c) (hv : V.Nodup) (hlen : V.length = order s)
    (budget : (8*D)*order s ≤ (8*D+f)*N) : Fits s c V (k+2*f) := by
  induction f generalizing s V with
  | zero =>
    exact base s c V hs hc hv hlen (Nat.le_of_mul_le_mul_left budget (by omega))
  | succ f ih =>
    by_cases stop : order s ≤ N
    · exact (base s c V hs hc hv hlen stop).weaken (by omega)
    by_cases small : order s < 8
    · exact trivial_fit s V c hlen (by omega)
    have hp : 1 ≤ order s / 4 := by omega
    obtain ⟨a,b,ha,ha',hab,hb,restore⟩ := split_tree D _ s hd hp hs (by omega)
    obtain ⟨colour,W,hw,hpos,hmin⟩ := Dense.dense c hc V hv _ hp (by omega)
    obtain ⟨ta,U,hta,hperm,hzero⟩ := Embed.embed c V W hv hw hpos colour _ hmin a ha
    have hu := (List.sublist_append_right (labels ta) U).nodup (hperm.symm.nodup hv)
    have len : U.length = order b := by
      simpa only [List.length_append, label_count, hta, hlen, hab, Nat.add_left_cancel_iff]
        using hperm.length_eq
    have next : (8*D)*order b ≤ (8*D+f)*N := by
      rw [hab, Nat.mul_add, ← Nat.add_assoc, Nat.succ_mul (8*D+f) N, Nat.mul_assoc 8 D (order a)] at budget
      omega
    obtain ⟨tb,htb,hpb,hm⟩ := ih b U hb hu len next
    obtain ⟨t,ht,perm,hcost⟩ := restore c ta tb hta htb
    exact ⟨t,ht,perm.trans ((hpb.append_left _).trans hperm),by omega⟩

theorem levels (D h : Nat) (hd : 1 ≤ D) (s : Shape) (c : Colour) (V : List Nat)
    (hs : Limited D s) (hc : Symmetric c) (hv : V.Nodup) (hlen : V.length = order s)
    (cap : order s ≤ 2^h) : Fits s c V (8+16*D*h) := by
  induction h generalizing s c V with
  | zero =>
    rw [Nat.pow_zero] at cap
    exact trivial_fit s V c hlen (by omega)
  | succ h ih =>
    have budget : (8*D)*order s ≤ (8*D + 8*D)*2^h := by
      simpa only [Nat.pow_succ, Nat.mul_two, Nat.add_mul, Nat.mul_add] using Nat.mul_le_mul_left (8*D) cap
    apply (phase hd (by omega) ih (8*D) s c V hs hc hv hlen budget).weaken
    rw [Nat.mul_succ]
    omega

def Universal (D n k : Nat) : Prop :=
  ∀ s : Shape, Limited D s → order s = n → ∀ c : Colour, Symmetric c →
    ∃ t : Copy, Spans s t ∧ mixed c t ≤ k

theorem log_upper (D n : Nat) (hd : 1 ≤ D) :
    Universal D n (8 + 16*D*(n.log2+1)) := by
  intro s hs he c hc
  obtain ⟨t,ht,hv,hm⟩ := levels D (n.log2+1) hd s c (List.range n) hs hc
    List.nodup_range (by simp [he]) (by rw [he]; exact Nat.le_of_lt Nat.lt_log2_self)
  rw [← he] at hv
  exact ⟨t,⟨ht,hv⟩,hm⟩

theorem binary_limited {D : Nat} (hd : 2 ≤ D) (s : Shape)
    (h : Bridge.Binary s) : Limited D s := by
  induction s with
  | tip => trivial
  | join l r ih jh => exact ⟨ih h.1, jh h.2.1, Nat.lt_of_lt_of_le h.2.2 hd⟩

private theorem lower_bounds {D n k : Nat} (hd : 2 ≤ D) (hn : 0 < n) (g : Universal D n k) :
    n ≤ (18*k+22)*4^k ∧ n.log2 < 3*k+5 := by
  have h := Bridge.binary_bound n k hn (fun s hs => g s (binary_limited hd s hs))
  refine ⟨h, ?_⟩
  have coeff : 18*k+22 < 32*2^k := by
    have := Nat.lt_two_pow_self (n := k)
    omega
  apply (Nat.log2_lt (by omega : n ≠ 0)).mpr
  calc
    n ≤ (18*k+22)*4^k := h
    _ < 32*2^k*4^k := Nat.mul_lt_mul_of_pos_right coeff (Nat.pow_pos (by decide))
    _ = 2^(3*k+5) := by
      rw [show 3*k+5 = (5+k)+2*k by omega, Nat.pow_add, Nat.pow_add, Nat.pow_mul]

theorem log_lower (D n k : Nat) (hd : 2 ≤ D) (hn : 0 < n) (g : Universal D n k) :
    n.log2 < 3*k + 5 := (lower_bounds hd hn g).2

/-- Matching logarithmic orders for arbitrary fixed child bound D ≥ 2. -/
theorem logarithmic (D n : Nat) (hd : 2 ≤ D) (hn : 0 < n) :
    Universal D n (8 + 16*D*(n.log2+1)) ∧
    (∀ k, Universal D n k → n.log2 < 3*k + 5) :=
  ⟨log_upper D n (by omega),fun k => log_lower D n k hd hn⟩

/-- Count the parent edge everywhere except at the root of the whole
tree. Upon a join the left root gets another child and the right root
gets a parent. Thus the right subtree is tested with the flag set. -/
def DegreeOK (D : Nat) (parent : Bool) : Shape → Prop
  | .tip _ => (if parent then 1 else 0) ≤ D
  | .join l r => DegreeOK D parent l ∧ DegreeOK D true r ∧
      width l + 1 + (if parent then 1 else 0) ≤ D

def DegreeGuarantee (D n k : Nat) : Prop :=
  ∀ s : Shape, DegreeOK D false s → order s = n → ∀ c : Colour, Symmetric c →
    ∃ t : Copy, Spans s t ∧ mixed c t ≤ k

theorem children_le_degree (s : Shape) (D : Nat) (p : Bool)
    (h : DegreeOK D p s) : Limited D s := by
  induction s generalizing p with
  | tip u => trivial
  | join l r ih jh =>
    obtain ⟨hl,hr,hk⟩ := h
    exact ⟨ih p hl, jh true hr, by omega⟩

theorem degree_le_children_succ (s : Shape) (D : Nat) (p : Bool)
    (h : Limited D s) : DegreeOK (D+1) p s := by
  induction s generalizing p with
  | tip u => simp only [DegreeOK]; split <;> omega
  | join l r ih jh =>
    obtain ⟨hl,hr,hk⟩ := h
    exact ⟨ih p hl, jh true hr, by split <;> omega⟩

/-- The actual degree formulation. The upper bound is a universal
spanning assertion and both lower inequalities apply to every such guarantee.
Nat.log2 is the integer part of the base-two logarithm. -/
theorem bounded_degree (D n : Nat) (hd : 3 ≤ D) (hn : 0 < n) :
    DegreeGuarantee D n (8 + 16*D*(n.log2+1)) ∧
    ∀ k, DegreeGuarantee D n k →
      n ≤ (18*k+22)*4^k ∧ n.log2 < 3*k+5 := by
  constructor
  · intro s h
    exact log_upper D n (by omega) s (children_le_degree s D false h)
  · intro k g
    apply lower_bounds (D := D-1) (by omega) hn
    intro s hs
    apply g s
    simpa only [Nat.sub_add_cancel (show 1 ≤ D by omega)] using
      degree_le_children_succ s (D-1) false hs

#print axioms bounded_degree

#print axioms phase
#print axioms log_upper
#print axioms log_lower
#print axioms logarithmic

end LogBounds
