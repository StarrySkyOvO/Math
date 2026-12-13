import TreeBounds

namespace Dense
open TreeBounds TreeBounds.Tree

private def adj (c : Colour) (b : Bool) (v u : Nat) : Bool :=
  decide (u ≠ v) && (c v u == b)

/-- Count each edge once, at its first endpoint in the list. -/
private def edges (c : Colour) (b : Bool) : List Nat → Nat
  | [] => 0
  | v :: V => V.countP (adj c b v) + edges c b V

private theorem edges_perm (c : Colour) (hc : Symmetric c) (b : Bool)
    {V W : List Nat} (h : V.Perm W) : edges c b V = edges c b W := by
  induction h with
  | nil => rfl
  | cons v h ih => rw [edges, edges, h.countP_eq _, ih]
  | swap x y V =>
    have hs : adj c b y x = adj c b x y := by simp only [adj, hc y x, ne_comm]
    simp only [edges, List.countP_cons, hs]
    omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem total (c : Colour) (V : List Nat) (hv : V.Nodup) :
    2 * (edges c false V + edges c true V) + V.length = V.length * V.length := by
  induction V with
  | nil => rfl
  | cons x V ih =>
    obtain ⟨hx, hd⟩ := List.nodup_cons.mp hv
    specialize ih hd
    have split := List.length_eq_countP_add_countP (l := V) (adj c false x)
    rw [List.countP_congr (p := fun u => decide ¬ adj c false x u = true)
      (q := adj c true x) (fun u hu => by
        have h : u ≠ x := by rintro rfl; contradiction
        simp [adj, h])] at split
    rw [edges, edges, List.length_cons, Nat.succ_mul V.length, Nat.mul_succ V.length]
    omega

/-- If no sublist works, repeatedly deleting a low-degree vertex
removes at most p - 1 edges per deletion. -/
private theorem thin (c : Colour) (hc : Symmetric c) (b : Bool) (V : List Nat)
    (p : Nat) (h : ∀ W, List.Sublist W V → 0 < W.length →
      ¬ ∀ v ∈ W, p ≤ W.countP (adj c b v)) :
    edges c b V ≤ V.length * (p - 1) := by
  by_cases he : V.length = 0
  · rw [List.eq_nil_of_length_eq_zero he]
    simp [edges]
  obtain ⟨x, hx⟩ := Classical.not_forall.mp (h V (.refl _) (by omega))
  obtain ⟨hm, hd⟩ := Classical.not_imp.mp hx
  have hperm := List.perm_cons_erase hm
  have ih := thin c hc b (V.erase x) p
    (fun W hs => h W (hs.trans List.erase_sublist))
  rw [hperm.countP_eq _, List.countP_cons] at hd
  rw [edges_perm c hc b hperm, edges, hperm.length_eq, List.length_cons, Nat.succ_mul]
  omega
termination_by V.length
decreasing_by rw [List.length_erase_of_mem hm]; omega

theorem dense (c : Colour) (hc : Symmetric c) (V : List Nat) (hv : V.Nodup)
    (p : Nat) (hp : 1 ≤ p) (hn : 4*p ≤ V.length) :
    ∃ (b : Bool) (W : List Nat), List.Sublist W V ∧ 0 < W.length ∧
      ∀ v ∈ W, p ≤ (W.filter (fun u => decide (u ≠ v) && (c v u == b))).length := by
  apply Classical.byContradiction
  intro h
  have bound (b : Bool) : edges c b V ≤ V.length * (p - 1) :=
    thin c hc b V p fun W hs hpw ha =>
      h ⟨b, W, hs, hpw, by simpa only [List.countP_eq_length_filter, adj] using ha⟩
  have h₀ := bound false
  have h₁ := bound true
  have hs : V.length * V.length ≤ V.length * (4 * (p - 1) + 1) := by
    rw [← total c V hv, Nat.mul_add V.length, Nat.mul_one, Nat.mul_left_comm V.length 4]
    omega
  have := Nat.le_of_mul_le_mul_left hs (by omega)
  omega

end Dense
#print axioms Dense.dense

/-!
Greedy monochromatic embedding with a prescribed root.
A partial copy uses some of the host vertices. The unused vertices
are returned as a list, up to permutation of the initial list.
-/
namespace Embed
open TreeBounds TreeBounds.Tree

private theorem root_mem (t : Copy) : root t ∈ labels t := by
  induction t <;> simp_all [root, labels]

private theorem order_pos (s : Shape) : 0 < order s := by
  induction s <;> simp only [order] <;> omega

/-- Of the p or more eligible neighbours, fewer than p are used:
the used list F includes the root, which is ineligible. -/
private theorem fresh {c : Colour} {V W F R : List Nat} {r p : Nat} {b : Bool}
    (hw : W.Sublist V)
    (hmin : p ≤ (W.filter (fun u => decide (u ≠ r) && (c r u == b))).length)
    (perm : (F ++ R).Perm V) (used : r ∈ F) (bound : F.length ≤ p) :
    ∃ u ∈ W, u ∈ R ∧ c r u = b := by
  let ok := fun u => decide (u ∈ W) && (decide (u ≠ r) && (c r u == b))
  have cnt := (hw.filter ok).length_le
  rw [List.filter_congr (l := W) (p := ok) (q := fun u => decide (u ≠ r) && (c r u == b))
    (fun u hu => by simp [ok,hu])] at cnt
  rw [← (perm.filter ok).length_eq, List.filter_append, List.length_append] at cnt
  have few : (F.filter ok).length < F.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r, used, by simp [ok]⟩
  obtain ⟨u,hR,hu⟩ := List.length_filter_pos_iff.mp
    (show 0 < (R.filter ok).length by omega)
  simp [ok] at hu
  exact ⟨u, hu.1, hR, hu.2.2⟩

variable (c : Colour) (V W : List Nat) (hv : V.Nodup) (hw : W.Sublist V)
    (hpos : 0 < W.length) (b : Bool) (p : Nat)
    (hmin : ∀ v ∈ W, p ≤ (W.filter (fun u => decide (u ≠ v) && (c v u == b))).length)
    (s : Shape)
include hv hw hmin

/-- Embed the given tree at r, after using F and with R still available.
The score vanishes both with no parent and with a parent edge of colour b. -/
theorem rooted (F R : List Nat) (perm : (F ++ R).Perm V)
    (r : Nat) (hr : r ∈ W) (avail : r ∈ R) (hs : F.length + order s ≤ p + 1) :
    ∃ (t : Copy) (U : List Nat), shape t = s ∧ root t = r ∧ (labels t ++ U).Perm R ∧
      score c t (!b) b = 0 ∧ mixed c t = 0 := by
  induction s generalizing V F R r with
  | tip x =>
    exact ⟨tip r, R.erase r, rfl, rfl, (List.perm_cons_erase avail).symm, by cases b <;> rfl, rfl⟩
  | join l a ih jh =>
    rw [order] at hs
    obtain ⟨t, U, ht, hr₁, hU, sc, _⟩ := ih V hv hw F R perm r hr avail (by omega)
    have perm' : ((F ++ labels t) ++ U).Perm V := by
      simpa only [List.append_assoc] using (hU.append_left F).trans perm
    have bound : (F ++ labels t).length + order a ≤ p + 1 := by
      rw [List.length_append, label_count, ht]
      omega
    have used : r ∈ F ++ labels t := List.mem_append.mpr (Or.inr (hr₁ ▸ root_mem t))
    obtain ⟨z, hz, free, edge⟩ := fresh hw (hmin r hr) perm' used
      (by have := order_pos a; omega)
    obtain ⟨q, L, hq, hr₂, hL, sc', _⟩ := jh V hv hw (F ++ labels t) U perm' z hz free bound
    refine ⟨join t q, L, ?_, hr₁, ?_, ?_⟩
    · simp only [shape, ht, hq]
    · rw [labels, List.append_assoc]
      exact (hL.append_left (labels t)).trans hU
    · simp [mixed, score, hr₁, hr₂, edge, sc, sc']

include hpos

theorem embed_succ (hs : order s ≤ p + 1) :
    ∃ (t : Copy) (U : List Nat), shape t = s ∧ (labels t ++ U).Perm V ∧ mixed c t = 0 := by
  obtain ⟨r, hr⟩ := List.length_pos_iff_exists_mem.mp hpos
  obtain ⟨t,U,ht,_,perm,_,score⟩ := rooted c V W hv hw b p hmin s [] V (List.Perm.refl V)
    r hr (hw.subset hr) (by simpa using hs)
  exact ⟨t,U,ht,perm,score⟩

theorem embed (hs : order s ≤ p) :
    ∃ (t : Copy) (U : List Nat), shape t = s ∧ (labels t ++ U).Perm V ∧ mixed c t = 0 :=
  embed_succ c V W hv hw hpos b p hmin s (by omega)

end Embed

#print axioms Embed.rooted
#print axioms Embed.embed_succ
#print axioms Embed.embed

/-!
Cut a single edge off a rooted tree with at most D children per vertex.
The detached subtree has order between p/D and p. Arbitrary copies of the
two parts can be reassembled using at most two additional mixed vertices.
-/

namespace SplitTree
open TreeBounds TreeBounds.Tree

/-- Changing the initial flags can affect only the root's contribution. -/
private theorem flags (c : Colour) (t : Copy) (f g h k : Bool) :
    score c t f g ≤ score c t h k + 1 := by
  induction t generalizing f g h k with
  | tip x => simp only [score]; split <;> omega
  | join l r ih _ =>
    simp only [score]
    rw [Nat.add_right_comm _ _ 1]
    exact Nat.add_le_add_right (ih _ _ _ _) _

/-- A successful cut keeps the root in b. Preserving its label on
reassembly allows the same cut to be used inside a larger tree. -/
private def Cut (D p : Nat) (s : Shape) : Prop :=
  ∃ a b : Shape, order a ≤ p ∧ p ≤ D * order a ∧
    order s = order a + order b ∧ Limited D b ∧ width b ≤ width s ∧
    ∀ (c : Colour) (ta tb : Copy), shape ta = a → shape tb = b →
      ∃ t : Copy, shape t = s ∧ (labels t).Perm (labels ta ++ labels tb) ∧
        root t = root tb ∧ ∀ f g : Bool,
          score c t f g ≤ mixed c ta + score c tb f g + 2

private theorem detach {D p : Nat} {l r : Shape} (hl : Limited D l)
    (lo : order r ≤ p) (hi : p ≤ D * order r) : Cut D p (join l r) := by
  refine ⟨r, l, lo, hi, Nat.add_comm _ _, hl, Nat.le_succ _, ?_⟩
  intro c ta tb ha hb
  refine ⟨join tb ta, by simp [shape, ha, hb], List.perm_append_comm, rfl, ?_⟩
  intro f g
  simp only [score, mixed]
  generalize c (root tb) (root ta) = e
  have h₁ := flags c tb (f || !e) (g || e) f g
  have h₂ := flags c ta (!e) e false false
  omega

private theorem lift_left {D p : Nat} {l r : Shape}
    (h : Cut D p l) (hr : Limited D r) (hw : width l < D) :
    Cut D p (join l r) := by
  obtain ⟨a,b,lo,hi,ho,hb,hw',restore⟩ := h
  refine ⟨a, join b r, lo, hi, by simp [order, ho, Nat.add_assoc],
    ⟨hb, hr, Nat.lt_of_le_of_lt hw' hw⟩, Nat.succ_le_succ hw', ?_⟩
  intro c ta tb ha htb
  obtain ⟨u,v,rfl,hu,hv⟩ := join_of_shape htb
  obtain ⟨t,ht,hperm,hroot,hscore⟩ := restore c ta u ha hu
  refine ⟨join t v, by simp [shape,ht,hv], ?_, hroot, ?_⟩
  · simpa only [labels, List.append_assoc] using hperm.append_right (labels v)
  · intro f g
    simp only [score,hroot]
    refine Nat.le_trans (Nat.add_le_add_right (hscore _ _) _) ?_
    omega

private theorem lift_right {D p : Nat} {l r : Shape}
    (h : Cut D p r) (hl : Limited D l) (hw : width l < D) :
    Cut D p (join l r) := by
  obtain ⟨a,b,lo,hi,ho,hb,_,restore⟩ := h
  refine ⟨a, join l b, lo, hi, by simp only [order]; omega,
    ⟨hl, hb, hw⟩, Nat.le_refl _, ?_⟩
  intro c ta tb ha htb
  obtain ⟨u,v,rfl,hu,hv⟩ := join_of_shape htb
  obtain ⟨t,ht,hperm,hroot,hscore⟩ := restore c ta v ha hv
  refine ⟨join u t, by simp [shape,hu,ht], ?_, rfl, ?_⟩
  · exact (hperm.append_left (labels u)).trans (List.perm_append_comm_assoc _ _ _)
  · intro f g
    simp only [score,hroot]
    refine Nat.le_trans (Nat.add_le_add_left (hscore _ _) _) ?_
    omega

/-- When no cut has been found, each child contributes at most p - 1
to the scaled order. Retaining the actual root width makes this bound
additive as the children are joined one by one. -/
private theorem cut_or_small (D p : Nat) (s : Shape)
    (hd : 1 ≤ D) (hp : 1 ≤ p) (hs : Limited D s) :
    Cut D p s ∨ (order s ≤ p ∧ D * order s ≤ D + width s * (p - 1)) := by
  induction s with
  | tip x => exact .inr ⟨hp, by simp [order, width]⟩
  | join l r ih jh =>
    obtain ⟨hl,hr,hw⟩ := hs
    rcases ih hl with h | ⟨_, hleft⟩
    · exact .inl (lift_left h hr hw)
    rcases jh hr with h | ⟨hsmall, _⟩
    · exact .inl (lift_right h hl hw)
    by_cases h : p ≤ D * order r
    · exact .inl (detach hl hsmall h)
    have hsum : D * order (join l r) ≤ D + width (join l r) * (p - 1) := by
      rw [order, Nat.mul_add, width, Nat.succ_mul]
      omega
    refine .inr ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans hsum ?_) hd, hsum⟩
    calc
      D + width (join l r) * (p - 1) ≤ D + D * (p - 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right (p - 1) hw) D
      _ = D * p := by rw [Nat.add_comm, ← Nat.mul_succ, show (p - 1).succ = p by omega]

theorem split_tree (D p : Nat) (s : Shape) (hd : 1 ≤ D) (hp : 1 ≤ p)
    (hs : Limited D s) (big : p < order s) :
    ∃ a b : Shape, order a ≤ p ∧ p ≤ D * order a ∧
      order s = order a + order b ∧ Limited D b ∧
      ∀ (c : Colour) (ta tb : Copy), shape ta = a → shape tb = b →
        ∃ t : Copy, shape t = s ∧ (labels t).Perm (labels ta ++ labels tb) ∧
          mixed c t ≤ mixed c ta + mixed c tb + 2 := by
  rcases cut_or_small D p s hd hp hs with h | ⟨hsmall, _⟩
  · obtain ⟨a,b,lo,hi,ho,hb,_,restore⟩ := h
    refine ⟨a,b,lo,hi,ho,hb,?_⟩
    intro c ta tb ha htb
    obtain ⟨t,ht,hperm,_,hscore⟩ := restore c ta tb ha htb
    exact ⟨t,ht,hperm,hscore false false⟩
  · exact False.elim ((Nat.not_le.mpr big) hsmall)

#print axioms split_tree
end SplitTree
