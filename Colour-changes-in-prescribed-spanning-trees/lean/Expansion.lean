import Std

/-!
# Choosing a centre with a bounded Hall deficiency

Lean 4.19.0 with the standard library. The two sides of the blue incidence
relation may have distinct vertex types. For the graph application enumerate
the good points of W by G and the vertices outside W by V, without repetition.
The centre selection lemma alone also works with repeated entries. A predicate on V represents
a subset by filtering the ambient list.
-/

namespace Expansion

variable {α β : Type}

/-- The blue neighbours in G of at least one vertex of S. -/
def neighbourhood (G : List α) (blue : α → β → Bool) (S : List β) : List α :=
  G.filter (fun x => S.any (blue x))

/-- Every set of at most w outside neighbours of x has deficiency at most k. -/
def Expands (G : List α) (V : List β) (blue : α → β → Bool) (w k : Nat) (x : α) : Prop :=
  ∀ p : β → Bool, (∀ y ∈ V.filter p, blue x y = true) →
    (V.filter p).length ≤ w →
    (V.filter p).length ≤ (neighbourhood G blue (V.filter p)).length + k

private theorem split_count (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter (fun x => !p x)).length = L.length := by
  simpa using (List.filter_append_perm p L).length_eq

private theorem union_count (V : List β) (p q : β → Bool)
    (disjoint : ∀ y ∈ V, p y = true → q y = true → False) :
    (V.filter (fun y => p y || q y)).length =
      (V.filter p).length + (V.filter q).length := by
  induction V with
  | nil => rfl
  | cons y ys ih =>
    have tail := ih (fun z hz => disjoint z (List.mem_cons_of_mem y hz))
    have head := disjoint y (by simp)
    cases hp : p y <;> cases hq : q y <;>
      simp [List.filter, hp, hq] at head ⊢ <;> omega

variable {G : List α} {V : List β} {blue : α → β → Bool}

/-- In a union, count only the new neighbours of the second set. -/
private theorem add_neighbours (G : List α) (V : List β) (blue : α → β → Bool)
    (p q : β → Bool) :
    (neighbourhood G blue (V.filter (fun y => p y || q y))).length =
      (neighbourhood G blue (V.filter p)).length +
      (neighbourhood (G.filter (fun x => !(V.filter p).any (blue x))) blue (V.filter q)).length := by
  let f := fun x => (V.filter p).any (blue x)
  let g := fun x => (V.filter q).any (blue x)
  unfold neighbourhood
  rw [List.filter_filter, ← union_count G f (fun x => g x && !f x) (by intro x _ hx; simp [hx])]
  congr 1
  apply List.filter_congr
  intro x _
  have h : (V.filter (fun y => p y || q y)).any (blue x) = (f x || g x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [f, g, List.any_eq_true, Bool.or_eq_true, List.mem_filter,
      and_or_left, or_and_right, exists_or]
  rw [h]
  cases f x <;> simp

/-- A list of blue pairs with disjoint endpoints. -/
def Matching (G : List α) (V : List β) (blue : α → β → Bool) (M : List (α × β)) :=
  (∀ e ∈ M, e.1 ∈ G ∧ e.2 ∈ V ∧ blue e.1 e.2 = true) ∧
  M.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.2 ≠ f.2)

def HallBound (G : List α) (V : List β) (blue : α → β → Bool) (d : Nat) :=
  ∀ p : β → Bool, (V.filter p).length ≤ (neighbourhood G blue (V.filter p)).length + d

private theorem reduce_right (p : β → Bool) {d : Nat}
    (h : HallBound G V blue d)
    (tight : (V.filter p).length = (neighbourhood G blue (V.filter p)).length + d) :
    HallBound (G.filter (fun x => !(V.filter p).any (blue x)))
      (V.filter (fun y => !p y)) blue 0 := by
  intro q
  rw [List.filter_filter]
  let r := fun y => q y && !p y
  have cnt := union_count V p r (by intro y _ hp; simp [r, hp])
  have h' := h (fun y => p y || r y)
  rw [cnt, add_neighbours] at h'
  dsimp [r] at h'
  omega

/-- Removing r candidates loses at most r neighbours of any set.
This covers both a single matched vertex and the final trimming. -/
private theorem neighbourhood_loss {H : List α} {r : Nat}
    (sub : H.Sublist G) (loss : G.length ≤ H.length + r)
    (blue : α → β → Bool) (S : List β) :
    (neighbourhood G blue S).length ≤ (neighbourhood H blue S).length + r := by
  let hit := fun x => S.any (blue x)
  have miss := (sub.filter (fun x => !hit x)).length_le
  have a := split_count G hit
  have b := split_count H hit
  unfold neighbourhood
  dsimp [hit] at miss a b
  omega

/-- Version for candidate-dependent losses. b counts excluded vertices.
For a large W we need no allowance for b in the witness gaps. For a
smaller W with 36b ≤ n only the initial and large lists need control. -/
theorem choose_adaptive (G : List α) (V : List β) (blue : α → β → Bool)
    (n w b k loss : Nat) (keep : α → α → Bool)
    (outside : V.length + w ≤ n) (enough : w ≤ G.length + b)
    (pos : b < w) (mode : k = b ∨ (k = 0 ∧ 2*n < 5*w ∧ 36*b ≤ n))
    (select : ∀ H : List α, H.Sublist G → 0 < H.length →
      (H = G ∨ n ≤ 36*H.length ∨ n < 36*b) →
      ∃ x ∈ H, G.length ≤ (G.filter (keep x)).length + loss) :
    ∃ x ∈ G, Expands (G.filter (keep x)) V blue w (n/6+k+loss) x := by
  apply Classical.byContradiction
  intro bad
  -- A single predicate records all witnesses. Its non-neighbours are precisely
  -- the candidates left, so no separation invariant needs to be carried.
  let rem (p : β → Bool) := G.filter (fun x => !(V.filter p).any (blue x))
  have witness (p : β → Bool) (x : α) (hx : x ∈ rem p) :
      ∃ q : β → Bool,
        (V.filter (fun y => p y || q y)).length = (V.filter p).length + (V.filter q).length ∧
        (V.filter q).length ≤ w ∧
        (neighbourhood (G.filter (keep x)) blue (V.filter q)).length + (n/6+k+loss) <
          (V.filter q).length := by
    obtain ⟨mem,miss⟩ := List.mem_filter.mp hx
    have fail : ¬ Expands (G.filter (keep x)) V blue w (n/6+k+loss) x :=
      fun h => bad ⟨x,mem,h⟩
    simp only [Expands, Classical.not_forall, not_imp, Nat.not_le] at fail
    obtain ⟨q,hq,len,gap⟩ := fail
    refine ⟨q,union_count V p q ?_,len,gap⟩
    intro y hy py qy
    have hit := List.any_eq_true.mpr ⟨y, List.mem_filter.mpr ⟨hy,py⟩, hq y (List.mem_filter.mpr ⟨hy,qy⟩)⟩
    simp [hit] at miss
  have fresh (p : β → Bool) (h : 0 < (rem p).length) : (V.filter p).length + n/6 < V.length := by
    obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp h
    obtain ⟨q,cnt,_,gap⟩ := witness p x hx
    have cap := List.length_filter_le (fun y => p y || q y) V
    omega
  -- Each new witness costs at least n/6+k+1 more vertices than it removes.
  have advance (p : β → Bool) (h : 0 < (rem p).length)
      (size : rem p = G ∨ n ≤ 36*(rem p).length ∨ n < 36*b) :
      ∃ t : β → Bool, (rem t).length ≤ (rem p).length ∧
        (rem p).length + (n/6+k) + 1 ≤ (rem t).length + w ∧
        (V.filter p).length + (rem p).length + (n/6+k) + 1 ≤ (V.filter t).length + (rem t).length := by
    obtain ⟨x,hx,hl⟩ := select (rem p) List.filter_sublist h size
    obtain ⟨q,cnt,len,gap⟩ := witness p x hx
    let t := fun y => p y || q y
    have drop := neighbourhood_loss List.filter_sublist hl blue (V.filter q)
    have inc : (neighbourhood (rem p) blue (V.filter q)).length ≤
        (neighbourhood G blue (V.filter q)).length := (List.filter_sublist.filter _).length_le
    have split (r : β → Bool) :
        (neighbourhood G blue (V.filter r)).length + (rem r).length = G.length :=
      split_count G _
    have before := split p
    have after := split t
    unfold t at after
    rw [add_neighbours] at after
    refine ⟨t, ?_⟩
    dsimp [t,rem] at inc before after ⊢
    omega
  let s₀ := fun _ : β => false
  have start : rem s₀ = G := by simp [rem,s₀]
  have init := congrArg List.length start
  obtain ⟨s₁,h₁,d₁,p₁⟩ := advance s₀ (by omega) (.inl start)
  have cap₁ := fresh s₁ (by have := List.length_filter_le s₁ V; omega)
  obtain ⟨s₂,h₂,d₂,p₂⟩ := advance s₁ (by omega) (.inr (by omega))
  have cap₂ := fresh s₂ (by have := List.length_filter_le s₂ V; omega)
  obtain ⟨s₃,h₃,d₃,p₃⟩ := advance s₂ (by omega) (.inr (by omega))
  have cap₃ := fresh s₃ (by have := List.length_filter_le s₃ V; omega)
  obtain ⟨s₄,h₄,d₄,p₄⟩ := advance s₃ (by omega) (.inr (by omega))
  have cap₄ := fresh s₄ (by have := List.length_filter_le s₄ V; omega)
  obtain ⟨s₅,h₅,d₅,p₅⟩ := advance s₄ (by omega) (.inr (by omega))
  have cap₅ := List.length_filter_le s₅ V
  omega

/-- The centre-selection lemma, with b the bound on the number of excluded
points of W. Natural number division rounds down. -/
theorem choose_centre (G : List α) (V : List β) (blue : α → β → Bool)
    (n w b : Nat) (outside : V.length + w ≤ n) (enough : w ≤ G.length + b)
    (nonempty : b < w) :
    ∃ x ∈ G, Expands G V blue w (n / 6 + b) x := by
  have all : G.filter (fun _ => true) = G := List.filter_eq_self.mpr (by simp)
  have result := choose_adaptive G V blue n w b b 0 (fun _ _ => true)
    outside enough nonempty (.inl rfl) (by
      intro H _ h _
      obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp h
      exact ⟨x,hx,by simp [all]⟩)
  simpa [all] using result

/-- The specialization with at most 2d excluded points. -/
theorem choose_centre_two_d (G : List α) (V : List β) (blue : α → β → Bool)
    (n w d : Nat) (outside : V.length + w ≤ n) (enough : w - 2 * d ≤ G.length)
    (nonempty : 2 * d < w) :
    ∃ x ∈ G, Expands G V blue w (n / 6 + 2 * d) x :=
  choose_centre G V blue n w (2 * d) outside (by omega) nonempty

private theorem separated {L : List α} {p : α → Bool} {x y : α}
    (hx : x ∈ L.filter p) (hy : y ∈ L.filter (fun z => !p z)) : x ≠ y := by
  rintro rfl
  simp [(List.mem_filter.mp hx).2] at hy

/-- Hall's theorem with deficiency d. A tight proper subset absorbs the
entire deficiency. If none exists, deleting one vertex preserves the
remaining inequalities with one unit of slack. -/
theorem hall {G : List α} {V : List β} {d : Nat} (hg : G.Nodup) (hv : V.Nodup) (h : HallBound G V blue d) :
    ∃ M, Matching G V blue M ∧ V.length ≤ M.length + d := by
  classical
  by_cases tight : ∃ p : β → Bool, 0 < (V.filter p).length ∧
      (V.filter p).length < V.length ∧
      (V.filter p).length = (neighbourhood G blue (V.filter p)).length + d
  · obtain ⟨p, hp, hlt, ht⟩ := tight
    have sizes := split_count V p
    have hlt' : (V.filter (fun y => !p y)).length < V.length := by omega
    have left : HallBound G (V.filter p) blue d := by
      intro q
      rw [List.filter_filter]
      apply h
    obtain ⟨M, ⟨m₁,m₂⟩, m₃⟩ := hall hg (hv.sublist List.filter_sublist) left
    obtain ⟨L, ⟨l₁,l₂⟩, l₃⟩ := hall (List.Nodup.sublist List.filter_sublist hg)
      (List.Nodup.sublist List.filter_sublist hv) (reduce_right p h ht)
    refine ⟨M ++ L, ⟨?_, List.pairwise_append.mpr ⟨m₂,l₂,?_⟩⟩, by rw [List.length_append]; omega⟩
    · intro e he
      rcases List.mem_append.mp he with hm | hl
      · obtain ⟨a,b,c⟩ := m₁ e hm
        exact ⟨a, (List.mem_filter.mp b).1, c⟩
      · obtain ⟨a,b,c⟩ := l₁ e hl
        exact ⟨(List.mem_filter.mp a).1, (List.mem_filter.mp b).1, c⟩
    · intro e he f hf
      obtain ⟨a,b,edge⟩ := m₁ e he
      obtain ⟨c,d,_⟩ := l₁ f hf
      have hit : e.1 ∈ neighbourhood G blue (V.filter p) :=
        List.mem_filter.mpr ⟨a, List.any_eq_true.mpr ⟨e.2, b, edge⟩⟩
      exact ⟨separated hit c, separated b d⟩
  · cases V with
    | nil => exact ⟨[], by simp [Matching]⟩
    | cons y ys =>
      have tail := List.nodup_cons.mp hv
      have strict (p : β → Bool) : (ys.filter p).length = 0 ∨
          (ys.filter p).length < (neighbourhood G blue (ys.filter p)).length + d := by
        let q := fun z => p z && decide (z ≠ y)
        have eq : (y :: ys).filter q = ys.filter p := by
          rw [List.filter_cons_of_neg (by simp [q])]
          apply List.filter_congr
          intro z hz
          have hzy : z ≠ y := fun he => tail.1 (he ▸ hz)
          simp [q, hzy]
        have short : ((y :: ys).filter q).length < (y :: ys).length := by
          rw [eq]
          exact Nat.lt_succ_of_le (List.length_filter_le p ys)
        specialize h q
        have slack := fun pos ht => tight ⟨q, pos, short, ht⟩
        rw [eq] at h slack
        rcases Nat.eq_zero_or_pos (ys.filter p).length with hz | hp
        · exact .inl hz
        · exact .inr (Nat.lt_of_le_of_ne h (slack hp))
      by_cases hd : 0 < d
      · have hr : HallBound G ys blue (d-1) := by
          intro p
          have := strict p
          omega
        obtain ⟨M, ⟨m, mm⟩, hm⟩ := hall hg tail.2 hr
        refine ⟨M, ⟨?_, mm⟩, by rw [List.length_cons]; omega⟩
        intro e he
        obtain ⟨a,b,c⟩ := m e he
        exact ⟨a,List.mem_cons_of_mem _ b,c⟩
      · have one := h (fun z => decide (z = y))
        simp only [List.filter_eq, List.count_cons_self, List.count_eq_zero_of_not_mem tail.1,
          Nat.zero_add, List.replicate_one, List.length_singleton] at one
        have hn : 0 < (neighbourhood G blue [y]).length := by omega
        obtain ⟨x,hx,he⟩ := List.length_filter_pos_iff.mp hn
        have edge : blue x y = true := by simpa using he
        have hr : HallBound (G.erase x) ys blue d := by
          intro p
          have := strict p
          have hdel := neighbourhood_loss (List.erase_sublist (a := x) (l := G))
            (r := 1) (by rw [List.length_erase_of_mem hx]; omega) blue (ys.filter p)
          omega
        obtain ⟨M, ⟨m,mm⟩, hm⟩ := hall (hg.erase x) tail.2 hr
        refine ⟨(x,y) :: M, ⟨?_, List.pairwise_cons.mpr ⟨?_,mm⟩⟩, by simp; omega⟩
        · intro e he'
          rcases List.mem_cons.mp he' with rfl | em
          · exact ⟨hx, by simp, edge⟩
          · obtain ⟨a,b,c⟩ := m e em
            exact ⟨List.mem_of_mem_erase a,List.mem_cons_of_mem _ b,c⟩
        · intro e em
          obtain ⟨a,b,_⟩ := m e em
          exact ⟨Ne.symm (hg.mem_erase_iff.mp a).1, fun ey => tail.1 ((show e.2 = y from ey.symm) ▸ b)⟩
termination_by V.length
decreasing_by all_goals simp_all only [List.length_cons] <;> omega

private theorem Expands.hallBound {w k : Nat} {x : α}
    (hx : Expands G V blue w k x) (p : β → Bool)
    (nb : ∀ y ∈ V.filter p, blue x y = true) (le : (V.filter p).length ≤ w) :
    HallBound G (V.filter p) blue k := by
  intro q
  have bound := List.length_filter_le q (V.filter p)
  have inc : ∀ y ∈ (V.filter p).filter q, blue x y = true :=
    fun y hy => nb y (List.mem_filter.mp hy).1
  rw [List.filter_filter] at bound inc ⊢
  exact hx _ inc (Nat.le_trans bound le)

theorem centre_matching {w k : Nat} {x : α} (hg : G.Nodup) (hv : V.Nodup)
    (hx : Expands G V blue w k x) (p : β → Bool)
    (nb : ∀ y ∈ V.filter p, blue x y = true) (le : (V.filter p).length ≤ w) :
    ∃ M, Matching G (V.filter p) blue M ∧ (V.filter p).length ≤ M.length + k :=
  hall hg (hv.sublist List.filter_sublist) (hx.hallBound p nb le)

/-- After choosing x, one may also discard r vertices of G. The deficiency
goes up by at most r. The predicate keep can depend on the chosen centre. -/
theorem trimmed_matching {w k r : Nat} {x : α} (hg : G.Nodup) (hv : V.Nodup)
    (hx : Expands G V blue w k x) (p : β → Bool)
    (nb : ∀ y ∈ V.filter p, blue x y = true) (le : (V.filter p).length ≤ w)
    (keep : α → Bool) (loss : G.length ≤ (G.filter keep).length + r) :
    ∃ M, Matching (G.filter keep) (V.filter p) blue M ∧
      (V.filter p).length ≤ M.length + (k + r) := by
  apply hall (hg.sublist List.filter_sublist) (hv.sublist List.filter_sublist)
  intro q
  have original := hx.hallBound p nb le q
  have removed := neighbourhood_loss List.filter_sublist loss blue ((V.filter p).filter q)
  omega

/-- Centre selection and matching in the form used for the blue case.
Here G is the set of good points, p selects U from V, and keep selects A
from G after the choice of x. -/
theorem choose_with_matching (G : List α) (V : List β) (blue : α → β → Bool)
    (hg : G.Nodup) (hv : V.Nodup)
    (n w d : Nat) (outside : V.length + w ≤ n) (enough : w - 2 * d ≤ G.length)
    (nonempty : 0 < G.length) (hd : 0 < d) :
    ∃ x ∈ G, ∀ (p : β → Bool) (keep : α → Bool),
      (∀ y ∈ V.filter p, blue x y = true) →
      (V.filter p).length ≤ w →
      G.length ≤ (G.filter keep).length + (d + 1) →
      ∃ M, Matching (G.filter keep) (V.filter p) blue M ∧
        (V.filter p).length ≤ M.length + (n / 6 + 4 * d) := by
  by_cases hw : 0 < w
  · obtain ⟨x, hx, h⟩ := choose_centre G V blue n w (w - G.length) outside (by omega) (by omega)
    refine ⟨x, hx, ?_⟩
    intro p keep nb le loss
    obtain ⟨M, hM, size⟩ := trimmed_matching hg hv h p nb le keep loss
    exact ⟨M, hM, by omega⟩
  · obtain ⟨x, hx⟩ := List.length_pos_iff_exists_mem.mp nonempty
    refine ⟨x, hx, ?_⟩
    intro p keep _ le _
    exact ⟨[], by simp [Matching], by omega⟩

end Expansion

#print axioms Expansion.choose_centre
#print axioms Expansion.choose_adaptive
#print axioms Expansion.hall
#print axioms Expansion.choose_with_matching
