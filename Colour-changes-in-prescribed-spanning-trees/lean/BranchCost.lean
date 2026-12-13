import Std

/-!
# The cost of the remaining branches

Lean 4.19.0 with the standard library. All inequalities use natural numbers
with denominators cleared. The hypotheses are the counts obtained by the
embedding argument in the paper. This file checks the arithmetic from those
counts onwards. It does not construct the embedding or the blue matching.
-/

namespace BranchCost

/-- The constant 1/12 comes from the integer inequality
    6(k - 2) ≤ k(k - 1), with equality at k = 3 and k = 4. -/
theorem coefficient (k : Nat) (hk : 2 ≤ k) :
    6 * (k - 2) ≤ k * (k - 1) := by
  by_cases large : 6 ≤ k
  · have := Nat.mul_le_mul_right (k - 1) large
    omega
  have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- The arithmetic contradiction in the choice of the centre.
    In the proposed deletion process there are L disjoint witness sets,
    each of size at most w and all outside W. Their total size is total.
    Summing the strict inequalities for their deleted neighbourhoods gives
    the hypothesis gaps. Disjointness and these counts are inputs. -/
theorem centre_count {b w m L total : Nat}
    (hb : b ≤ w) (pos : 1 ≤ L)
    (outside : total + w ≤ m) (sizes : total ≤ L * w)
    (gaps : 6 * (w - b) + L * (m + 6 * b) < 6 * total) : False := by
  rw [Nat.mul_add, Nat.mul_left_comm L 6] at gaps
  have := Nat.le_mul_of_pos_left b pos
  have few : L < 6 := by
    apply Nat.lt_of_not_ge
    intro h
    have hm := Nat.mul_le_mul_right m h
    omega
  -- Only five possible numbers of witnesses remain.
  have : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 ∨ L = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Counts after embedding the prefix. P is the pool available for paid
branches of size at least k, and r counts the red neighbours in W.
The three alternatives record why we stopped. -/
structure Pool (K N k w u r P : Nat) : Prop where
  size : 2 ≤ k
  uw : u ≤ w
  disjoint : u + w ≤ N
  red : (5*w ≤ 2*N ∧ 100*r ≤ N) ∨ r ≤ 100*K
  capacity : P ≤ u + r
  stop : P ≤ r + 4*K ∨ 6*P ≤ N + 6*(304*K) ∨ (k-1)*P ≤ (k-2)*u + k*r + 5*K

variable {K N k w u r P m s paid mixed : Nat}

/-- Bound both P/k and P. The second estimate is useful for k ≥ 6. -/
theorem residual_cost (pool : Pool K N k w u r P) :
    12*P ≤ k*(N + 12*(200*K)) ∧ 2*P ≤ N + 200*K := by
  obtain ⟨hk,uw,disjoint,red,capacity,stop⟩ := pool
  refine ⟨?_, by omega⟩
  have base := Nat.mul_le_mul_right (N + 12*(200*K)) hk
  rcases stop with small | matched | exhausted
  · omega
  · omega
  -- Multiplying by k-1 clears the denominator in the exhausted case.
  have budget : 2*u + 12*r + 60*K ≤ N + 12*(200*K) := by omega
  apply Nat.le_trans _ (Nat.mul_le_mul_left k budget)
  apply Nat.le_of_mul_le_mul_left (c := k-1) _ (by omega)
  rw [Nat.mul_left_comm (k-1) 12, ← Nat.mul_assoc (k-1) k, Nat.mul_comm (k-1) k,
      Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ 2, Nat.mul_left_comm _ 12,
      Nat.mul_left_comm (k*(k-1)) 60]
  have main := Nat.mul_le_mul_right u (coefficient k hk)
  rw [Nat.mul_assoc 6] at main
  have big : k ≤ k*(k-1) := Nat.le_mul_of_pos_right k (by omega)
  have redCost := Nat.mul_le_mul_right r big
  have tail := Nat.le_mul_of_pos_left K (show 0 < k*(k-1) by omega)
  omega

/-- The s spare host vertices can be left in the paid pool, apart from
at most 16K exceptions. Natural subtraction gives the positive part. -/
theorem single_centre (pool : Pool K N k w u r P) (host : N = m+s) (hK : 1 ≤ K)
    (unused : k*paid + s ≤ P + 16*K ∨ paid = 0)
    (count : mixed ≤ paid + 2*(4*K^2 + 4*K) + 16*K + 1) :
    12*mixed ≤ (m-s) + 12*(10000*K^2) := by
  obtain ⟨ratio,half⟩ := residual_cost pool
  have hp : 12*paid ≤ (m-s) + 12*(220*K) := by
    rcases unused with used | zero
    · rcases Nat.le_total k 6 with small | large
      · have shift := Nat.mul_le_mul_right s small
        have room := Nat.mul_le_mul_right K pool.size
        have slack : N + 12*(200*K) + 240*K ≤ (m-s) + 12*(220*K) + 2*s := by omega
        have budget := Nat.mul_le_mul_left k slack
        rw [Nat.mul_add, Nat.mul_add k _ (2*s), Nat.mul_left_comm k 240,
            Nat.mul_left_comm k 2] at budget
        apply Nat.le_of_mul_le_mul_left (c := k) _ (Nat.lt_of_lt_of_le (by decide) pool.size)
        rw [Nat.mul_left_comm k 12]
        omega
      · have := Nat.mul_le_mul_right paid large
        omega
    · omega
  have := Nat.le_mul_of_pos_left K hK
  rw [Nat.pow_two] at count ⊢
  omega

end BranchCost

#print axioms BranchCost.coefficient
#print axioms BranchCost.centre_count
#print axioms BranchCost.residual_cost
#print axioms BranchCost.single_centre
