import Std

/-!
# Constant error under successive tree deletions

A step removes m vertices and leaves s. The centre fee is measured
before reconnection. Natural subtraction m - s is the positive part.
-/
namespace Assembly

inductive Steps (C : Nat) : Nat → Nat → Prop where
  | finish {n cost : Nat} (stop : n < 96) (pay : cost ≤ n) : Steps C n cost
  | cheap {m s fee rest cost : Nat}
      (size : 24 ≤ m) (localCost : fee ≤ 2)
      (tail : Steps C s rest) (combine : cost ≤ fee + rest) : Steps C (m + s) cost
  | centre {m s fee rest cost : Nat}
      (quarter : m + s < 4*m) (localCost : 12*fee ≤ m - s + 12*C)
      (tail : Steps C s rest) (trivial : rest ≤ s)
      (combine : cost ≤ fee + rest + 2) : Steps C (m + s) cost

/-- If either part is small, the residual order is less than 36(C+2).
Otherwise min(m,s) absorbs the entire local error and the two endpoints. -/
theorem centre_step {C m s fee rest cost : Nat}
    (quarter : m + s < 4*m) (localCost : 12*fee ≤ m - s + 12*C)
    (trivial : rest ≤ s) (combine : cost ≤ fee + rest + 2)
    (tail : 12*rest ≤ s + 12*(34*(C+2))) :
    12*cost ≤ m + s + 12*(34*(C+2)) := by
  omega

theorem accumulated {C n cost : Nat} (pos : 1 ≤ C) (run : Steps C n cost) :
    12*cost ≤ n + 12*(34*(C+2)) := by
  induction run with
  | finish stop pay => omega
  | cheap size localCost tail combine ih => omega
  | centre quarter localCost tail trivial combine ih =>
    exact centre_step quarter localCost trivial combine ih

/-- The uniform bound used in the paper. -/
theorem total_bound {C n cost : Nat} (pos : 1 ≤ C) (run : Steps C n cost) :
    12*cost ≤ n + 12*(48*(C+2)) := by
  have := accumulated pos run
  omega

#print axioms centre_step
#print axioms accumulated
#print axioms total_bound

end Assembly
