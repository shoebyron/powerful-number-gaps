import Std

namespace PowerGap

/-- A single prime. a,b,c are the valuations of x,y,z in their original order.
u is the valuation of the gcd of pair products, v that of the lcm of gaps.
r is the valuation of a squarefree divisor of xyz times the gap product. -/
theorem local_budget (a b c u v r : Nat)
    (ha : a = 0 ∨ 2 ≤ a) (hb : b = 0 ∨ 2 ≤ b) (hc : c = 0 ∨ 2 ≤ c)
    (hr : r ≤ 1) (support : r = 0 ∨ 0 < a+b+c ∨ 0 < v)
    (uxy : u ≤ a+b) (uxz : u ≤ a+c) (uyz : u ≤ b+c)
    (vxy : min a b ≤ v) (vxz : min a c ≤ v) (vyz : min b c ≤ v) :
    2*u + 2*r ≤ a+b+c + 2*v := by
  omega

end PowerGap
