# Checked Lean declarations

The following are the types and axiom dependencies reported by Lean 4.34.1 on 15 December 2026. [Verification details](VERIFICATION.md) give the commands, provenance and limitations. See [LineReplay.lean](LineReplay.lean) for the source with explicit binder types.

## End-to-end application

The first three declarations spell out the upstream inequality, the two-sided radical estimate and the catalog formula with the predicate expanded. All three use the actual upstream proof. The last declaration, the obstruction to improving the LCM exponent, also checks in the core without the vendor imports.

```text
PowerGap.tuple_statement (s d : ℕ) (hd : d ≤ s) (t : Fin d → ℤ) (hi : Function.Injective t)
  (hg : (Finset.univ.gcd fun p => t p.1 - t p.2) = 1) (i j : Fin d) :
  |↑(t i) - ↑(t j)| ≤
    ↑(ack 16 (s + 5)) * (∏ p ∈ (∏ a, ∏ b > a, (t a - t b)).natAbs.primeFactors, ↑p) ^ (1 + 1 / (↑s + 1))
'PowerGap.tuple_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.combined_statement (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ),
        0 < x →
          x < y →
            y < z →
              Powerful x →
                Powerful y →
                  Powerful z → C * (↑y * ↑z / ↑x) ^ (1 - ε) ≤ ↑(weight x y z) ∧ ↑(weight x y z) ≤ ↑(Q x y z) ^ 2
'PowerGap.combined_statement' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.unfolded_catalog :
  ∃ c,
    ∃ (_ : c > 0),
      ∀ (k : ℕ),
        ↑(Nat.nth (fun n => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n) (k + 2)) -
            ↑(Nat.nth (fun n => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n) k) >
          ↑(Nat.nth (fun n => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n) k) ^ c
'PowerGap.unfolded_catalog' depends on axioms: [propext, Classical.choice, Quot.sound]
w439130.w705092.v178587 : v531393
'w439130.w705092.v178587' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.linked_four_points : FourPointEstimate
'PowerGap.linked_four_points' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.linked_height : HeightInput
'PowerGap.linked_height' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.linked_refined (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ),
        0 < x → x < y → y < z → Powerful x → Powerful y → Powerful z → C * (↑y * ↑z / ↑x) ^ (1 - ε) ≤ ↑(weight x y z)
'PowerGap.linked_refined' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.linked_lcm (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ), 0 < x → x < y → y < z → Powerful x → Powerful y → Powerful z → C * ↑x ^ (1 / 2 - ε) ≤ ↑(Q x y z)
'PowerGap.linked_lcm' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.linked_diameter (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ), 0 < x → x < y → y < z → Powerful x → Powerful y → Powerful z → C * ↑x ^ (1 / 6 - ε) ≤ ↑(z - x)
'PowerGap.linked_diameter' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.linked_polynomial_gap :
  ∃ c, ∃ (_ : c > 0), ∀ (k : ℕ), ↑(Nat.nth Powerful (k + 2)) - ↑(Nat.nth Powerful k) > ↑(Nat.nth Powerful k) ^ c
'PowerGap.linked_polynomial_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.no_larger_exponent (ε C : ℝ) (he : 0 < ε) (hC : 0 < C) (N : ℕ) :
  ∃ x y z, N < x ∧ x < y ∧ y < z ∧ Powerful x ∧ Powerful y ∧ Powerful z ∧ ↑(Q x y z) < C * ↑x ^ (1 / 2 + ε)
'PowerGap.no_larger_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Core definitions, arithmetic and conditional bounds

These checks require the pinned dependencies only. The parameters named H in these intermediate results are explicit premises. The linked results above discharge them.

```text
def PowerGap.Powerful : ℕ → Prop :=
fun n => ∀ p ∈ n.primeFactors, p ^ 2 ∣ n
def PowerGap.Q : ℕ → ℕ → ℕ → ℕ :=
fun x y z => ((y - x).lcm (z - y)).lcm (z - x)
def PowerGap.G : ℕ → ℕ → ℕ → ℕ :=
fun x y z => ((x * y).gcd (x * z)).gcd (y * z)
def PowerGap.D : ℕ → ℕ → ℕ → ℕ :=
fun x y z => (y - x) * (z - y) * (z - x)
def PowerGap.rad : ℕ → ℕ :=
fun n => ∏ p ∈ n.primeFactors, p
def PowerGap.R : ℕ → ℕ → ℕ → ℕ :=
fun x y z => rad (x * y * z * D x y z)
def PowerGap.common : ℕ → ℕ → ℕ → ℕ :=
fun x y z => (x.gcd y).gcd z
def PowerGap.weight : ℕ → ℕ → ℕ → ℕ :=
fun x y z => common x y z * rad (D x y z) ^ 2
def PowerGap.FourPointEstimate : Prop :=
∀ (s : ℕ),
  4 ≤ s →
    ∃ B,
      ∀ (x y z : ℕ),
        0 < x → x < y → y < z → Real.log (↑y * ↑z / ↑(G x y z)) ≤ (1 + 1 / (↑s + 1)) * Real.log ↑(R x y z) + B
def PowerGap.HeightInput : Prop :=
∀ (δ : ℝ),
  0 < δ →
    ∃ B,
      0 ≤ B ∧
        ∀ (x y z : ℕ),
          0 < x → x < y → y < z → Real.log ↑y + Real.log ↑z - Real.log ↑(G x y z) ≤ (1 + δ) * Real.log ↑(R x y z) + B
PowerGap.local_budget (a b c u v r : ℕ) (ha : a = 0 ∨ 2 ≤ a) (hb : b = 0 ∨ 2 ≤ b) (hc : c = 0 ∨ 2 ≤ c) (hr : r ≤ 1)
  (support : r = 0 ∨ 0 < a + b + c ∨ 0 < v) (uxy : u ≤ a + b) (uxz : u ≤ a + c) (uyz : u ≤ b + c) (vxy : min a b ≤ v)
  (vxz : min a c ≤ v) (vyz : min b c ≤ v) : 2 * u + 2 * r ≤ a + b + c + 2 * v
'PowerGap.local_budget' depends on axioms: [propext, Quot.sound]
PowerGap.radical_budget {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z) (px : Powerful x) (py : Powerful y)
  (pz : Powerful z) : G x y z ^ 2 * R x y z ^ 2 ∣ x * y * z * Q x y z ^ 2
'PowerGap.radical_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.refined_budget {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z) (px : Powerful x) (py : Powerful y)
  (pz : Powerful z) : G x y z ^ 2 * R x y z ^ 2 ∣ x * y * z * weight x y z
'PowerGap.refined_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.weight_dvd {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z) (px : Powerful x) (py : Powerful y)
  (pz : Powerful z) : weight x y z ∣ Q x y z ^ 2
'PowerGap.weight_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.marks {x y z : ℕ} (hx : 0 < x) (h : x < y) (k : y < z) :
  ∃ t,
    Function.Injective t ∧
      (Finset.univ.gcd fun p => t p.1 - t p.2) = 1 ∧
        |↑(t 3) - ↑(t 0)| = ↑y * ↑z / ↑(G x y z) ∧ ∏ p ∈ (vand t).natAbs.primeFactors, ↑p ≤ ↑(R x y z)
'PowerGap.marks' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.log_of_marks {B e : ℝ} (he : 0 ≤ e) (hb : 0 ≤ B)
  (H :
    ∀ (t : Fin 4 → ℤ),
      Function.Injective t →
        (Finset.univ.gcd fun p => t p.1 - t p.2) = 1 →
          ∀ (i j : Fin 4), |↑(t i) - ↑(t j)| ≤ B * (∏ p ∈ (vand t).natAbs.primeFactors, ↑p) ^ (1 + e))
  (x y z : ℕ) (hx : 0 < x) (h : x < y) (k : y < z) :
  Real.log (↑y * ↑z / ↑(G x y z)) ≤ (1 + e) * Real.log ↑(R x y z) + Real.log B
'PowerGap.log_of_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.height_of_four_points (H : FourPointEstimate) : HeightInput
'PowerGap.height_of_four_points' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.log_lcm (H : HeightInput) (ε : ℝ) (he : 0 < ε) :
  ∃ B,
    0 ≤ B ∧
      ∀ (x y z : ℕ),
        0 < x →
          x < y → y < z → Powerful x → Powerful y → Powerful z → (1 / 2 - ε) * Real.log ↑x ≤ Real.log ↑(Q x y z) + B
'PowerGap.log_lcm' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.refined_bound (H : HeightInput) (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ),
        0 < x → x < y → y < z → Powerful x → Powerful y → Powerful z → C * (↑y * ↑z / ↑x) ^ (1 - ε) ≤ ↑(weight x y z)
'PowerGap.refined_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.lcm_bound (H : HeightInput) (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ), 0 < x → x < y → y < z → Powerful x → Powerful y → Powerful z → C * ↑x ^ (1 / 2 - ε) ≤ ↑(Q x y z)
'PowerGap.lcm_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.diameter (H : HeightInput) (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ), 0 < x → x < y → y < z → Powerful x → Powerful y → Powerful z → C * ↑x ^ (1 / 6 - ε) ≤ ↑(z - x)
'PowerGap.diameter' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.polynomial_gap (H : HeightInput) :
  ∃ c, ∃ (_ : c > 0), ∀ (k : ℕ), ↑(Nat.nth Powerful (k + 2)) - ↑(Nat.nth Powerful k) > ↑(Nat.nth Powerful k) ^ c
'PowerGap.polynomial_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.pell_examples (N : ℕ) :
  ∃ n,
    N < n ∧
      Powerful (n ^ 2) ∧
        Powerful ((n + 1) ^ 2) ∧ Powerful (n ^ 2 + 4 * n + 2) ∧ Q (n ^ 2) ((n + 1) ^ 2) (n ^ 2 + 4 * n + 2) = 4 * n + 2
'PowerGap.pell_examples' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.no_larger_exponent (ε C : ℝ) (he : 0 < ε) (hC : 0 < C) (N : ℕ) :
  ∃ x y z, N < x ∧ x < y ∧ y < z ∧ Powerful x ∧ Powerful y ∧ Powerful z ∧ ↑(Q x y z) < C * ↑x ^ (1 / 2 + ε)
'PowerGap.no_larger_exponent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Conditional application and separate projection

The premises here refer to genuine upstream propositions. The geometric projection is a separate check. The integer route uses v531393.

```text
'PowerGap.extract_heights' depends on axioms: [propext, Classical.choice, Quot.sound]
'PowerGap.four_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'PowerGap.from_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
'PowerGap.refined_from_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
'PowerGap.lcm_from_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
'PowerGap.diameter_from_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
'PowerGap.polynomial_gap_from_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
PowerGap.four_points (h : w439130.w705092.v531393) : PowerGap.FourPointEstimate
PowerGap.lcm_from_lines (h : w439130.w705092.v531393) (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ),
        0 < x →
          x < y →
            y < z →
              PowerGap.Powerful x →
                PowerGap.Powerful y → PowerGap.Powerful z → C * ↑x ^ (1 / 2 - ε) ≤ ↑(PowerGap.Q x y z)
PowerGap.diameter_from_lines (h : w439130.w705092.v531393) (ε : ℝ) (he : 0 < ε) :
  ∃ C,
    0 < C ∧
      ∀ (x y z : ℕ),
        0 < x →
          x < y →
            y < z → PowerGap.Powerful x → PowerGap.Powerful y → PowerGap.Powerful z → C * ↑x ^ (1 / 6 - ε) ≤ ↑(z - x)
PowerGap.polynomial_gap_from_lines (h : w439130.w705092.v531393) :
  ∃ c,
    ∃ (_ : c > 0),
      ∀ (k : ℕ),
        ↑(Nat.nth PowerGap.Powerful (k + 2)) - ↑(Nat.nth PowerGap.Powerful k) > ↑(Nat.nth PowerGap.Powerful k) ^ c
```
