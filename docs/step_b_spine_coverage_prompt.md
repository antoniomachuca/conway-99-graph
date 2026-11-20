# Step B Frontier Prompt: The Spine Coverage Theorem on Conway's 99-Graph

---

## 1. High-Level Mission &amp; Epistemological Directives

You are a Senior Research Mathematician and expert formalizer in **Lean 4 (v4.33.1)**.

### The Objective

Formally close the **Non-Twin Involution Branch** ($hZ_2$, `NoInvolutionOneFixed`) of the 50-year-old **Conway's 99-Graph Problem** by proving in the Lean 4 kernel:

```lean
theorem conway_no_quotient_system : ¬ ∃ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int), QuotientSystem Q S
```

From this theorem, the repository's existing Lean 4 architecture automatically derives:

```lean
theorem noInvolutionOneFixed : NoInvolutionOneFixed
theorem conway_aut_trivial_of_hZ2_hP11 : ∀ (A : Matrix99 Nat), ConwayAdj A → Aut A = {1}
```

thereby achieving the unconditional classification that Conway's 99-Graph, if it exists, is rigid ($\mathrm{Aut}(G) = \{1\}$).

### Strict Scientific Integrity Directives (Anti-AI-Slop)

1. **Radical Honesty:** Speak soberly and realistically. No AI-hype, no artificial complacency, no declarations of "solved" until verified by the Lean 4 kernel.
2. **Four-State Taxonomy:** Every mathematical statement belongs strictly to one of:
   - **PROVED:** 0 `sorry`, 0 `sorryAx`, 0 project-specific axioms; `#print axioms` shows a subset of `[propext, Quot.sound]` (choice-free) or `[propext, Classical.choice, Quot.sound]` (classical).
   - **COMPILED:** Code compiles cleanly with Lean 4, but depends on uncertified premises or `sorry`.
   - **EXPLORED:** Heuristic search, Python scripts, SAT runs without DRAT certification.
   - **PENDING:** Open mathematical conjectures (Step B is currently **PENDING**).
3. **Forensic Anti-Hallucination:**
   - **No circular definitions (Tautology Traps):** Never define the target demand vector as $b_i := \sum A x$ and claim feasibility is proved.
   - **Kernel Performance Discipline:** Lean 4 kernel term reduction cannot tolerate $O(N)$ linear lookups on linked lists (e.g., `List.getD`) over 420 equations ($\approx 10^8$ operations cause kernel thrashing and 50 GB swap). All tables must use direct pattern-matching `match e with | 0 => ...` returning plain `Nat` (never dependent proof terms `⟨val, by decide⟩` in branches, which blow up the elaborator AST to 12+ GB).

---

## 2. Mathematical Context: Conway's 99-Graph and $hZ_2$

### 2.1 The 99-Graph

A **Conway 99-Graph** is a strongly regular graph $\mathrm{srg}(99, 14, 1, 2)$:

- Number of vertices: $v = 99$.
- Vertex degree: $k = 14$.
- Common neighbors of adjacent vertices: $\lambda = 1$ (every edge lies in a unique triangle).
- Common neighbors of non-adjacent vertices: $\mu = 2$ (every non-edge has exactly 2 common neighbors).

### 2.2 Symmetries and the Involution Branch ($hZ_2$)

Conway asked in 1969 whether such a graph exists. Decades of literature (Makhnev–Minakova 2004, Behbahani–Lam 2011, Djematene) established:

- If $G$ has non-trivial automorphisms, $\mathrm{Aut}(G)$ has prime order $p \in \{2, 3, 5, 7, 11\}$.
- **Excluded:** $p = 7$ (Makhnev–Minakova; certified in Lean kernel `conway_no_z7_automorphism_kernel`), $p = 5$ (`conway_no_order5`), $p = 11$ (Behbahani–Lam; certified at CNF scope with Kissat/CaDiCaL + DRAT), and $p = 3$ (Djematene $\mathbb{Z}[\omega]$ discriminant obstruction; certified in Lean kernel `conway_no_z3_fpf` and `conway_no_z3_fixed3`).
- **The Only Surviving Branch (**$p = 2$**):** An involution $t \in \mathrm{Aut}(G)$ cannot have 0 fixed points, nor $\ge 2$ fixed points. It can only have **exactly 1 fixed point** $v_0$ (`NoInvolutionOneFixed`, denoted $hZ_2$).

### 2.3 The Rooted Residual Representation

Let $v_0$ be the unique fixed vertex. The 98 remaining vertices partition into:

1. $N(v_0)$: 14 neighbors, which $t$ pairs into **7 matching edges** (each forming a triangle with $v_0$).
2. $\Delta(v_0)$: 84 non-neighbors (far vertices).

In the canonical block coordinates, $t$ acts on the 84 far vertices as a fixed permutation $\mathrm{flip}_{84}$, partitioning the 84 vertices into **42 orbits of size 2**:

$$
\mathcal{O} = \{ \{y, \mathrm{flip}_{84}(y)\} \mid y \in \text{Fin } 84 \}
$$

---

## 3. The 42-Vertex Quotient System $(Q, S)$

For any $\mathrm{flip}_{84}$-invariant Conway residual adjacency matrix $X \in \{0, 1\}^{84 \times 84}$, the interaction between orbits induces two matrices indexed by $\text{Fin } 42 \times \text{Fin } 42$:

1. **Even quotient matrix** $Q \in \mathbb{N}^{42 \times 42}$:
   $$
   Q(o, o') = X(\mathrm{rep}(o), \mathrm{rep}(o')) + X(\mathrm{rep}(o), \mathrm{flip}_{84}(\mathrm{rep}(o')))
   $$
2. **Odd signed quotient matrix** $S \in \{-1, 0, 1\}^{42 \times 42}$:
   $$
   S(o, o') = X(\mathrm{rep}(o), \mathrm{rep}(o')) - X(\mathrm{rep}(o), \mathrm{flip}_{84}(\mathrm{rep}(o')))
   $$

### 3.1 Combinatorial Incidence on the Fano Plane

- The 14 neighbors of $v_0$ form 7 matching edges $v \in \{0, \dots, 6\}$.
- Incidence matrix $E \in \{0, 1\}^{7 \times 42}$: $E(v, o) = 1$ iff orbit $o$ meets matching edge $v$.
  - **Fact:** Every orbit $o$ meets exactly **2** matching edges.
  - The matching edges between orbits form the lines of the Fano plane $PG(2, 2)$.
  - Overlap matrix: $M_q = E^T E \in \mathbb{N}^{42 \times 42}$, where $M_q(o, o') = |e(o) \cap e(o')| \in \{0, 1, 2\}$.
- Gauge signs $g \in \{-1, 0, 1\}^{7 \times 42}$:
  - For matching edge $v$ and orbit $o$: $g(v, o) \in \{+1, -1\}$ if $E(v, o) = 1$, and $0$ if $E(v, o) = 0$.
  - Gram matrix: $G = \sum_{v=0}^6 g_v g_v^T \in \mathbb{Z}^{42 \times 42}$.

### 3.2 Formal Definition in Lean 4: `QuotientSystem Q S`

A pair of matrices $(Q, S)$ is a `QuotientSystem` if and only if it satisfies the following 10 conjuncts:

```lean
def QuotientSystem (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int) : Prop :=
  -- 1. Bounds: entries <= 2
  (∀ o o', Q o o' ≤ 2) ∧
  -- 2. Hollow diagonal
  (∀ o, Q o o = 0) ∧
  -- 3. Symmetric
  (∀ o o', Q o o' = Q o' o) ∧
  -- 4. Degree: row sum 12
  (∀ o, sumFin (fun w => Q o w) = 12) ∧
  -- 5. Quadratic Even Equation (U): Q² + Q + Mq = 12·I + 4·J
  (∀ o o', sumFin (fun w => Q o w * Q w o') + Q o o' + Mq o o' =
    (if o = o' then 12 else 0) + 4) ∧
  -- 6. External Line Equation (Ue): ∑_w E(v, w) Q(o, w) + 2 E(v, o) = 4
  (∀ o (v : Fin 7), sumFin (fun w => E v w * Q o w) + 2 * E v o = 4) ∧
  -- 7. Odd Range: entries in {-1, 0, +1}
  (∀ o o', S o o' = -1 ∨ S o o' = 0 ∨ S o o' = 1) ∧
  -- 8. Odd Symmetry: S^T = S
  (∀ o o', S o o' = S o' o) ∧
  -- 9. Quadratic Odd Equation (S): S² + S = 12·I - G
  (∀ o o', sumI (fun w => S o w * S w o') + S o o' = (if o = o' then 12 else 0) - G o o') ∧
  -- 10. Odd Gauge Conservation (So): ∑_w g(i, w) S(o, w) = 0
  (∀ o (i : Fin 7), sumI (fun w => g i w * S o w) = 0) ∧
  -- 11. Fundamental Link: Q(o, o') = 1 ↔ S(o, o') ≠ 0
  (∀ o o', Q o o' = 1 ↔ S o o' ≠ 0)
```

### 3.3 The Existing Lean 4 Forward Bridges

The repository contains complete, choice-free Lean 4 proofs of:

```lean
theorem quotient_forward {X : Matrix 84 84} (hX : ConwayAdj (block_A X))
    (hinv : ∀ y z, X (flip84 y) (flip84 z) = X y z) : QuotientSystem (Q X) (Sg X)

theorem noInvolution_of_noQuotient (hno : ¬ ∃ Q S, QuotientSystem Q S) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j)
```

**Conclusion:** Refuting `QuotientSystem Q S` immediately discharges $hZ_2$.

---

## 4. The Kneser Flow Formulation &amp; Step A Results

### 4.1 The 420 Kneser Demand Equations

- Each orbit $o \in \{0, \dots, 41\}$ meets 2 matching edges. The remaining 5 matching edges are called **external lines** to $o$.
- The pairs of external lines form a **Petersen graph** $KG(5, 2)$, having $\binom{5}{2} = 10$ pairs.
- Across all 42 orbits, there are $42 \times 10 = 420$ Kneser pairs / bucket equations.
- To each Kneser pair $e \in \{0, \dots, 419\}$, we associate two binary variables:
  $$
  u(e) = [S(o_1(e), o_2(e)) = +1], \quad v(e) = [S(o_1(e), o_2(e)) = -1]
  $$
  Since $S \\in \\{-1, 0, +1\\}$, the variables satisfy:
  $$
  u(e) + v(e) \le 1 \quad \forall e \in \{0, \dots, 419\}
  $$
- From equations $(U_e)$ and $(S_o)$, the system translates into an exact linear system:
  $$
  \sum_{e=0}^{419} \left( A_u(i, e) u(e) + A_v(i, e) v(e) \right) = b(i), \quad i \in \{0, \dots, 419\}
  $$
  where $A\_u, A\_v \\in \\{0, 1\\}^{420 \\times 420}$ are combinatorial matrices derived from the Fano gauge signs, and $b \\in \\mathbb{N}^{420}$ is the demand vector.

### 4.2 Integer Farkas Dual Lemma (PROVED, choice-free in Lean 4)

Let `sys : BucketSystem420` have matrices $A_u, A_v$ and demand $b$. For any integer multiplier vector $y \in \mathbb{Z}^{420}$, define:

- $c_u(e) = \sum_{i=0}^{419} y(i) A_u(i, e)$
- $c_v(e) = \sum_{i=0}^{419} y(i) A_v(i, e)$
- $\mathrm{pairCapZ}(c_u, c_v) = \max(0, c_u, c_v)$
- $\mathrm{totalDemandZ}(y) = \sum_{i=0}^{419} y(i) b(i)$

**Theorem (`global_farkas_integer_conflict`):**
If $\sum_{e=0}^{419} \mathrm{pairCapZ}(c_u(e), c_v(e)) < \mathrm{totalDemandZ}(y)$, then NO binary assignment $(u, v)$ with $u(e) + v(e) \le 1$ can satisfy $A_u u + A_v v = b$.
In Lean 4, this is verified by the boolean decider:

```lean
def verifyFarkasBool (sys : BucketSystem420) (y : Nat → Int) : Bool :=
  decide (sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) <
          totalDualDemandZ sys y)
```

### 4.3 What Step A Proved

For 6 concrete survivor skeletons isolated in empirical search (`r00_81`, `r04_145`, `r07_108`, `r07_126`, `r07_198`, `r07_214`), explicit dual vectors $y \in \mathbb{Z}^{420}$ (stencils of the form `embedOrbitStencil sys O mask`) satisfy `verifyFarkasBool = true`.
The kernel verifies each in ~1-2 minutes with 0 axioms beyond standard logic.

---

## 5. The Core Gap: What is Step B?

### 5.1 Why Step A is NOT Sufficient

Refuting 6 concrete vectors $b^{(1)}, \dots, b^{(6)}$ only proves:

$$
\forall k \in \{1, \dots, 6\}, \quad \text{System}(A_u, A_v, b^{(k)}) \text{ is unsatisfiable.}
$$

However, an arbitrary mathematical pair $(Q, S)$ satisfying `QuotientSystem Q S` generates a demand vector $b(Q, S)$ that depends on the unknown matrices $Q$ and $S$.

### 5.2 The Tautology Trap (Must Avoid!)

In previous naive attempts, an agent defined:

```lean
def sysB (S : Fin 42 → Fin 42 → Int) (i : Nat) : Nat :=
  sumRange 420 (fun e => sysAu i e * extractU S e + sysAv i e * extractV S e)
```

This makes $A_u u + A_v v = b$ trivially true by `rfl`, but then $b$ depends on the unknown solution $S$. You cannot evaluate `verifyFarkasBool` in the kernel without knowing $S$!

### 5.3 What Step B Must Prove

Step B is the **Spine Coverage Theorem**:
Prove that **every** hypothetical solution $(Q, S)$ of `QuotientSystem Q S` must specialize to one of the refuted cases, OR directly demonstrate that `QuotientSystem Q S` is contradictory.

Formally, one of the following three equivalent theorems must be proved in Lean 4:

#### Goal 1 (Direct Contradiction)

```lean
theorem conway_no_quotient_system : ¬ ∃ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int), QuotientSystem Q S
```

#### Goal 2 (Branch Coverage over Certified Tree)

```lean
-- A certified finite tree where each leaf is either:
-- 1. Arithmetically impossible (degree violation: ∑ b ≠ 10, b_r > 2, etc.)
-- 2. Zero-funnel violation (b_r = 0 but flow required)
-- 3. Farkas-certified leaf (one of the 6 survivor duals)
theorem spine_coverage (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) : False
```

#### Goal 3 (Universal Scanner Coverage)

```lean
-- There exists a computable dual scanner yOfScanner Q S such that:
theorem h_farkas_universal (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int)
    (hQS : QuotientSystem Q S) :
    verifyFarkasBool (sysOf Q S) (yOfScanner Q S) = true
```

---

## 6. Strategic Routes to Solve Step B

As a Senior Mathematician, you should evaluate and formalize the most tractable of the following three routes:

### Route 1: Direct Global Algebraic / Spectral Obstruction on $(Q, S)$

Before expanding 420 equations, analyze the matrix algebra of $(Q, S)$ directly:

1. **Equations:**
   - $Q^2 + Q + M_q = 12 I + 4 J$
   - $S^2 + S = 12 I - G$
   - $\sum_{w} g_{i, w} S_{o, w} = 0 \implies S g_i = 0$ for all 7 Fano vectors $g_i$.
   - Since $G = \sum_{i=0}^6 g_i g_i^T$, this means $S G = 0$ and $G S = 0$.
   - Multiplying $(S)$ by $S$: $S(S^2 + S) = S(12 I - G) = 12 S - S G = 12 S$.
   Therefore, $S^3 + S^2 - 12 S = 0$, so $S(S - 3I)(S + 4I) = 0$ on the subspace orthogonal to $G$.
   - Actually, $(S - 3I)(S + 4I) = -G$.
   - Trace identities: $\mathrm{Tr}(S) = 0$, $\mathrm{Tr}(S^2) = 420$.
2. **Eigenvalue Multiplicities:**
   - The minimal polynomial gives eigenvalues of $S$: $\lambda \in \{3, -4, 0\}$.
   - $\mathrm{Tr}(S) = 3 m_3 - 4 m_{-4} + 0 m_0 = 0 \implies 3 m_3 = 4 m_{-4}$.
   - Thus $4 \mid m_3$ and $m_3 = 4k, m_{-4} = 3k$.
   - $\mathrm{Tr}(S^2) = 9(4k) + 16(3k) = 36k + 48k = 84k = 420 \implies k = 5$.
   - Therefore, $m_3 = 20, m_{-4} = 15, m_0 = 42 - 20 - 15 = 7$.
3. **The Obstruction:**
   - Can $S \in \{-1, 0, 1\}^{42 \times 42}$ with $S_{ii} = 0$, $S = S^T$, $S g_i = 0$, and row norm restrictions exist with these exact integer eigenvalues and Fano gauge constraints?
   - If you can prove a mod-2 or mod-7 rank contradiction, or a Cauchy-Schwarz inequality violation between $Q$ and $S$, `QuotientSystem Q S` is refuted in under 100 lines of Lean without any branch-and-bound tree!

### Route 2: Single-Orbit Local Petersen Infeasibility (K5 Starvation)

- For any single orbit $o \in \{0, \dots, 41\}$, the 10 Kneser pairs correspond to the edges of the Petersen graph $KG(5, 2)$.
- The local equation $(U_e)$ forces $\sum_{w} E(v, w) Q(o, w) + 2 E(v, o) = 4$.
- Because $E(v, o) = 0$ on the 5 external lines, the sum of bucket demands on the 10 buckets of orbit $o$ is strictly constrained:
  $$
  \sum_{k=0}^9 b_k(o) = 10
  $$
- Furthermore, $0 \le b_k(o) \le 2$ for all $k$.
- Can a single Petersen graph support a binary edge-coloring / matching allocation satisfying the 10 bucket constraints and the zero-funnels ($b_k = 0$)?
- If a universal single-orbit certificate exists (e.g. `embedOrbitStencil sys o 663` applies to *every* orbit), then ANY $(Q, S)$ is refuted locally at Orbit 0!

### Route 3: Inductive Decision Tree / Branch-and-Bound Certification

If global/local invariants require case splitting:

- Formalize a inductive type:
  ```lean
  inductive CoverageTree where
    | leaf_farkas (o : Nat) (mask : Nat)
    | leaf_degree_violation (o : Nat)
    | leaf_zero_violation (o : Nat) (k : Nat)
    | split (o : Nat) (var : Nat) (left right : CoverageTree)
  ```
- Define a validator:
  ```lean
  def verifyCoverage (tree : CoverageTree) : Bool := ...
  ```
- Prove the soundness theorem:
  ```lean
  theorem coverage_sound (tree : CoverageTree) (h : verifyCoverage tree = true) :
      ¬ ∃ Q S, QuotientSystem Q S
  ```
- Verify `by decide +kernel` on a compact certified tree.

---

## 7. Ready-to-Use Lean 4 Code Base (Kernel-Compliant)

Below are the exact, working Lean 4 definitions to base your formalization upon. All definitions use fast $O(1)$ pattern-matching for kernel evaluation:

```lean
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace Conway99.SpineCoverage

/-! ### 1. Flat 420-Equation System Structure -/

structure BucketSystem420 where
  Au : Nat → Nat → Nat
  Av : Nat → Nat → Nat
  b  : Nat → Nat

def SatisfiesBucketSystem (sys : BucketSystem420) (u v : Nat → Nat) : Prop :=
  (∀ e, u e + v e ≤ 1) ∧
  (∀ i, i < 420 → (List.range 420).foldl (fun acc e => acc + sys.Au i e * u e + sys.Av i e * v e) 0 = sys.b i)

/-! ### 2. Integer Farkas Duality & Infeasibility Decider -/

def intMax (a b : Int) : Int := if a ≥ b then a else b
def pairCapZ (cu cv : Int) : Int := intMax 0 (intMax cu cv)

def sumRangeI (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sumRangeI n f + f n

def dualCuZ (sys : BucketSystem420) (y : Nat → Int) (e : Nat) : Int :=
  sumRangeI 420 (fun i => y i * (sys.Au i e : Int))

def dualCvZ (sys : BucketSystem420) (y : Nat → Int) (e : Nat) : Int :=
  sumRangeI 420 (fun i => y i * (sys.Av i e : Int))

def totalDualDemandZ (sys : BucketSystem420) (y : Nat → Int) : Int :=
  sumRangeI 420 (fun i => y i * (sys.b i : Int))

def verifyFarkasBool (sys : BucketSystem420) (y : Nat → Int) : Bool :=
  decide (sumRangeI 420 (fun e => pairCapZ (dualCuZ sys y e) (dualCvZ sys y e)) <
          totalDualDemandZ sys y)

/-! ### 3. Canonical Stencil Generators -/

def maskSign10 (mask k : Nat) : Int :=
  if (mask / (2 ^ k)) % 2 == 1 then 1 else -1

def embedOrbitStencil (sys : BucketSystem420) (O mask : Nat) : Nat → Int :=
  fun r =>
    if sys.b r == 0 then -2
    else if 10 * O ≤ r && r < 10 * O + 10 then
      maskSign10 mask (r - 10 * O)
    else 0
```

---

## 8. Expected Output / Deliverable

Please produce a complete, mathematically rigorous Lean 4 module (e.g., `Conway/Z2SpineCoverage.lean`) containing:

1. **The Strategy Chosen:** A clear mathematical explanation of why your chosen route (Global Spectral, Single-Orbit Local, or Certified Decision Tree) achieves coverage.
2. **Formal Lean 4 Proof:**
   - Full definitions without external missing symbols.
   - 0 `sorry`, 0 `sorryAx`.
   - Standard foundations only: `#print axioms` showing exclusively `[propext, Quot.sound]` (or classical `[propext, Classical.choice, Quot.sound]` if classical tactics are needed).
   - Clean separation between mathematical deduction and decidable kernel computation.
3. **The Master Theorem:**
   ```lean
    theorem conway_no_quotient_system :
        ¬ ∃ (Q : Fin 42 → Fin 42 → Nat) (S : Fin 42 → Fin 42 → Int), QuotientSystem Q S
   ```

    accompanied by `#print axioms conway_no_quotient_system`.