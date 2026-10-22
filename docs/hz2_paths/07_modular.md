# Path 7. Theta series of the rank-22 frame

Date: 2026-10-21. Branch `feat/hz2-cube-and-conquer`.

The calculation below is an evaluation of a published dimension formula and of one generalized Bernoulli number. It is not a Lean theorem and not a SAT certificate. Status of the calculation: **EXPLORED**. Status of hZ2: **PENDING**.

## Scope

hZ2 is `NoInvolutionOneFixed`. `noTwin` removed case 2. The open remainder is cases 1 and 0: `Z2_c1_s{3,4,24,25,26,44,60}` and `Z2_c0_s{2,6,45,46,72}`. `quotient_forward` gives a `QuotientSystem` from a residual. `noInvolution_of_noQuotient` says that no `QuotientSystem` implies hZ2. Neither statement is a refutation.

The lattice in this note is the rank-22 frame named in the order-2 hand chain: rank 22, determinant `7^k`, at least 84 vectors of norm 3, dual minimum at least `8/7`. `Conway/Z2Quotient.lean` does not construct this lattice. The note tests one question. If its theta series lies in a space of modular forms of weight 11 and level 7, can the dimension of that space, or a Siegel-Weil coefficient, force the coefficient of `q^3` below 84?

The answer is no. The direction does not close hZ2.

## The space

Rank 22 gives weight `22/2 = 11`. Odd weight forces an odd Dirichlet character. For level 7 the odd primitive character is the Legendre symbol `χ(n) = (n/7)`, equal to the Kronecker symbol `(-7/n)`. This is the character of a quadratic form whose discriminant is `-7` times a square, so the 7-valuation of the determinant has to be odd. An even valuation does not have conductor 7.

Normalization used here: `θ = Σ_v q^{Q(v)}` with `q = e^{2π i τ}`, and a vector of norm 3 contributes to the coefficient `a_3`. The same coefficient is the one the dimension bound acts on if the series is a form on `Γ_0(7)`.

Write `M_11` and `S_11` for the spaces of modular forms and cusp forms of weight 11, level 7, and character `χ`.

## Dimension

The formula is the one stated by Cohen and Oesterlé and proved for integral weight by Quer, Dimensions of spaces of modular forms for `Γ_H(N)`, Acta Arithmetica 145 (2010), pages 373 to 395. Stein records the same formula in *Modular Forms: A Computational Approach*, section on forms with character, and prints a table of cusp-form dimensions at `https://www.wstein.org/Tables/dimensions-all.html`.

For `N = 7` and this primitive character the inputs are:

- index `μ_0(7) = 8`;
- conductor `c = 7`, so `λ(7, 7, 1) = 2`;
- `A_4(7)` is empty, since `(-1/7) = -1`, and `γ_4(11) = 0` anyway;
- `A_3(7) = {2, 4}`, `χ(2) = χ(4) = 1`, and the sum of `χ` over `A_3` is 2;
- `11 ≡ 2 (mod 3)`, so `γ_3(11) = -1/3`.

The Cohen-Oesterlé difference `dim S_k - dim M_{2-k}` at `k = 11` is

```text
(11 - 1)/12 · 8 − (1/2) · 2 + (−1/3) · 2
  = 20/3 − 1 − 2/3
  = 5.
```

For `k > 2` one has `dim M_{2-k} = 0`, so `dim S_11 = 5`.

The same identity at weight `2 - 11 = -9` gives the full space. Here `γ_3(-9) = 1/3` and `γ_4(-9) = 0`, and

```text
dim M_11 = −( (−9 − 1)/12 · 8 − 1 + (1/3) · 2 ) = −(−7) = 7.
```

Hence `dim E_11 = dim M_11 - dim S_11 = 2`.

The same evaluation reproduces Stein's table for this character, the character of order 2 in the `N = 7` block, label `(3)`, degree list `[2]`:

| weight | 3 | 5 | 7 | 9 | 11 |
|---|---|---|---|---|---|
| `dim S_k` from the formula | 1 | 1 | 3 | 5 | 5 |
| coefficient of `t^k` in Stein's table | 1 | 1 | 3 | 5 | 5 |

The weight-11 line of that table is the check on `dim S_11`. The values `dim M_11 = 7` and `dim E_11 = 2` are the same formula applied one step further, which is how Stein passes from cusp forms to the full space.

## What one coefficient can do

Sturm's bound for this space is `k μ_0(N) / 12 = 11 · 8 / 12 = 22/3`. A form is determined by `a_0, …, a_7`. Those eight numbers satisfy one linear relation, because the space is 7-dimensional.

A theta series has `a_0 = 1` and `a_n ≥ 0`. The frame adds one further inequality, `a_3 ≥ 84`. Pairs of norm-3 vectors with an integral inner product `m` produce vectors of norm `6 + 2m`, or of norm `3 + m` if the series is indexed by half the squared length. Either reading gives a lower bound on one further coefficient for each value of `m`. Cauchy's inequality limits `m` to a short list. The frame therefore supplies a handful of lower bounds, not 84 independent conditions on the form.

A lower bound on one coordinate of a 7-dimensional space does not empty the space. The count 84 is larger than the dimension, and that comparison does not help: all 84 vectors are counted by the single number `a_3`.

## Siegel-Weil

The Siegel-Weil formula equates the mass-weighted average of the theta series in one genus with one Eisenstein series. Here the Eisenstein subspace is 2-dimensional. The condition `a_0 = 1` cuts it to an affine line. Local densities pick a point on that line, and the point depends on the genus.

Determinant `7^k` does not fix the genus. The exponent `k`, the Jordan form at 7, and the 2-adic parity are still free in the description of the frame. There is no single Siegel-Weil number to compare with 84.

For the standard Eisenstein series of this character the constant term and the coefficient of `q^3` can be written down. With `B_1 = -1/2`,

```text
B_{11,χ} = 7^{10} Σ_{a=1}^{6} χ(a) B_{11}(a/7) = 99070928.
```

The check on the same recurrence is `B_{1,χ} = -1`, so `L(0, χ) = 1`, which is the value for discriminant `-7`. The constant term of the un-normalized series is `-B_{11,χ}/(2 · 11) = -4503224`. The divisor sum `Σ_{d|3} χ(d) d^{10}` equals `1 - 3^{10} = -59048`. Dividing gives

```text
a_3 = 59048 / 4503224 = 671/51173.
```

The fraction is about `0.013`. For the genus whose Eisenstein series is this one, the mass-weighted average number of representations of 3 is less than 1. That average is not an upper bound on a single class. A class with `a_3 ≥ 84` is compatible with average `671/51173` as soon as the rest of the genus carries the mass, or the class has a large automorphism group. Both are allowed when the class number is unknown.

The cusp space is the room for that deviation. It has dimension 5. Deligne's bound on a normalized newform of weight 11 gives `|a_3| ≤ 2 · 3^5 = 486` when `a_1 = 1`. A theta series is not a normalized newform, and a linear combination of five of them is not capped at 486. The bound does not push `a_3` under 84.

The standard series itself has negative coefficient of `q^1` after normalizing the constant term to 1, since that coefficient is `1/(-4503224)`. It is not a theta series. Cancelling the negative coefficients is another job for the cusp space, not a contradiction.

## If the level is larger than 7

Level 7 is the smallest level in the statement of the problem, and it is the case most favourable to an exclusion. If the lattice is odd, the level of `Σ q^{Q(v)}` is divisible by 4. For level 28 and the same character `χ` of conductor 7, the inputs are `μ_0(28) = 48` and `λ(2) λ(7) = 3 · 2 = 6`, with `A_3(28)` empty. The same formula gives

```text
dim S_11(Γ_0(28), χ) = 37,    dim M_11(Γ_0(28), χ) = 43,    dim E_11 = 6.
```

A larger space makes the inequality `a_3 ≥ 84` weaker. An even 7-valuation, whose character has conductor divisible by 4 rather than equal to 7, is a different space and is not smaller than the level-7 space in a way that would restore an exclusion. The level-7 calculation is the one that had a chance, and it fails.

## What was not rerun

The quotient note already records four failed attacks: spectra and multiplicities, the mod-7 rank bound, the unforced mate, and the partner-type trace identities. The 2-adic genus, the 7-adic genus, oddity, frame traces, and the Q-only probe for an element of order 3 were left as they stand. Paley(9) and BvLS(243) are all-twin. They were not used to screen this test. The character `χ` uses the prime 7 from the eigenvalue gap `r - s = 7` of `srg(99, 14, 1, 2)`, so the test does use `k = 14`. It still does not exclude the frame.

## Result

`M_11(Γ_0(7), (·/7))` has dimension 7, with cusp subspace of dimension 5 and Eisenstein subspace of dimension 2. The Sturm bound is `22/3`. The frame contributes the inequality `a_3 ≥ 84` and, through the inner products, lower bounds on a few further coefficients. Siegel-Weil supplies an average only after the genus is fixed, and `det = 7^k` does not fix it. On the standard Eisenstein series the average of `a_3` is `671/51173`, which does not upper-bound one class once a 5-dimensional cusp space is present.

The coefficient bound does not rule the lattice out. No derivation of `NoInvolutionOneFixed`, and no derivation of the nonexistence of a `QuotientSystem`, is claimed from `Conway/Z2Quotient.lean`.

hZ2: **PENDING**.

## Decision (2026-10-22): not pursued

This path is closed. Reasons:

- The space is too large for one coefficient bound. M_11(Γ_0(7), (·/7)) has dimension 7 (cusp part 5, Eisenstein part 2). The frame contributes a₃ ≥ 84 and a few further lower bounds, which cannot empty a 7-dimensional space. At level 28, needed if the lattice is odd, the space has dimension 43, which is weaker still.
- Siegel–Weil gives only a genus average, and det = 7^k does not fix the genus. The average a₃ = 671/51173 on the standard Eisenstein series does not bound a single class while a 5-dimensional cusp space is present.
- Even a positive result here would need the rank-22 frame of the order-2 hand chain, which is not constructed in Lean, and modular-form coefficient theory that Mathlib does not provide. The route would not lead to a kernel-checked statement in a reasonable time.

Reopen only with a genus fixed by an independent argument (exponent k, Jordan form at 7, 2-adic parity), together with an explicit class-number or mass computation for it.
