# Behbahani–Lam (2011): Prior Results and Attribution

## Bibliographic record

- **Authors:** Majid Behbahani and Clement W. H. Lam.
- **Title:** *Strongly regular graphs with non-trivial automorphisms*.
- **Journal:** *Discrete Mathematics* **311**(2–3), 132–144 (2011).
- **DOI:** [10.1016/j.disc.2010.10.005](https://doi.org/10.1016/j.disc.2010.10.005).
- **Local PDF artifact:** [`references/paper_behbahani_lam_2011.pdf`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/references/paper_behbahani_lam_2011.pdf).
- **Antecedent Thesis:** Majid Behbahani, *On Strongly Regular Graphs*, Ph.D. dissertation, Concordia University, Montreal, 2009 ([`references/thesis_behbahani_lam_2009.pdf`](file:///Users/antoniomachuca/Documents/Conway's%2099-Graph%20Problem/references/thesis_behbahani_lam_2009.pdf)).

---

## Key Results for Conway's 99-Graph ($\operatorname{srg}(99, 14, 1, 2)$)

1. **Restriction of Prime Divisors:**
   - Any prime $p$ dividing $|\operatorname{Aut}(G)|$ must belong to $\{2, 3\}$.
   - In particular, automorphisms of order 7 ($\mathbb{Z}_7$) are strictly excluded.
   - *Note in repository:* This order-7 exclusion has been formalized and kernel-certified in Lean 4 without external SAT solvers (`Conway.Z7FinalClosure`, `Matrix99.conway_no_z7_automorphism_kernel`, axioms `[propext, Quot.sound]`).

2. **Fixed Points of Order-3 Automorphisms:**
   - An automorphism of order 3 must act without fixed points (fixed-point-free, $f = 0$).
   - (Behbahani thesis 2009, Theorem 4.14; Behbahani–Lam 2011).
   - In the 2009/2011 computational search for orbit matrices of the fixed-point-free order-3 case, the search space did not terminate (marked with `?` in Table 21 of the 2009 thesis).

3. **Methodology:**
   - Systematic formulation of orbit matrices and algebraic constraints for strongly regular graphs under cyclic automorphism groups of prime order.
