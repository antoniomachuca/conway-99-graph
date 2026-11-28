> [!CAUTION]
> **INVALID FOR `h = 10` / SUPERSEDED (audited 2026-11-29).**
> **The claim below that no $\sigma$-odd $(-4)$-eigenfunction of support $20$ ($h = 10$) exists is false as a consequence of these CNFs according to the current state of the repository.**
> These 16 CNFs assume $W = -B$ with $B$ **3-regular** on 10 vertices (row sum $-3$ on all 10 active orbits, i.e., $k_e = 10$ internal edges in $N(a)$). Since $N(a)$ contains only **7** orbits ($k_e \le 7$), $k_e = 10$ is vacuous; the real $h = 10$ configurations ($k_e \in \{0, 2, 4, 6\}$, far-orbit row sums $-4$, and potential $+1$ entries in $W$) are **not** covered. The DRAT traces are **PROVED (CNF scope only)** for those 16 files and do **not** establish `h = 10` exclusion or `hZ2`. Retained as a historical record only.

---

# Forensic Audit Report: Z2 Involution Symmetry Breaking (h=10) SAT/DRAT Verification

- **Execution Timestamp**: 2026-10-15T11:49:21Z
- **Execution Environment**: Local host (Darwin arm64)
- **Total Dispatch Time**: 83.79 seconds
- **Operational State**: **INVALID FOR `h = 10` (PROVED at CNF scope only for 16 vacuous $k_e = 10$ instances)** *(historical file originally claimed `PROVED`)*

## 1. Instance Audit Summary

| Class / File | Status | Conflicts | Solve Time (s) | DRAT Proof Size | drat-trim Result | Audit State |
|---|:---:|:---:|:---:|:---:|:---:|:---:|
| `conway_z2_h10_class10_class10_2tri_c.cnf` | **UNSATISFIABLE** (code 20) | 0 | 6.838s | 182.8 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class11_class11_2tri_d.cnf` | **UNSATISFIABLE** (code 20) | 0 | 6.886s | 178.5 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class12_class12_3tri_a.cnf` | **UNSATISFIABLE** (code 20) | 1 | 6.892s | 185.9 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class13_class13_3tri_b.cnf` | **UNSATISFIABLE** (code 20) | 0 | 6.909s | 125.1 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class14_class14_4tri_a.cnf` | **UNSATISFIABLE** (code 20) | 0 | 6.978s | 165.9 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class15_class15_4tri_b.cnf` | **UNSATISFIABLE** (code 20) | 0 | 6.726s | 77.7 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class16_class16_disconnected_k4_prism3.cnf` | **UNSATISFIABLE** (code 20) | 0 | 7.117s | 49.1 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class1_class1_bipartite_prism5.cnf` | **UNSATISFIABLE** (code 20) | 1100 | 14.271s | 2015.4 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class2_class2_girth4_a.cnf` | **UNSATISFIABLE** (code 20) | 1072 | 46.869s | 2025.6 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class3_class3_girth4_b.cnf` | **UNSATISFIABLE** (code 20) | 1072 | 40.636s | 1970.7 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class4_class4_girth4_c.cnf` | **UNSATISFIABLE** (code 20) | 1073 | 39.568s | 1968.6 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class5_class5_petersen.cnf` | **UNSATISFIABLE** (code 20) | 1060 | 46.207s | 2032.3 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class6_class6_1tri_a.cnf` | **UNSATISFIABLE** (code 20) | 1 | 16.198s | 162.6 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class7_class7_1tri_b.cnf` | **UNSATISFIABLE** (code 20) | 0 | 15.976s | 189.0 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class8_class8_2tri_a.cnf` | **UNSATISFIABLE** (code 20) | 0 | 15.606s | 179.0 KB | **VERIFIED** (code 0) | **PROVED** |
| `conway_z2_h10_class9_class9_2tri_b.cnf` | **UNSATISFIABLE** (code 20) | 0 | 13.047s | 182.8 KB | **VERIFIED** (code 0) | **PROVED** |

## 2. Cryptographic Checksum Registry

| File Name | SHA-256 Checksum |
|---|---|
| `conway_z2_h10_class10_class10_2tri_c.cnf` | `3a36a96573210da3a34c197de12c2139c34d9caeb166c2872f8183fa96eaa524` |
| `conway_z2_h10_class10_class10_2tri_c.drat` | `a52b5352866238e987f49c1efcf8ca2c8cbfc749bad54e8f4d227b01ca177289` |
| `conway_z2_h10_class11_class11_2tri_d.cnf` | `ab6b06b9cab32c053a38c2d22dc4c544f7bc5800a8a18705cd134cf4fde021fe` |
| `conway_z2_h10_class11_class11_2tri_d.drat` | `e1b7f9b7c0f4781cd5e67ec40799d80040687ec7e117b330bd4542aeee2ddd27` |
| `conway_z2_h10_class12_class12_3tri_a.cnf` | `117f98b75b302d6625900e0389f7ace7823471a7909114b37f9453c1684eabb3` |
| `conway_z2_h10_class12_class12_3tri_a.drat` | `70c57ef016a556bc14edf4bad5f94d7ef4f60c01e3c7576dff26c83beeb6025a` |
| `conway_z2_h10_class13_class13_3tri_b.cnf` | `1dbebee3cecd68490b40655bfb5794b1cb0499057a15e68248a82c377ce467fd` |
| `conway_z2_h10_class13_class13_3tri_b.drat` | `291509e280a2f9cdf72e97401ec5ebf588cf21ce9c99fd8d8738d319d5cbf56b` |
| `conway_z2_h10_class14_class14_4tri_a.cnf` | `40a5a0242d85cb1d985fba8f86c6384a50dc3ff995ab395e535d8c178593fc27` |
| `conway_z2_h10_class14_class14_4tri_a.drat` | `b51a43d84d768bcd4038d954199739421f668deff10a51651a9b67176e5a3f54` |
| `conway_z2_h10_class15_class15_4tri_b.cnf` | `f5c3a39c5e5bdd199bcdbdf7b94d8aadcd9a0f71df41c6732eb70f53375ab592` |
| `conway_z2_h10_class15_class15_4tri_b.drat` | `2da58feb96f0c7bb56000023e0eb20f1ab528f106797b37c5647c8e3d739ccc5` |
| `conway_z2_h10_class16_class16_disconnected_k4_prism3.cnf` | `81981dd86b9d6556616366f7cda325592195b5a8850b6d3bc7778c35bd26104f` |
| `conway_z2_h10_class16_class16_disconnected_k4_prism3.drat` | `f0504a1ef3f3188d96e3c5f65006ba672e88c7449ebfea2c30c074ddb9c488be` |
| `conway_z2_h10_class1_class1_bipartite_prism5.cnf` | `aec892bec21cc2789dc9877e3eacad97ff46f30c291bc7339aa9928789bb27fd` |
| `conway_z2_h10_class1_class1_bipartite_prism5.drat` | `109b243c0e93fac5231639c9d3d9469c5ff67d7c2c81f7ba4f8269b719b27262` |
| `conway_z2_h10_class2_class2_girth4_a.cnf` | `503d76709015a810f6fdbc9c1100d85c1eae85864e32fb948f363c86d8044ec3` |
| `conway_z2_h10_class2_class2_girth4_a.drat` | `9d160e194cee54b2b3cd40d13d54a54cc05423d12e3409a60ed09d5de7b1bedc` |
| `conway_z2_h10_class3_class3_girth4_b.cnf` | `bd515d607525f664c661c0ef99b648b2ae2ee739afa32cbb95252222267102fa` |
| `conway_z2_h10_class3_class3_girth4_b.drat` | `e16fd44127de174793cf45116bebaef32c11d87c1a31c2b3a12bb86b922cdcf6` |
| `conway_z2_h10_class4_class4_girth4_c.cnf` | `6941b90717261d5868009fb1fd988bca8d1e20639aa813520a6956ab1632f4eb` |
| `conway_z2_h10_class4_class4_girth4_c.drat` | `6aad9e04c24693344ed6051c0a7ddf3e2e68b3698a14ac36a35e14e729024e87` |
| `conway_z2_h10_class5_class5_petersen.cnf` | `100b5f1cfb3a4895963fcf29ad4bf7e3e3b85d68bd26ea8cd8694d9229c806b0` |
| `conway_z2_h10_class5_class5_petersen.drat` | `603da9116d900935cdae77424670116ea4bf9d3dfc4a61588206a78acafc697c` |
| `conway_z2_h10_class6_class6_1tri_a.cnf` | `0739939dd8a838a901387fb0d4194643ae7baffc641633a019aaacac89ebfd11` |
| `conway_z2_h10_class6_class6_1tri_a.drat` | `363c35d19bb32ff19972a2c28564de2408c9aa1a17acd8f680213b34a354a39e` |
| `conway_z2_h10_class7_class7_1tri_b.cnf` | `c3bee14d1b0f8f12afa15fa4f7badcecad06dc580d185f285ba2fd13f9a5339f` |
| `conway_z2_h10_class7_class7_1tri_b.drat` | `896671100cb430d6254d0dfbe59a5869e8510e51fe80a344b992a397377e97c3` |
| `conway_z2_h10_class8_class8_2tri_a.cnf` | `2b214f087167d1112796fe723af5961c08f8075b8bb384404be92c4f42af057c` |
| `conway_z2_h10_class8_class8_2tri_a.drat` | `f5b9767c033f559b949e4ea1258334f7700bb591d995a49abdbebfc3e94b555c` |
| `conway_z2_h10_class9_class9_2tri_b.cnf` | `13be7d4b9d78139f489131a830bdeab171cb30c86fa97974632d3afeac6b7f6c` |
| `conway_z2_h10_class9_class9_2tri_b.drat` | `9bc8258280a3ed16f193d01ff1af4ffa67b8f28cceda6342f7a9b3b6e47cb30e` |

## 3. Epistemological Conclusion

This section gives the audit conclusion.
Let graph Gamma have parameters srg(99, 14, 1, 2).
Let permutation sigma be an involution that fixes one vertex.
Let phi be a sigma-odd eigenfunction with eigenvalue -4 and support size 20.
The active orbits define a signed matrix W in {0, +/-1}^(10x10) with row sums -3.
By inclusion-exclusion, matrix W has zero positive entries under lambda <= 1 and mu <= 2.
This gives W = -B for a 3-regular graph B on 10 vertices.
Under the condition mu <= 2, exactly 16 canonical classes exist (15 connected and 1 disconnected).
CaDiCaL solved all 16 formulas to UNSATISFIABLE.
The drat-trim checker certified all 16 proof traces with status VERIFIED.
No sigma-odd eigenfunction of eigenvalue -4 with support 20 exists.
