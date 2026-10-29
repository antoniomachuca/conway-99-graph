/-
# K-type residual CNFs and the bridge to hZ2

Track B, stage 1 (docs/hz2_paths/30_ktype_cnf.md).  `cnfZ2K r` (r < 29) is

  baseNP ++ cutAll ++ kUnits (repTab[r]),

where `baseNP` is `Cnf.cnfZ2 n` without its two partner units (so no partner normal form is
assumed), `cutAll` holds the proved cuts (Conway/Z2CnfCuts.lean, Conway/Z2CnfCuts2.lean), and
`kUnits g` fixes the 21 kind-2 bits to g: for a set bit c the units `[ka c]`, `[kb c]`
(`Cuts.k2_iff`), for a clear bit the binary clause `[-ka c, -kb c]`.

`noInvolution_of_ktype_cnfs`: refutations of the 29 CNFs give hZ2.  Every flip84-invariant
Conway residual X has a K-vector of maximum degree ≤ 2, so it is a leaf of the pruned walk
below one of the 292 prefixes (`kvec_mem`, from Theorem P′); the 292 chunk checks of
Conway/Z2KTypeChunks/ give transpositions carrying it to some `repTab[r]` (`kvec_good`), and the relabelled residual (`relabel_seq`) satisfies `cnfZ2K r`.
The bridge is an implication only: none of the 29 CNFs `cnfZ2K r` has been refuted.
-/
import Conway.Z2CnfCuts2
import Conway.Z2KTypeDefs
import Conway.Z2KTypeChunks.C00
import Conway.Z2KTypeChunks.C01
import Conway.Z2KTypeChunks.C02
import Conway.Z2KTypeChunks.C03
import Conway.Z2KTypeChunks.C04
import Conway.Z2KTypeChunks.C05
import Conway.Z2KTypeChunks.C06
import Conway.Z2KTypeChunks.C07
import Conway.Z2KTypeChunks.C08
import Conway.Z2KTypeChunks.C09
import Conway.Z2KTypeChunks.C10
import Conway.Z2KTypeChunks.C11
import Conway.Z2KTypeChunks.C12
import Conway.Z2KTypeChunks.C13
import Conway.Z2KTypeChunks.C14
import Conway.Z2KTypeChunks.C15
import Conway.Z2KTypeChunks.C16
import Conway.Z2KTypeChunks.C17
import Conway.Z2KTypeChunks.C18
import Conway.Z2KTypeChunks.C19
import Conway.Z2KTypeChunks.C20
import Conway.Z2KTypeChunks.C21

namespace Matrix99
open ConwayOrbit

namespace Z2Block
namespace KType
open Z2Quotient Z2NoTwin Z2TwoTwin Z2Q0Deg3 ConwayCNF Cuts Cuts2

variable {X : Matrix 84 84}

/-! ## The base CNF without the partner units -/

/-- The unit clauses of `Cnf.unitClauses n` before the two partner units. -/
def unitNP : CNF :=
  ((List.finRange 84).map fun y => [-Cnf.xl y y]) ++
  ((List.finRange 84).map fun y => [-Cnf.xl y (flip84 y)])

/-- `Cnf.cnfZ2 n` without the partner units `[xl cy0 n]`, `[xl cy0 (flip84 n)]`. -/
def baseNP : CNF :=
  Cnf.andClauses ++ Cnf.flipClauses ++ unitNP ++
    (allocSpecs Cnf.specs Cnf.baseVars).flatMap fun sp => eqEncode sp.base sp.lits sp.b

/-- The variable count of `Cnf.cnfZ2 n` (independent of n). -/
def nvarsK : Nat := (Cnf.cnfZ2 cy0).1

/-- Every flip84-invariant Conway residual satisfies `baseNP`.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem baseNP_eval (hC : FlipConway X) : evalCNF (tau X) baseNP = true := by
  obtain ⟨z, _, h1, _, h3, _, _⟩ := partner hC.1 hC.2 cy0
  have h := Cnf.cnfZ2_eval z X hC ⟨h1, h3⟩
  unfold Cnf.cnfZ2 Cnf.unitClauses at h
  show evalCNF (extAll (Cnf.baseAssign X) (allocSpecs Cnf.specs Cnf.baseVars)) baseNP = true
  unfold baseNP unitNP
  simp only [evalCNF_append, Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

/-! ## Kind-2 units -/

def kUnit (g : List Bool) (c : Fin 21) : CNF :=
  bif nth g c.val then [[ka c], [kb c]] else [[-ka c, -kb c]]

/-- The kind-2 bits of the K-vector g as clauses. -/
def kUnits (g : List Bool) : CNF := (List.finRange 21).flatMap (kUnit g)

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kUnits_eval (hC : FlipConway X) : evalCNF (tau X) (kUnits (kvec X)) = true := by
  unfold kUnits
  rw [evalCNF_flatMap, List.all_eq_true]
  intro c _
  unfold kUnit
  rw [nth_kvec c]
  cases hk : decide (K2 X c) with
  | true =>
    have h := (k2_iff hC c).mp (of_decide_eq_true hk)
    show evalCNF (tau X) [[ka c], [kb c]] = true
    unfold evalCNF
    rw [List.all_cons, List.all_cons, List.all_nil, evalClause_single, evalClause_single]
    unfold ka kb
    rw [lit_pos hC _ _ h.1, lit_pos hC _ _ h.2]
    rfl
  | false =>
    show evalCNF (tau X) [[-ka c, -kb c]] = true
    unfold evalCNF
    rw [List.all_cons, List.all_nil, Bool.and_true]
    exact clause_of_notK2 hC c [] (of_decide_eq_false hk)

/-! ## The 29 K-type CNFs -/

/-- The residual CNF of K-type r. -/
def cnfZ2K (r : Nat) : Nat × CNF := (nvarsK, baseNP ++ cutAll ++ kUnits (repTab.getD r []))

/-- PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem cnfZ2K_sound {Y : Matrix 84 84} (hC : FlipConway Y) {r : Nat}
    (e : kvec Y = repTab.getD r []) : Satisfiable (cnfZ2K r).2 := by
  refine ⟨tau Y, ?_⟩
  show evalCNF (tau Y) (baseNP ++ cutAll ++ kUnits (repTab.getD r [])) = true
  rw [evalCNF_append, evalCNF_append, baseNP_eval hC, cutAll_eval hC, ← e, kUnits_eval hC]
  rfl

/-! ## Assembling the chunks -/

def AllP (Pr : List Bool → Prop) : List (List Bool) → Prop
  | [] => True
  | a :: l => Pr a ∧ AllP Pr l

/-- PROVED (choice-free), no axioms. -/
theorem allP_mem (Pr : List Bool → Prop) : ∀ l : List (List Bool), AllP Pr l → ∀ p ∈ l, Pr p
  | [], _, _, hp => nomatch hp
  | _ :: l, h, p, hp => by
    cases hp with
    | head => exact h.1
    | tail _ hp => exact allP_mem Pr l h.2 p hp

def ChunkP (rp : List Bool) : Prop := ∀ g ∈ walkG List.reverse 10 rp, LeafGood g

set_option maxRecDepth 8192 in
/-- Every chunk prefix is covered by its witness table.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem chunks_all : AllP ChunkP prefixesR :=
  And.intro (allW_sound _ _ chunkS000) <|
  And.intro (allW_sound _ _ chunkS001) <|
  And.intro (allW_sound _ _ chunkS002) <|
  And.intro (allW_sound _ _ chunkS003) <|
  And.intro (allW_sound _ _ chunkS004) <|
  And.intro (allW_sound _ _ chunkS005) <|
  And.intro (allW_sound _ _ chunkS006) <|
  And.intro (allW_sound _ _ chunkS007) <|
  And.intro (allW_sound _ _ chunkS008) <|
  And.intro (allW_sound _ _ chunkS009) <|
  And.intro (allW_sound _ _ chunkS010) <|
  And.intro (allW_sound _ _ chunkS011) <|
  And.intro (allW_sound _ _ chunkS012) <|
  And.intro (allW_sound _ _ chunkS013) <|
  And.intro (allW_sound _ _ chunkS014) <|
  And.intro (allW_sound _ _ chunkS015) <|
  And.intro (allW_sound _ _ chunkS016) <|
  And.intro (allW_sound _ _ chunkS017) <|
  And.intro (allW_sound _ _ chunkS018) <|
  And.intro (allW_sound _ _ chunkS019) <|
  And.intro (allW_sound _ _ chunkS020) <|
  And.intro (allW_sound _ _ chunkS021) <|
  And.intro (allW_sound _ _ chunkS022) <|
  And.intro (allW_sound _ _ chunkS023) <|
  And.intro (allW_sound _ _ chunkS024) <|
  And.intro (allW_sound _ _ chunkS025) <|
  And.intro (allW_sound _ _ chunkS026) <|
  And.intro (allW_sound _ _ chunkS027) <|
  And.intro (allW_sound _ _ chunkS028) <|
  And.intro (allW_sound _ _ chunkS029) <|
  And.intro (allW_sound _ _ chunkS030) <|
  And.intro (allW_sound _ _ chunkS031) <|
  And.intro (allW_sound _ _ chunkS032) <|
  And.intro (allW_sound _ _ chunkS033) <|
  And.intro (allW_sound _ _ chunkS034) <|
  And.intro (allW_sound _ _ chunkS035) <|
  And.intro (allW_sound _ _ chunkS036) <|
  And.intro (allW_sound _ _ chunkS037) <|
  And.intro (allW_sound _ _ chunkS038) <|
  And.intro (allW_sound _ _ chunkS039) <|
  And.intro (allW_sound _ _ chunkS040) <|
  And.intro (allW_sound _ _ chunkS041) <|
  And.intro (allW_sound _ _ chunkS042) <|
  And.intro (allW_sound _ _ chunkS043) <|
  And.intro (allW_sound _ _ chunkS044) <|
  And.intro (allW_sound _ _ chunkS045) <|
  And.intro (allW_sound _ _ chunkS046) <|
  And.intro (allW_sound _ _ chunkS047) <|
  And.intro (allW_sound _ _ chunkS048) <|
  And.intro (allW_sound _ _ chunkS049) <|
  And.intro (allW_sound _ _ chunkS050) <|
  And.intro (allW_sound _ _ chunkS051) <|
  And.intro (allW_sound _ _ chunkS052) <|
  And.intro (allW_sound _ _ chunkS053) <|
  And.intro (allW_sound _ _ chunkS054) <|
  And.intro (allW_sound _ _ chunkS055) <|
  And.intro (allW_sound _ _ chunkS056) <|
  And.intro (allW_sound _ _ chunkS057) <|
  And.intro (allW_sound _ _ chunkS058) <|
  And.intro (allW_sound _ _ chunkS059) <|
  And.intro (allW_sound _ _ chunkS060) <|
  And.intro (allW_sound _ _ chunkS061) <|
  And.intro (allW_sound _ _ chunkS062) <|
  And.intro (allW_sound _ _ chunkS063) <|
  And.intro (allW_sound _ _ chunkS064) <|
  And.intro (allW_sound _ _ chunkS065) <|
  And.intro (allW_sound _ _ chunkS066) <|
  And.intro (allW_sound _ _ chunkS067) <|
  And.intro (allW_sound _ _ chunkS068) <|
  And.intro (allW_sound _ _ chunkS069) <|
  And.intro (allW_sound _ _ chunkS070) <|
  And.intro (allW_sound _ _ chunkS071) <|
  And.intro (allW_sound _ _ chunkS072) <|
  And.intro (allW_sound _ _ chunkS073) <|
  And.intro (allW_sound _ _ chunkS074) <|
  And.intro (allW_sound _ _ chunkS075) <|
  And.intro (allW_sound _ _ chunkS076) <|
  And.intro (allW_sound _ _ chunkS077) <|
  And.intro (allW_sound _ _ chunkS078) <|
  And.intro (allW_sound _ _ chunkS079) <|
  And.intro (allW_sound _ _ chunkS080) <|
  And.intro (allW_sound _ _ chunkS081) <|
  And.intro (allW_sound _ _ chunkS082) <|
  And.intro (allW_sound _ _ chunkS083) <|
  And.intro (allW_sound _ _ chunkS084) <|
  And.intro (allW_sound _ _ chunkS085) <|
  And.intro (allW_sound _ _ chunkS086) <|
  And.intro (allW_sound _ _ chunkS087) <|
  And.intro (allW_sound _ _ chunkS088) <|
  And.intro (allW_sound _ _ chunkS089) <|
  And.intro (allW_sound _ _ chunkS090) <|
  And.intro (allW_sound _ _ chunkS091) <|
  And.intro (allW_sound _ _ chunkS092) <|
  And.intro (allW_sound _ _ chunkS093) <|
  And.intro (allW_sound _ _ chunkS094) <|
  And.intro (allW_sound _ _ chunkS095) <|
  And.intro (allW_sound _ _ chunkS096) <|
  And.intro (allW_sound _ _ chunkS097) <|
  And.intro (allW_sound _ _ chunkS098) <|
  And.intro (allW_sound _ _ chunkS099) <|
  And.intro (allW_sound _ _ chunkS100) <|
  And.intro (allW_sound _ _ chunkS101) <|
  And.intro (allW_sound _ _ chunkS102) <|
  And.intro (allW_sound _ _ chunkS103) <|
  And.intro (allW_sound _ _ chunkS104) <|
  And.intro (allW_sound _ _ chunkS105) <|
  And.intro (allW_sound _ _ chunkS106) <|
  And.intro (allW_sound _ _ chunkS107) <|
  And.intro (allW_sound _ _ chunkS108) <|
  And.intro (allW_sound _ _ chunkS109) <|
  And.intro (allW_sound _ _ chunkS110) <|
  And.intro (allW_sound _ _ chunkS111) <|
  And.intro (allW_sound _ _ chunkS112) <|
  And.intro (allW_sound _ _ chunkS113) <|
  And.intro (allW_sound _ _ chunkS114) <|
  And.intro (allW_sound _ _ chunkS115) <|
  And.intro (allW_sound _ _ chunkS116) <|
  And.intro (allW_sound _ _ chunkS117) <|
  And.intro (allW_sound _ _ chunkS118) <|
  And.intro (allW_sound _ _ chunkS119) <|
  And.intro (allW_sound _ _ chunkS120) <|
  And.intro (allW_sound _ _ chunkS121) <|
  And.intro (allW_sound _ _ chunkS122) <|
  And.intro (allW_sound _ _ chunkS123) <|
  And.intro (allW_sound _ _ chunkS124) <|
  And.intro (allW_sound _ _ chunkS125) <|
  And.intro (allW_sound _ _ chunkS126) <|
  And.intro (allW_sound _ _ chunkS127) <|
  And.intro (allW_sound _ _ chunkS128) <|
  And.intro (allW_sound _ _ chunkS129) <|
  And.intro (allW_sound _ _ chunkS130) <|
  And.intro (allW_sound _ _ chunkS131) <|
  And.intro (allW_sound _ _ chunkS132) <|
  And.intro (allW_sound _ _ chunkS133) <|
  And.intro (allW_sound _ _ chunkS134) <|
  And.intro (allW_sound _ _ chunkS135) <|
  And.intro (allW_sound _ _ chunkS136) <|
  And.intro (allW_sound _ _ chunkS137) <|
  And.intro (allW_sound _ _ chunkS138) <|
  And.intro (allW_sound _ _ chunkS139) <|
  And.intro (allW_sound _ _ chunkS140) <|
  And.intro (allW_sound _ _ chunkS141) <|
  And.intro (allW_sound _ _ chunkS142) <|
  And.intro (allW_sound _ _ chunkS143) <|
  And.intro (allW_sound _ _ chunkS144) <|
  And.intro (allW_sound _ _ chunkS145) <|
  And.intro (allW_sound _ _ chunkS146) <|
  And.intro (allW_sound _ _ chunkS147) <|
  And.intro (allW_sound _ _ chunkS148) <|
  And.intro (allW_sound _ _ chunkS149) <|
  And.intro (allW_sound _ _ chunkS150) <|
  And.intro (allW_sound _ _ chunkS151) <|
  And.intro (allW_sound _ _ chunkS152) <|
  And.intro (allW_sound _ _ chunkS153) <|
  And.intro (allW_sound _ _ chunkS154) <|
  And.intro (allW_sound _ _ chunkS155) <|
  And.intro (allW_sound _ _ chunkS156) <|
  And.intro (allW_sound _ _ chunkS157) <|
  And.intro (allW_sound _ _ chunkS158) <|
  And.intro (allW_sound _ _ chunkS159) <|
  And.intro (allW_sound _ _ chunkS160) <|
  And.intro (allW_sound _ _ chunkS161) <|
  And.intro (allW_sound _ _ chunkS162) <|
  And.intro (allW_sound _ _ chunkS163) <|
  And.intro (allW_sound _ _ chunkS164) <|
  And.intro (allW_sound _ _ chunkS165) <|
  And.intro (allW_sound _ _ chunkS166) <|
  And.intro (allW_sound _ _ chunkS167) <|
  And.intro (allW_sound _ _ chunkS168) <|
  And.intro (allW_sound _ _ chunkS169) <|
  And.intro (allW_sound _ _ chunkS170) <|
  And.intro (allW_sound _ _ chunkS171) <|
  And.intro (allW_sound _ _ chunkS172) <|
  And.intro (allW_sound _ _ chunkS173) <|
  And.intro (allW_sound _ _ chunkS174) <|
  And.intro (allW_sound _ _ chunkS175) <|
  And.intro (allW_sound _ _ chunkS176) <|
  And.intro (allW_sound _ _ chunkS177) <|
  And.intro (allW_sound _ _ chunkS178) <|
  And.intro (allW_sound _ _ chunkS179) <|
  And.intro (allW_sound _ _ chunkS180) <|
  And.intro (allW_sound _ _ chunkS181) <|
  And.intro (allW_sound _ _ chunkS182) <|
  And.intro (allW_sound _ _ chunkS183) <|
  And.intro (allW_sound _ _ chunkS184) <|
  And.intro (allW_sound _ _ chunkS185) <|
  And.intro (allW_sound _ _ chunkS186) <|
  And.intro (allW_sound _ _ chunkS187) <|
  And.intro (allW_sound _ _ chunkS188) <|
  And.intro (allW_sound _ _ chunkS189) <|
  And.intro (allW_sound _ _ chunkS190) <|
  And.intro (allW_sound _ _ chunkS191) <|
  And.intro (allW_sound _ _ chunkS192) <|
  And.intro (allW_sound _ _ chunkS193) <|
  And.intro (allW_sound _ _ chunkS194) <|
  And.intro (allW_sound _ _ chunkS195) <|
  And.intro (allW_sound _ _ chunkS196) <|
  And.intro (allW_sound _ _ chunkS197) <|
  And.intro (allW_sound _ _ chunkS198) <|
  And.intro (allW_sound _ _ chunkS199) <|
  And.intro (allW_sound _ _ chunkS200) <|
  And.intro (allW_sound _ _ chunkS201) <|
  And.intro (allW_sound _ _ chunkS202) <|
  And.intro (allW_sound _ _ chunkS203) <|
  And.intro (allW_sound _ _ chunkS204) <|
  And.intro (allW_sound _ _ chunkS205) <|
  And.intro (allW_sound _ _ chunkS206) <|
  And.intro (allW_sound _ _ chunkS207) <|
  And.intro (allW_sound _ _ chunkS208) <|
  And.intro (allW_sound _ _ chunkS209) <|
  And.intro (allW_sound _ _ chunkS210) <|
  And.intro (allW_sound _ _ chunkS211) <|
  And.intro (allW_sound _ _ chunkS212) <|
  And.intro (allW_sound _ _ chunkS213) <|
  And.intro (allW_sound _ _ chunkS214) <|
  And.intro (allW_sound _ _ chunkS215) <|
  And.intro (allW_sound _ _ chunkS216) <|
  And.intro (allW_sound _ _ chunkS217) <|
  And.intro (allW_sound _ _ chunkS218) <|
  And.intro (allW_sound _ _ chunkS219) <|
  And.intro (allW_sound _ _ chunkS220) <|
  And.intro (allW_sound _ _ chunkS221) <|
  And.intro (allW_sound _ _ chunkS222) <|
  And.intro (allW_sound _ _ chunkS223) <|
  And.intro (allW_sound _ _ chunkS224) <|
  And.intro (allW_sound _ _ chunkS225) <|
  And.intro (allW_sound _ _ chunkS226) <|
  And.intro (allW_sound _ _ chunkS227) <|
  And.intro (allW_sound _ _ chunkS228) <|
  And.intro (allW_sound _ _ chunkS229) <|
  And.intro (allW_sound _ _ chunkS230) <|
  And.intro (allW_sound _ _ chunkS231) <|
  And.intro (allW_sound _ _ chunkS232) <|
  And.intro (allW_sound _ _ chunkS233) <|
  And.intro (allW_sound _ _ chunkS234) <|
  And.intro (allW_sound _ _ chunkS235) <|
  And.intro (allW_sound _ _ chunkS236) <|
  And.intro (allW_sound _ _ chunkS237) <|
  And.intro (allW_sound _ _ chunkS238) <|
  And.intro (allW_sound _ _ chunkS239) <|
  And.intro (allW_sound _ _ chunkS240) <|
  And.intro (allW_sound _ _ chunkS241) <|
  And.intro (allW_sound _ _ chunkS242) <|
  And.intro (allW_sound _ _ chunkS243) <|
  And.intro (allW_sound _ _ chunkS244) <|
  And.intro (allW_sound _ _ chunkS245) <|
  And.intro (allW_sound _ _ chunkS246) <|
  And.intro (allW_sound _ _ chunkS247) <|
  And.intro (allW_sound _ _ chunkS248) <|
  And.intro (allW_sound _ _ chunkS249) <|
  And.intro (allW_sound _ _ chunkS250) <|
  And.intro (allW_sound _ _ chunkS251) <|
  And.intro (allW_sound _ _ chunkS252) <|
  And.intro (allW_sound _ _ chunkS253) <|
  And.intro (allW_sound _ _ chunkS254) <|
  And.intro (allW_sound _ _ chunkS255) <|
  And.intro (allW_sound _ _ chunkS256) <|
  And.intro (allW_sound _ _ chunkS257) <|
  And.intro (allW_sound _ _ chunkS258) <|
  And.intro (allW_sound _ _ chunkS259) <|
  And.intro (allW_sound _ _ chunkS260) <|
  And.intro (allW_sound _ _ chunkS261) <|
  And.intro (allW_sound _ _ chunkS262) <|
  And.intro (allW_sound _ _ chunkS263) <|
  And.intro (allW_sound _ _ chunkS264) <|
  And.intro (allW_sound _ _ chunkS265) <|
  And.intro (allW_sound _ _ chunkS266) <|
  And.intro (allW_sound _ _ chunkS267) <|
  And.intro (allW_sound _ _ chunkS268) <|
  And.intro (allW_sound _ _ chunkS269) <|
  And.intro (allW_sound _ _ chunkS270) <|
  And.intro (allW_sound _ _ chunkS271) <|
  And.intro (allW_sound _ _ chunkS272) <|
  And.intro (allW_sound _ _ chunkS273) <|
  And.intro (allW_sound _ _ chunkS274) <|
  And.intro (allW_sound _ _ chunkS275) <|
  And.intro (allW_sound _ _ chunkS276) <|
  And.intro (allW_sound _ _ chunkS277) <|
  And.intro (allW_sound _ _ chunkS278) <|
  And.intro (allW_sound _ _ chunkS279) <|
  And.intro (allW_sound _ _ chunkS280) <|
  And.intro (allW_sound _ _ chunkS281) <|
  And.intro (allW_sound _ _ chunkS282) <|
  And.intro (allW_sound _ _ chunkS283) <|
  And.intro (allW_sound _ _ chunkS284) <|
  And.intro (allW_sound _ _ chunkS285) <|
  And.intro (allW_sound _ _ chunkS286) <|
  And.intro (allW_sound _ _ chunkS287) <|
  And.intro (allW_sound _ _ chunkS288) <|
  And.intro (allW_sound _ _ chunkS289) <|
  And.intro (allW_sound _ _ chunkS290) <|
  And.intro (allW_sound _ _ chunkS291) True.intro

/-- The K-vector of every flip84-invariant Conway residual relabels to a representative.
    PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem kvec_good (hC : FlipConway X) : LeafGood (kvec X) :=
  allP_mem ChunkP prefixesR chunks_all _ (kvec_mem hC).2 _ (kvec_mem hC).1

/-! ## The bridge -/

/-- hZ2 from refutations of the 29 K-type CNFs.  An implication: none of the 29 refutations
    exists.  PROVED (choice-free), axioms [propext, Quot.sound]. -/
theorem noInvolution_of_ktype_cnfs (h : ∀ r : Fin 29, ¬ Satisfiable (cnfZ2K r.val).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) := by
  rw [noInvolution_iff_noFlipResidual]
  rintro ⟨X, hX, hinv⟩
  have hC : FlipConway X := ⟨hX, hinv⟩
  obtain ⟨r, hr, ts, hts, e⟩ := kvec_good hC
  obtain ⟨Y, hY, eY⟩ := relabel_seq ts X hC hts
  exact h ⟨r, hr⟩ (cnfZ2K_sound hY (eY.trans e))

end KType
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.KType.baseNP_eval
#print axioms Matrix99.Z2Block.KType.kUnits_eval
#print axioms Matrix99.Z2Block.KType.cnfZ2K_sound
#print axioms Matrix99.Z2Block.KType.allP_mem
#print axioms Matrix99.Z2Block.KType.chunks_all
#print axioms Matrix99.Z2Block.KType.kvec_good
#print axioms Matrix99.Z2Block.KType.noInvolution_of_ktype_cnfs
