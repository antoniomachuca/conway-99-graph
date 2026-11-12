import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open BigOperators

namespace Conway99.Layer2

def k5Degree (x : Fin 5 → Fin 5 → Nat) (k : Fin 5) : Nat :=
  Finset.univ.sum (fun l => x k l)

abbrev BucketVec := Fin 5 → Fin 3

def bucketSum (d : BucketVec) : Nat :=
  (d 0).val + (d 1).val + (d 2).val + (d 3).val + (d 4).val

def zeroCount (d : BucketVec) : Nat :=
  (if (d 0).val == 0 then 1 else 0) +
  (if (d 1).val == 0 then 1 else 0) +
  (if (d 2).val == 0 then 1 else 0) +
  (if (d 3).val == 0 then 1 else 0) +
  (if (d 4).val == 0 then 1 else 0)

def twoCount (d : BucketVec) : Nat :=
  (if (d 0).val == 2 then 1 else 0) +
  (if (d 1).val == 2 then 1 else 0) +
  (if (d 2).val == 2 then 1 else 0) +
  (if (d 3).val == 2 then 1 else 0) +
  (if (d 4).val == 2 then 1 else 0)

def isBlockedPair (d : BucketVec) (k l : Fin 5) : Nat :=
  if (d k).val == 0 || (d l).val == 0 then 1 else 0

def isForcedPair (d : BucketVec) (k l : Fin 5) : Nat :=
  if (d k).val == 2 && (d l).val == 2 then 1 else 0

def blockedPairsCount (d : BucketVec) : Nat :=
  isBlockedPair d 0 1 + isBlockedPair d 0 2 + isBlockedPair d 0 3 + isBlockedPair d 0 4 +
  isBlockedPair d 1 2 + isBlockedPair d 1 3 + isBlockedPair d 1 4 +
  isBlockedPair d 2 3 + isBlockedPair d 2 4 +
  isBlockedPair d 3 4

def forcedPairsCount (d : BucketVec) : Nat :=
  isForcedPair d 0 1 + isForcedPair d 0 2 + isForcedPair d 0 3 + isForcedPair d 0 4 +
  isForcedPair d 1 2 + isForcedPair d 1 3 + isForcedPair d 1 4 +
  isForcedPair d 2 3 + isForcedPair d 2 4 +
  isForcedPair d 3 4

theorem profile_243_check :
    ∀ d : BucketVec,
      bucketSum d = 6 →
      twoCount d = zeroCount d + 1 ∧
      2 * forcedPairsCount d = zeroCount d * (zeroCount d + 1) ∧
      7 * zeroCount d ≤ 2 * blockedPairsCount d ∧
      zeroCount d ≤ forcedPairsCount d := by
  decide

end Conway99.Layer2
