/-
  Conway/Z11Kernel.lean

  Decision procedure for the 9×9 orbit matrix of a fixed-point-free automorphism of
  order 11.  `search` walks the matrix row by row.  Entries are base-6 codes.
  `goal = 9` asks for a complete matrix; `goal = 1` stops after row 0.

  Emptiness of `search 200 [] 0 0 14 34 5 9 []` is the theorem
  `Matrix99.Z11Kernel.empty_0` in `Conway/Z11Kernel/E0.lean`, assembled from the
  pieces under `Conway/Z11Kernel/`.  This file is only the procedure.
-/

namespace Matrix99

namespace Z11Kernel

def p6 : Nat → Nat
  | 0 => 1
  | 1 => 6
  | 2 => 36
  | 3 => 216
  | 4 => 1296
  | 5 => 7776
  | 6 => 46656
  | 7 => 279936
  | 8 => 1679616
  | _ => 0

def digit (row i : Nat) : Nat := row / p6 i % 6

def maxSAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, col, diag =>
      if col ≥ 9 then 0
      else (if col = diag then 4 else 5) + maxSAux n (col + 1) diag

def maxQAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, col, diag =>
      if col ≥ 9 then 0
      else (if col = diag then 20 else 25) + maxQAux n (col + 1) diag

def maxS (col diag : Nat) : Nat := maxSAux 9 col diag
def maxQ (col diag : Nat) : Nat := maxQAux 9 col diag

def dotMax : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, col, diag, row =>
      if col ≥ 9 then 0
      else (if col = diag then 4 else 5) * digit row col + dotMax fuel (col + 1) diag row

def needsOk : List Nat → List Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | _, [], _, _ => false
  | n :: ns, p :: ps, col, diag => n.ble (dotMax 9 col diag p) && needsOk ns ps col diag

def subAll : List Nat → List Nat → Nat → Nat → Option (List Nat)
  | [], _, _, _ => some []
  | _ :: _, [], _, _ => none
  | n :: ns, p :: ps, col, v =>
      let prod := v * digit p col
      if prod.ble n then
        match subAll ns ps col v with
        | some rest => some ((n - prod) :: rest)
        | none => none
      else
        none

def allZero : List Nat → Bool
  | [] => true
  | n :: ns => n == 0 && allZero ns

def dotBelow : Nat → Nat → Nat → Nat
  | _, _, 0 => 0
  | acc, p, k + 1 => digit acc k * digit p k + dotBelow acc p k

def updateNeeds : List Nat → List Nat → Nat → Nat → Option (List Nat)
  | [], _, _, _ => some []
  | _ :: _, [], _, _ => none
  | n :: ns, p :: ps, col, v =>
      let prod := v * digit p col
      if prod.ble n then
        match updateNeeds ns ps col v with
        | some rest => some ((n - prod) :: rest)
        | none => none
      else
        none

def prepGo (fuel : Nat) (prev : List Nat) (i j acc remS remQ : Nat) (needs : List Nat) :
    Option (Nat × Nat × Nat × List Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      if j ≥ i then
        some (acc, remS, remQ, needs)
      else
        match prev[j]? with
        | none => none
        | some p =>
            let v := digit p i
            match updateNeeds needs prev j v with
            | none => none
            | some needs1 =>
                let sub := v + dotBelow acc p j + v * digit p j
                if sub.ble 22 then
                  prepGo fuel prev i (j + 1) (acc + v * p6 j) (remS - v) (remQ - v * v)
                    (needs1 ++ [22 - sub])
                else
                  none

def prep (prev : List Nat) : Option (Nat × Nat × Nat × List Nat) :=
  prepGo 9 prev prev.length 0 0 14 34 []

abbrev Step := Nat × Nat × Nat × Nat × Nat × List Nat

def step (v : Nat) (prev : List Nat) (col acc remS remQ cap : Nat) (needs : List Nat) : Option Step :=
  let i := prev.length
  let add := v * v + if col == i then v else 0
  let allowDiag : Bool := if col == i then v == 0 || v == 2 || v == 4 else true
  let allowSort : Bool := if i == 0 && !(col == 0) then v.ble cap else true
  if allowDiag && allowSort && v.ble remS && add.ble remQ then
    match subAll needs prev col v with
    | some needs' =>
        let cap' := if i == 0 && !(col == 0) then v else cap
        some (col + 1, acc + v * p6 col, remS - v, remQ - add, cap', needs')
    | none => none
  else
    none

def rowOpen (prev : List Nat) (col _acc remS remQ : Nat) (needs : List Nat) : Bool :=
  let i := prev.length
  remS.ble (maxS col i) && remQ.ble (maxQ col i) && needsOk needs prev col i

def search (fuel : Nat) (prev : List Nat) (col acc remS remQ cap goal : Nat)
    (needs : List Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
      if col ≥ 9 then
        if remS == 0 && remQ == 0 && allZero needs then
          let prev' := prev ++ [acc]
          if prev'.length == goal then
            [acc]
          else
            match prep prev' with
            | none => []
            | some (acc', remS', remQ', needs') =>
                search fuel prev' prev'.length acc' remS' remQ' 5 goal needs'
        else
          []
      else if rowOpen prev col acc remS remQ needs = false then
        []
      else
        (match step 0 prev col acc remS remQ cap needs with
          | none => []
          | some (col', acc', remS', remQ', cap', needs') =>
              search fuel prev col' acc' remS' remQ' cap' goal needs') ++
        (match step 1 prev col acc remS remQ cap needs with
          | none => []
          | some (col', acc', remS', remQ', cap', needs') =>
              search fuel prev col' acc' remS' remQ' cap' goal needs') ++
        (match step 2 prev col acc remS remQ cap needs with
          | none => []
          | some (col', acc', remS', remQ', cap', needs') =>
              search fuel prev col' acc' remS' remQ' cap' goal needs') ++
        (match step 3 prev col acc remS remQ cap needs with
          | none => []
          | some (col', acc', remS', remQ', cap', needs') =>
              search fuel prev col' acc' remS' remQ' cap' goal needs') ++
        (match step 4 prev col acc remS remQ cap needs with
          | none => []
          | some (col', acc', remS', remQ', cap', needs') =>
              search fuel prev col' acc' remS' remQ' cap' goal needs') ++
        (match step 5 prev col acc remS remQ cap needs with
          | none => []
          | some (col', acc', remS', remQ', cap', needs') =>
              search fuel prev col' acc' remS' remQ' cap' goal needs')

/-- Unfold one `prep = some` continuation without entering `search`. -/
theorem search_of_prep_some (fuel : Nat) (prev : List Nat) (a remS remQ goal : Nat)
    (needs : List Nat) :
    (match some (a, remS, remQ, needs) with
      | none => ([] : List Nat)
      | some (acc', remS', remQ', needs') =>
          search fuel prev prev.length acc' remS' remQ' 5 goal needs') =
      search fuel prev prev.length a remS remQ 5 goal needs := by
  rfl

end Z11Kernel

end Matrix99
