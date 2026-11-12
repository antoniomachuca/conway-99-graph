namespace Conway99.BoxCapacity

structure OrbitK5Assignment where
  uEven : Fin 10 → Nat
  vEven : Fin 10 → Nat
  uOdd  : Fin 10 → Nat
  vOdd  : Fin 10 → Nat

def IsValidOrbitK5 (a : OrbitK5Assignment) : Prop :=
  (∀ p : Fin 10, a.uEven p + a.vEven p ≤ 1) ∧
  (∀ p : Fin 10, a.uOdd p + a.vOdd p ≤ 1) ∧
  ((a.uEven 0 + a.vEven 0 + a.uOdd 0 + a.vOdd 0) +
   (a.uEven 1 + a.vEven 1 + a.uOdd 1 + a.vOdd 1) +
   (a.uEven 2 + a.vEven 2 + a.uOdd 2 + a.vOdd 2) +
   (a.uEven 3 + a.vEven 3 + a.uOdd 3 + a.vOdd 3) +
   (a.uEven 4 + a.vEven 4 + a.uOdd 4 + a.vOdd 4) +
   (a.uEven 5 + a.vEven 5 + a.uOdd 5 + a.vOdd 5) +
   (a.uEven 6 + a.vEven 6 + a.uOdd 6 + a.vOdd 6) +
   (a.uEven 7 + a.vEven 7 + a.uOdd 7 + a.vOdd 7) +
   (a.uEven 8 + a.vEven 8 + a.uOdd 8 + a.vOdd 8) +
   (a.uEven 9 + a.vEven 9 + a.uOdd 9 + a.vOdd 9) = 6)

def MatchesBucketKL (a : OrbitK5Assignment) (dk_plus dk_minus dl_plus dl_minus : Nat)
    (bSum_plus : Nat) : Prop :=
  (a.uEven 0 + a.uOdd 0) + (a.uEven 1 + a.uOdd 1) + (a.uEven 2 + a.uOdd 2) + (a.uEven 3 + a.uOdd 3) = dk_plus ∧
  (a.vEven 0 + a.vOdd 0) + (a.vEven 1 + a.vOdd 1) + (a.vEven 2 + a.vOdd 2) + (a.vEven 3 + a.vOdd 3) = dk_minus ∧
  (a.uEven 0 + a.vOdd 0) + (a.uEven 4 + a.uOdd 4) + (a.uEven 5 + a.uOdd 5) + (a.uEven 6 + a.uOdd 6) = dl_plus ∧
  (a.vEven 0 + a.uOdd 0) + (a.vEven 4 + a.vOdd 4) + (a.vEven 5 + a.vOdd 5) + (a.vEven 6 + a.vOdd 6) = dl_minus ∧
  2 * (a.uEven 0 + a.uEven 1 + a.uEven 2 + a.uEven 3 + a.uEven 4 +
       a.uEven 5 + a.uEven 6 + a.uEven 7 + a.uEven 8 + a.uEven 9) +
  ((a.uOdd 0 + a.vOdd 0) + (a.uOdd 1 + a.vOdd 1) + (a.uOdd 2 + a.vOdd 2) +
   (a.uOdd 3 + a.vOdd 3) + (a.uOdd 4 + a.vOdd 4) + (a.uOdd 5 + a.vOdd 5) +
   (a.uOdd 6 + a.vOdd 6) + (a.uOdd 7 + a.vOdd 7) + (a.uOdd 8 + a.vOdd 8) +
   (a.uOdd 9 + a.vOdd 9)) = bSum_plus

theorem mixed_gauge_unsigned_box_lower_bound (a : OrbitK5Assignment)
    (dk_plus dk_minus dl_plus dl_minus bSum_plus : Nat)
    (h_val : IsValidOrbitK5 a)
    (h_kl  : MatchesBucketKL a dk_plus dk_minus dl_plus dl_minus bSum_plus) :
    dk_plus + dk_minus + dl_plus + dl_minus ≤
      6 + (a.uEven 0 + a.vEven 0 + a.uOdd 0 + a.vOdd 0) := by
  rcases h_val with ⟨_, _, h_deg6⟩
  rcases h_kl with ⟨h_kp, h_km, h_lp, h_lm, _⟩
  omega

theorem zero_of_add4_paired (a b c d e f g h : Nat)
    (eq0 : (a + b) + (c + d) + (e + f) + (g + h) = 0) :
    a = 0 ∧ b = 0 := by
  have h1 : (a + b) + (c + d) + (e + f) = 0 := Nat.eq_zero_of_add_eq_zero_right eq0
  have h2 : (a + b) + (c + d) = 0 := Nat.eq_zero_of_add_eq_zero_right h1
  have h3 : a + b = 0 := Nat.eq_zero_of_add_eq_zero_right h2
  exact ⟨Nat.eq_zero_of_add_eq_zero_right h3, Nat.eq_zero_of_add_eq_zero_left h3⟩

theorem mixed_gauge_zero_funnel_clamping (a : OrbitK5Assignment)
    (dk_plus dk_minus dl_plus dl_minus bSum_plus : Nat)
    (h_kl : MatchesBucketKL a dk_plus dk_minus dl_plus dl_minus bSum_plus) :
    (dk_plus = 0 → a.uEven 0 = 0 ∧ a.uOdd 0 = 0) ∧
    (dk_minus = 0 → a.vEven 0 = 0 ∧ a.vOdd 0 = 0) ∧
    (dl_plus = 0 → a.uEven 0 = 0 ∧ a.vOdd 0 = 0) ∧
    (dl_minus = 0 → a.vEven 0 = 0 ∧ a.uOdd 0 = 0) := by
  rcases h_kl with ⟨h_kp, h_km, h_lp, h_lm, _⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    rw [h0] at h_kp
    exact zero_of_add4_paired (a.uEven 0) (a.uOdd 0) _ _ _ _ _ _ h_kp
  · intro h0
    rw [h0] at h_km
    exact zero_of_add4_paired (a.vEven 0) (a.vOdd 0) _ _ _ _ _ _ h_km
  · intro h0
    rw [h0] at h_lp
    exact zero_of_add4_paired (a.uEven 0) (a.vOdd 0) _ _ _ _ _ _ h_lp
  · intro h0
    rw [h0] at h_lm
    exact zero_of_add4_paired (a.vEven 0) (a.uOdd 0) _ _ _ _ _ _ h_lm

structure BoxAssignment where
  u00 : Nat
  v00 : Nat
  u01 : Nat
  v01 : Nat
  u10 : Nat
  v10 : Nat
  u11 : Nat
  v11 : Nat

structure BoxBuckets where
  d0_k_p : Nat
  d0_k_m : Nat
  d0_l_p : Nat
  d0_l_m : Nat
  d1_k_p : Nat
  d1_k_m : Nat
  d1_l_p : Nat
  d1_l_m : Nat
  dp0_i_p : Nat
  dp0_i_m : Nat
  dp0_j_p : Nat
  dp0_j_m : Nat
  dp1_i_p : Nat
  dp1_i_m : Nat
  dp1_j_p : Nat
  dp1_j_m : Nat

def IsValidBoxAssignment (x : BoxAssignment) (b : BoxBuckets) : Prop :=
  x.u00 + x.v00 ≤ 1 ∧
  x.u01 + x.v01 ≤ 1 ∧
  x.u10 + x.v10 ≤ 1 ∧
  x.u11 + x.v11 ≤ 1 ∧
  x.u00 + x.u01 ≤ b.d0_k_p ∧
  x.v00 + x.v01 ≤ b.d0_k_m ∧
  x.u00 + x.v01 ≤ b.d0_l_p ∧
  x.v00 + x.u01 ≤ b.d0_l_m ∧
  x.u10 + x.u11 ≤ b.d1_k_p ∧
  x.v10 + x.v11 ≤ b.d1_k_m ∧
  x.u10 + x.v11 ≤ b.d1_l_p ∧
  x.v10 + x.u11 ≤ b.d1_l_m ∧
  x.u00 + x.u10 ≤ b.dp0_i_p ∧
  x.v00 + x.v10 ≤ b.dp0_i_m ∧
  x.u00 + x.v10 ≤ b.dp0_j_p ∧
  x.v00 + x.u10 ≤ b.dp0_j_m ∧
  x.u01 + x.u11 ≤ b.dp1_i_p ∧
  x.v01 + x.v11 ≤ b.dp1_i_m ∧
  x.u01 + x.v11 ≤ b.dp1_j_p ∧
  x.v01 + x.u11 ≤ b.dp1_j_m

def capBit (b1 b2 b3 b4 : Nat) : Nat :=
  if b1 = 0 then 0
  else if b2 = 0 then 0
  else if b3 = 0 then 0
  else if b4 = 0 then 0
  else 1

theorem le_capBit (x b1 b2 b3 b4 : Nat)
    (hx : x ≤ 1) (h1 : x ≤ b1) (h2 : x ≤ b2) (h3 : x ≤ b3) (h4 : x ≤ b4) :
    x ≤ capBit b1 b2 b3 b4 := by
  unfold capBit
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem le_min_one (u v m : Nat) (h1 : u + v ≤ 1) (hm : u + v ≤ m) :
    u + v ≤ Nat.min 1 m := by
  unfold Nat.min
  rw [Nat.min_def]
  split <;> omega

def u00Max (b : BoxBuckets) : Nat := capBit b.d0_k_p b.d0_l_p b.dp0_i_p b.dp0_j_p
def v00Max (b : BoxBuckets) : Nat := capBit b.d0_k_m b.d0_l_m b.dp0_i_m b.dp0_j_m
def u01Max (b : BoxBuckets) : Nat := capBit b.d0_k_p b.d0_l_m b.dp1_i_p b.dp1_j_p
def v01Max (b : BoxBuckets) : Nat := capBit b.d0_k_m b.d0_l_p b.dp1_i_m b.dp1_j_m
def u10Max (b : BoxBuckets) : Nat := capBit b.d1_k_p b.d1_l_p b.dp0_i_p b.dp0_j_m
def v10Max (b : BoxBuckets) : Nat := capBit b.d1_k_m b.d1_l_m b.dp0_i_m b.dp0_j_p
def u11Max (b : BoxBuckets) : Nat := capBit b.d1_k_p b.d1_l_m b.dp1_i_p b.dp1_j_m
def v11Max (b : BoxBuckets) : Nat := capBit b.d1_k_m b.d1_l_p b.dp1_i_m b.dp1_j_p

theorem var_clamping_sound (x : BoxAssignment) (b : BoxBuckets)
    (h : IsValidBoxAssignment x b) :
    x.u00 ≤ u00Max b ∧ x.v00 ≤ v00Max b ∧
    x.u01 ≤ u01Max b ∧ x.v01 ≤ v01Max b ∧
    x.u10 ≤ u10Max b ∧ x.v10 ≤ v10Max b ∧
    x.u11 ≤ u11Max b ∧ x.v11 ≤ v11Max b := by
  rcases h with ⟨hu00, hu01, hu10, hu11,
                 hk0p, hk0m, hl0p, hl0m, hk1p, hk1m, hl1p, hl1m,
                 hi0p, hi0m, hj0p, hj0m, hi1p, hi1m, hj1p, hj1m⟩
  unfold u00Max v00Max u01Max v01Max u10Max v10Max u11Max v11Max
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_capBit x.u00 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact le_capBit x.v00 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact le_capBit x.u01 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact le_capBit x.v01 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact le_capBit x.u10 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact le_capBit x.v10 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact le_capBit x.u11 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact le_capBit x.v11 _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)

def exactUpper_d0_k_p (b : BoxBuckets) : Nat :=
  Nat.min b.d0_k_p (u00Max b + u01Max b)

def exactUnsignedBoxUpper (b : BoxBuckets) : Nat :=
  Nat.min 1 (u00Max b + v00Max b) +
  Nat.min 1 (u01Max b + v01Max b) +
  Nat.min 1 (u10Max b + v10Max b) +
  Nat.min 1 (u11Max b + v11Max b)

theorem box_capacity_conflict (b : BoxBuckets) (L_box : Nat)
    (h_conflict : exactUnsignedBoxUpper b < L_box) :
    ¬ ∃ x : BoxAssignment,
        IsValidBoxAssignment x b ∧
        L_box ≤ (x.u00 + x.v00) + (x.u01 + x.v01) + (x.u10 + x.v10) + (x.u11 + x.v11) := by
  rintro ⟨x, h_valid, h_demand⟩
  have h_clamp := var_clamping_sound x b h_valid
  rcases h_clamp with ⟨c_u00, c_v00, c_u01, c_v01, c_u10, c_v10, c_u11, c_v11⟩
  rcases h_valid with ⟨b00, b01, b10, b11, _⟩
  have h00 : x.u00 + x.v00 ≤ Nat.min 1 (u00Max b + v00Max b) :=
    le_min_one x.u00 x.v00 (u00Max b + v00Max b) b00 (by omega)
  have h01 : x.u01 + x.v01 ≤ Nat.min 1 (u01Max b + v01Max b) :=
    le_min_one x.u01 x.v01 (u01Max b + v01Max b) b01 (by omega)
  have h10 : x.u10 + x.v10 ≤ Nat.min 1 (u10Max b + v10Max b) :=
    le_min_one x.u10 x.v10 (u10Max b + v10Max b) b10 (by omega)
  have h11 : x.u11 + x.v11 ≤ Nat.min 1 (u11Max b + v11Max b) :=
    le_min_one x.u11 x.v11 (u11Max b + v11Max b) b11 (by omega)
  unfold exactUnsignedBoxUpper at h_conflict
  omega

theorem bucket_zds_conflict (b : BoxBuckets) (L_bucket : Nat)
    (h_zds : u00Max b + u01Max b < L_bucket) :
    ¬ ∃ x : BoxAssignment,
        IsValidBoxAssignment x b ∧
        L_bucket ≤ x.u00 + x.u01 := by
  rintro ⟨x, h_valid, h_req⟩
  have h_clamp := var_clamping_sound x b h_valid
  rcases h_clamp with ⟨c_u00, _, c_u01, _⟩
  omega

#print axioms mixed_gauge_unsigned_box_lower_bound
#print axioms mixed_gauge_zero_funnel_clamping
#print axioms var_clamping_sound
#print axioms box_capacity_conflict
#print axioms bucket_zds_conflict

end Conway99.BoxCapacity
