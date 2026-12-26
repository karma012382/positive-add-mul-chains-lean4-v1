import PositiveChain.Cover
set_option genInjectivity false
set_option genCtorIdx false
namespace PositiveChain
open ChainSums (E ringE env ring2 ring3 ring4 ring5 ring6 zadd_comm zadd_assoc zadd_zero zzero_add zmul_comm
  zmul_assoc zmul_add zadd_mul zmul_zero zzero_mul zmul_one zsub_self zeq_of_sub zmul_left_cancel zneg_mul zmul_neg
  nbeq_refl nbeq_eq band_left band_right)
def Cg (m a b : Int) : Prop := ∃ k, a - b = m * k
theorem zsub_zero (a : Int) : a - 0 = a := by
  rw [Int.sub_eq_add_neg]; exact zadd_zero a
theorem cg_refl (m a : Int) : Cg m a a := ⟨0, by rw [zsub_self, zmul_zero]⟩
theorem cg_symm {m a b : Int} (h : Cg m a b) : Cg m b a := by
  obtain ⟨k, hk⟩ := h
  refine ⟨-k, ?_⟩
  rw [zmul_neg, ← hk]
  exact ring2 a b (fun a b => b - a) (fun a b => -(a - b)) rfl
theorem cg_trans {m a b c : Int} (h : Cg m a b) (h' : Cg m b c) : Cg m a c := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  refine ⟨k + k', ?_⟩
  rw [zmul_add, ← hk, ← hk']
  exact ring3 a b c (fun a b c => a - c) (fun a b c => a - b + (b - c)) rfl
theorem cg_add {m a b c d : Int} (h : Cg m a b) (h' : Cg m c d) : Cg m (a + c) (b + d) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  refine ⟨k + k', ?_⟩
  rw [zmul_add, ← hk, ← hk']
  exact ring4 a b c d (fun a b c d => a + c - (b + d)) (fun a b c d => a - b + (c - d)) rfl
theorem cg_mul {m a b c d : Int} (h : Cg m a b) (h' : Cg m c d) : Cg m (a * c) (b * d) := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  refine ⟨k * c + b * k', ?_⟩
  have e : a * c - b * d = (a - b) * c + b * (c - d) :=
    ring4 a b c d (fun a b c d => a * c - b * d) (fun a b c d => (a - b) * c + b * (c - d)) rfl
  rw [e, hk, hk']
  exact ring5 m k c b k' (fun m k c b k' => m * k * c + b * (m * k')) (fun m k c b k' => m * (k * c + b * k')) rfl
theorem cg_of_eq {m a b : Int} (h : a = b) : Cg m a b := by rw [h]; exact cg_refl m b
theorem cg_mul_zero (m k : Int) : Cg m (m * k) 0 := ⟨k, zsub_zero _⟩
theorem cg_scale {m a b : Int} (c : Int) (h : Cg m a b) : Cg m (c * a) (c * b) := cg_mul (cg_refl m c) h
theorem dv_of_cg_nat {p n : Nat} (hp : 0 < p) (h : Cg (p : Int) (n : Int) 0) : Dv p n := by
  obtain ⟨k, hk⟩ := h
  rw [zsub_zero] at hk
  cases k with
  | ofNat k => exact ⟨k, Int.ofNat.inj (hk.trans (Int.natCast_mul p k).symm)⟩
  | negSucc k =>
    have e : (p : Int) * Int.negSucc k = Int.negOfNat (p * (k + 1)) := Int.ofNat_mul_negSucc p k
    rw [e] at hk
    obtain ⟨d, hd⟩ := Nat.le.dest (Nat.mul_le_mul hp (Nat.succ_pos k))
    have hd' : p * (k + 1) = d + 1 := by rw [← hd]; exact Nat.add_comm 1 d
    rw [hd'] at hk
    exact Int.noConfusion hk
theorem not_cg_small {p n : Nat} (h0 : 0 < n) (h1 : n < p) : ¬ Cg (p : Int) (n : Int) 0 := by
  intro h
  have hp : 0 < p := Nat.lt_trans h0 h1
  exact Nat.not_le_of_lt h1 (dv_le (dv_of_cg_nat hp h) h0)
theorem not_cg_small_neg {p n : Nat} (h0 : 0 < n) (h1 : n < p) : ¬ Cg (p : Int) (-(n : Int)) 0 := by
  intro h
  apply not_cg_small h0 h1
  have h2 := cg_scale (-1) h
  have e1 : (-1 : Int) * -(n : Int) = (n : Int) :=
    ring1 (n : Int) (fun n => -1 * -n) (fun n => n) rfl
  rw [e1, zmul_zero] at h2; exact h2
where
  ring1 := ChainSums.ring1
structure V3 where
  x : Int
  y : Int
  z : Int
def dot (a b : V3) : Int := a.x * b.x + a.y * b.y + a.z * b.z
def cross (a b : V3) : V3 := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def det (a b c : V3) : Int := dot a (cross b c)
def vadd (a b : V3) : V3 := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def smul (k : Int) (a : V3) : V3 := ⟨k * a.x, k * a.y, k * a.z⟩
def v0 : V3 := ⟨0, 0, 0⟩
structure VE where
  x : E
  y : E
  z : E
def dotE (a b : VE) : E := a.x * b.x + a.y * b.y + a.z * b.z
def crossE (a b : VE) : VE := ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def detE (a b c : VE) : E := dotE a (crossE b c)
def vaddE (a b : VE) : VE := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
def smulE (k : E) (a : VE) : VE := ⟨k * a.x, k * a.y, k * a.z⟩
def varV (i : Nat) : VE := ⟨.v i, .v (i + 1), .v (i + 2)⟩
theorem det_lift_expand (a b c ha hb hc : V3) (l1 l2 l3 p : Int) :
    det (vadd (smul l1 a) (smul p ha)) (vadd (smul l2 b) (smul p hb)) (vadd (smul l3 c) (smul p hc))
      = l1 * l2 * l3 * det a b c
        + p * (l2 * l3 * dot ha (cross b c) + l1 * l3 * dot hb (cross c a) + l1 * l2 * dot hc (cross a b))
        + p * p * (l3 * det ha hb c + l2 * det ha b hc + l1 * det a hb hc + p * det ha hb hc) := by
  have h := ringE (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z, ha.x, ha.y, ha.z, hb.x, hb.y, hb.z,
      hc.x, hc.y, hc.z, l1, l2, l3, p])
    (detE (vaddE (smulE (.v 18) (varV 0)) (smulE (.v 21) (varV 9)))
      (vaddE (smulE (.v 19) (varV 3)) (smulE (.v 21) (varV 12)))
      (vaddE (smulE (.v 20) (varV 6)) (smulE (.v 21) (varV 15))))
    (.v 18 * .v 19 * .v 20 * detE (varV 0) (varV 3) (varV 6)
      + .v 21 * (.v 19 * .v 20 * dotE (varV 9) (crossE (varV 3) (varV 6))
        + .v 18 * .v 20 * dotE (varV 12) (crossE (varV 6) (varV 0))
        + .v 18 * .v 19 * dotE (varV 15) (crossE (varV 0) (varV 3)))
      + .v 21 * .v 21 * (.v 20 * detE (varV 9) (varV 12) (varV 6) + .v 19 * detE (varV 9) (varV 3) (varV 15)
        + .v 18 * detE (varV 0) (varV 12) (varV 15) + .v 21 * detE (varV 9) (varV 12) (varV 15)))
    (by decide +kernel)
  exact h
def ptA (x : Int) : V3 := ⟨1, -x, 0⟩
def ptB (y : Int) : V3 := ⟨0, 1, -y⟩
def ptC (z : Int) : V3 := ⟨-1, 0, z⟩
def ptE : V3 := ⟨1, -1, 1⟩
theorem det_ABC (x y z : Int) : det (ptA x) (ptB y) (ptC z) = z - x * y :=
  ring3 x y z (fun x y z => 1 * (1 * z - -y * 0) + -x * (-y * -1 - 0 * z) + 0 * (0 * 0 - 1 * -1))
    (fun x y z => z - x * y) rfl
theorem det_EAB (x y : Int) : det ptE (ptA x) (ptB y) = 1 - (1 - x) * y :=
  ring2 x y (fun x y => 1 * (-x * -y - 0 * 1) + -1 * (0 * 0 - 1 * -y) + 1 * (1 * 1 - -x * 0))
    (fun x y => 1 - (1 - x) * y) rfl
theorem collinear_ABC (m x y z : Int) : Cg m (det (ptA x) (ptB y) (ptC z)) 0 ↔ Cg m (x * y) z := by
  rw [det_ABC]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    refine ⟨-k, ?_⟩
    rw [zmul_neg, ← hk]
    exact ring3 x y z (fun x y z => x * y - z) (fun x y z => -(z - x * y - 0)) rfl
  · intro h
    obtain ⟨k, hk⟩ := h
    refine ⟨-k, ?_⟩
    rw [zmul_neg, ← hk]
    exact ring3 x y z (fun x y z => z - x * y - 0) (fun x y z => -(x * y - z)) rfl
theorem collinear_EAB (m x y : Int) : Cg m (det ptE (ptA x) (ptB y)) 0 ↔ Cg m ((1 - x) * y) 1 := by
  rw [det_EAB]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    refine ⟨-k, ?_⟩
    rw [zmul_neg, ← hk]
    exact ring2 x y (fun x y => (1 - x) * y - 1) (fun x y => -(1 - (1 - x) * y - 0)) rfl
  · intro h
    obtain ⟨k, hk⟩ := h
    refine ⟨-k, ?_⟩
    rw [zmul_neg, ← hk]
    exact ring2 x y (fun x y => 1 - (1 - x) * y - 0) (fun x y => -((1 - x) * y - 1)) rfl
theorem two_ab_lt {a b p : Nat} (hb : 1 ≤ b) (hap : a * a * a < p) (hbp : b * b * b < p)
    (hp : 8 ≤ p) : 2 * a * b < p := by
  cases Nat.lt_or_ge (2 * a * b) p with
  | inl h => exact h
  | inr h =>
    have h3 : p * p * p ≤ (2 * a * b) * (2 * a * b) * (2 * a * b) := Nat.mul_le_mul (Nat.mul_le_mul h h) h
    have h4 : 8 * (p * p) ≤ p * p * p := by
      rw [ChainNat.mul_assoc p p p]; exact Nat.mul_le_mul_right (p * p) hp
    have hb1 : 1 ≤ b * b * b := one_le_mul (one_le_mul hb hb) hb
    have h5 : a * a * a * (b * b * b) < p * p := by
      exact Nat.mul_lt_mul_of_lt_of_le hap (Nat.le_of_lt hbp)
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hb1 (Nat.le_of_lt hbp)))
    have h6 : (2 * a * b) * (2 * a * b) * (2 * a * b) = 8 * (a * a * a * (b * b * b)) := by nring [a, b]
    rw [h6] at h3
    have h7 := Nat.lt_of_le_of_lt (Nat.le_trans h4 h3) (Nat.mul_lt_mul_of_pos_left h5 (by decide : 0 < 8))
    exact absurd h7 (Nat.lt_irrefl _)
theorem det_EAA (u u' : Int) : det ptE (ptA u) (ptA u') = u - u' :=
  ring2 u u' (fun u u' => 1 * (-u * 0 - 0 * -u') + -1 * (0 * 1 - 1 * 0) + 1 * (1 * -u' - -u * 1))
    (fun u u' => u - u') rfl
theorem det_EBB (y y' : Int) : det ptE (ptB y) (ptB y') = y - y' :=
  ring2 y y' (fun y y' => 1 * (1 * -y' - -y * 1) + -1 * (-y * 0 - 0 * -y') + 1 * (0 * 1 - 1 * 0))
    (fun y y' => y - y') rfl
theorem det_ECC (w w' : Int) : det ptE (ptC w) (ptC w') = w - w' :=
  ring2 w w' (fun w w' => 1 * (0 * w' - w * 0) + -1 * (w * -1 - -1 * w') + 1 * (-1 * 0 - 0 * -1))
    (fun w w' => w - w') rfl
theorem det_EAC (u w : Int) : det ptE (ptA u) (ptC w) = -((u - 1) * w + u) :=
  ring2 u w (fun u w => 1 * (-u * w - 0 * 0) + -1 * (0 * -1 - 1 * w) + 1 * (1 * 0 - -u * -1))
    (fun u w => -((u - 1) * w + u)) rfl
theorem det_EBC (y w : Int) : det ptE (ptB y) (ptC w) = w - y + 1 :=
  ring2 y w (fun y w => 1 * (1 * w - -y * 0) + -1 * (-y * -1 - 0 * w) + 1 * (0 * 0 - 1 * -1))
    (fun y w => w - y + 1) rfl
theorem zcast_pred {m : Nat} (h : 1 ≤ m) : ((m : Int) - 1) = ((m - 1 : Nat) : Int) := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  rw [← hk, ChainSums.nadd_sub_cancel_left, Int.natCast_add]
  exact ring1' (k : Int)
where
  ring1' (k : Int) : ((1 : Nat) : Int) + k - 1 = k :=
    ChainSums.ring1 k (fun k => 1 + k - 1) (fun k => k) rfl
inductive SPt where
  | a (u : Nat)
  | b (u : Nat)
  | bi (u : Nat)
  | c (u : Nat)
def sVec (inv : Nat → Int) : SPt → V3
  | .a u => ptA u
  | .b u => ptB u
  | .bi u => ptB (inv u)
  | .c u => ptC u
def SafeLbl (p u : Nat) : Prop := 1 ≤ u ∧ u % 2 = 1 ∧ u * u * u < p
theorem lt_p_of_safe {p u : Nat} (h : SafeLbl p u) : u < p :=
  Nat.lt_of_le_of_lt (Nat.le_trans (le_mul_of_pos_right u (one_le_mul h.1 h.1))
    (Nat.le_of_eq (ChainNat.mul_assoc u u u).symm)) h.2.2
theorem safe_AB {p u v : Nat} (hp : 8 ≤ p) (hu : SafeLbl p u) (hv : SafeLbl p v) :
    ¬ Cg (p : Int) (det ptE (ptA u) (ptB v)) 0 := by
  rw [det_EAB]
  have e : (1 : Int) - (1 - (u : Int)) * (v : Int) = (((u - 1) * v + 1 : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, ← zcast_pred hu.1]
    exact ring2 (u : Int) (v : Int) (fun u v => 1 - (1 - u) * v) (fun u v => (u - 1) * v + 1) rfl
  rw [e]
  apply not_cg_small (Nat.succ_pos _)
  have h2 := two_ab_lt hv.1 hu.2.2 hv.2.2 hp
  have h3 : (u - 1) * v + 1 ≤ u * v := by
    obtain ⟨k, hk⟩ := Nat.le.dest hu.1
    rw [← hk, ChainSums.nadd_sub_cancel_left]
    lin [k, v] using hv.1
  exact Nat.lt_of_le_of_lt h3 (Nat.lt_of_le_of_lt (by lin [u, v] using Nat.zero_le (u * v)) h2)
theorem safe_ABi {p u v : Nat} {v' : Int} (hp : 8 ≤ p) (hu : SafeLbl p u) (hv : SafeLbl p v)
    (hinv : Cg (p : Int) ((v : Int) * v') 1) : ¬ Cg (p : Int) (det ptE (ptA u) (ptB v')) 0 := by
  rw [det_EAB]
  intro h
  have h1 := cg_scale (v : Int) h
  rw [zmul_zero] at h1
  have e : (v : Int) * (1 - (1 - (u : Int)) * v') = (v : Int) - (1 - (u : Int)) * ((v : Int) * v') :=
    ring3 (v : Int) (u : Int) v' (fun v u v' => v * (1 - (1 - u) * v')) (fun v u v' => v - (1 - u) * (v * v')) rfl
  rw [e] at h1
  have h2 : Cg (p : Int) ((v : Int) - (1 - (u : Int)) * ((v : Int) * v')) ((v : Int) - (1 - (u : Int)) * 1) :=
    cg_add (cg_refl _ _) (cg_symm (cg_symm (cg_neg (cg_scale (1 - (u : Int)) hinv))))
  have h3 := cg_trans (cg_symm h2) h1
  have e2 : (v : Int) - (1 - (u : Int)) * 1 = (((u - 1) + v : Nat) : Int) := by
    rw [Int.natCast_add, ← zcast_pred hu.1]
    exact ring2 (u : Int) (v : Int) (fun u v => v - (1 - u) * 1) (fun u v => u - 1 + v) rfl
  rw [e2] at h3
  apply not_cg_small (Nat.lt_of_lt_of_le (Nat.zero_lt_one) (Nat.le_trans hv.1 (Nat.le_add_left v _))) _ h3
  have h4 := two_ab_lt hv.1 hu.2.2 hv.2.2 hp
  obtain ⟨k, hk⟩ := Nat.le.dest hu.1
  obtain ⟨l, hl⟩ := Nat.le.dest hv.1
  rw [← hk, ChainSums.nadd_sub_cancel_left]
  rw [← hk, ← hl] at h4
  rw [← hl]
  lin [k, l, p] using h4
where
  cg_neg {m a b : Int} (h : Cg m a b) : Cg m (-a) (-b) := by
    have := cg_scale (-1) h
    have e1 : ∀ x : Int, (-1 : Int) * x = -x := fun x => ChainSums.ring1 x (fun x => -1 * x) (fun x => -x) rfl
    rw [e1, e1] at this; exact this
theorem safe_AC {p u w : Nat} (hp : 8 ≤ p) (hu : SafeLbl p u) (hw : SafeLbl p w) :
    ¬ Cg (p : Int) (det ptE (ptA u) (ptC w)) 0 := by
  rw [det_EAC]
  have e : (u : Int) - 1 = ((u - 1 : Nat) : Int) := zcast_pred hu.1
  have e2 : ((u : Int) - 1) * (w : Int) + (u : Int) = (((u - 1) * w + u : Nat) : Int) := by
    rw [Int.natCast_add, Int.natCast_mul, ← e]
  rw [e2]
  apply not_cg_small_neg (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hu.1 (Nat.le_add_left u _)))
  have h2 := two_ab_lt hw.1 hu.2.2 hw.2.2 hp
  obtain ⟨k, hk⟩ := Nat.le.dest hu.1
  obtain ⟨l, hl⟩ := Nat.le.dest hw.1
  rw [← hk, ChainSums.nadd_sub_cancel_left]
  rw [← hk, ← hl] at h2
  rw [← hl]
  lin [k, l, p] using h2
theorem odd_succ_even {w : Nat} (h : w % 2 = 1) : ¬ (w + 1) % 2 = 1 := by
  intro h'
  obtain ⟨q, hq⟩ := ChainSums.mod_spec w 2
  rw [h] at hq
  have : (w + 1) % 2 = 0 := ChainSums.mod_eq_of (q := q + 1) (by rw [hq]; nring [q]) (by decide)
  rw [this] at h'; exact Nat.noConfusion h'
theorem safe_BC {p v w : Nat} (hv : SafeLbl p v) (hw : SafeLbl p w) :
    ¬ Cg (p : Int) (det ptE (ptB v) (ptC w)) 0 := by
  rw [det_EBC]
  have hvp := lt_p_of_safe hv
  have hwp := lt_p_of_safe hw
  cases Nat.lt_or_ge w v with
  | inr hle =>
    obtain ⟨d, hd⟩ := Nat.le.dest hle
    have hw' : (w : Int) = (v : Int) + (d : Int) := by rw [← hd, Int.natCast_add]
    have e : (w : Int) - (v : Int) + 1 = ((d + 1 : Nat) : Int) := by
      rw [hw', Int.natCast_add]
      exact ring2 (v : Int) (d : Int) (fun v d => v + d - v + 1) (fun _ d => d + 1) rfl
    rw [e]
    apply not_cg_small (Nat.succ_pos d)
    rw [← hd] at hwp
    lin [v, d, p] using hwp, hv.1
  | inl hlt =>
    obtain ⟨d, hd⟩ := Nat.le.dest hlt
    cases d with
    | zero =>
      have : (w + 1) % 2 = 1 := by rw [hd]; exact hv.2.1
      exact absurd this (odd_succ_even hw.2.1)
    | succ d =>
      have hd2 : w + 1 + (d + 1) = v := hd
      have hv' : (v : Int) = (w : Int) + ((1 : Nat) : Int) + ((d : Int) + ((1 : Nat) : Int)) := by
        rw [← hd2, Int.natCast_add, Int.natCast_add, Int.natCast_add]
      have e : (w : Int) - (v : Int) + 1 = -((d + 1 : Nat) : Int) := by
        rw [hv', Int.natCast_add]
        exact ring2 (w : Int) (d : Int) (fun w d => w - (w + 1 + (d + 1)) + 1) (fun _ d => -(d + 1)) rfl
      rw [e]
      apply not_cg_small_neg (Nat.succ_pos d)
      rw [← hd2] at hvp
      lin [w, d, p] using hvp
theorem safe_BiC {p v w : Nat} {v' : Int} (hp : 8 ≤ p) (hv : SafeLbl p v) (hw : SafeLbl p w)
    (hinv : Cg (p : Int) ((v : Int) * v') 1) : ¬ Cg (p : Int) (det ptE (ptB v') (ptC w)) 0 := by
  rw [det_EBC]
  intro h
  have h1 := cg_scale (v : Int) h
  rw [zmul_zero] at h1
  have e : (v : Int) * ((w : Int) - v' + 1) = (v : Int) * (w : Int) + (v : Int) - (v : Int) * v' :=
    ring3 (v : Int) (w : Int) v' (fun v w v' => v * (w - v' + 1)) (fun v w v' => v * w + v - v * v') rfl
  rw [e] at h1
  have h2 : Cg (p : Int) ((v : Int) * (w : Int) + (v : Int) - (v : Int) * v') ((v : Int) * (w : Int) + (v : Int) - 1) := by
    have := cg_add (cg_refl (p : Int) ((v : Int) * (w : Int) + (v : Int))) (safe_ABi.cg_neg hinv)
    rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at this; exact this
  have h3 := cg_trans (cg_symm h2) h1
  obtain ⟨k, hk⟩ := Nat.le.dest hv.1
  have hv' : (v : Int) = ((1 : Nat) : Int) + (k : Int) := by rw [← hk, Int.natCast_add]
  have hr : ((k * w + w + k : Nat) : Int) = (k : Int) * (w : Int) + (w : Int) + (k : Int) := by
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul]
  have e2 : (v : Int) * (w : Int) + (v : Int) - 1 = ((k * w + w + k : Nat) : Int) := by
    rw [hv', hr]
    exact ring2 (k : Int) (w : Int) (fun k w => (1 + k) * w + (1 + k) - 1) (fun k w => k * w + w + k) rfl
  rw [e2] at h3
  refine not_cg_small ?_ ?_ h3
  · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one hw.1) (Nat.le_trans (Nat.le_add_left w _) (Nat.le_add_right _ k))
  · have h4 := two_ab_lt hw.1 hv.2.2 hw.2.2 hp
    rw [← hk] at h4
    have hkw : k ≤ k * w := le_mul_of_pos_right k hw.1
    lin [k, w, p] using h4, hkw
theorem diff_ne {p x x' : Nat} (hx : x < p) (hx' : x' < p) (hne : x ≠ x') :
    ¬ Cg (p : Int) ((x : Int) - (x' : Int)) 0 := by
  cases Nat.lt_or_ge x x' with
  | inl hlt =>
    obtain ⟨d, hd⟩ := Nat.le.dest hlt
    have hd2 : x + 1 + d = x' := hd
    have hx2 : (x' : Int) = (x : Int) + ((1 : Nat) : Int) + (d : Int) := by
      rw [← hd2, Int.natCast_add, Int.natCast_add]
    have e : (x : Int) - (x' : Int) = -((d + 1 : Nat) : Int) := by
      rw [hx2, Int.natCast_add]
      exact ring2 (x : Int) (d : Int) (fun x d => x - (x + 1 + d)) (fun _ d => -(d + 1)) rfl
    rw [e]
    apply not_cg_small_neg (Nat.succ_pos d)
    rw [← hd2] at hx'
    lin [x, d, p] using hx'
  | inr hge =>
    obtain ⟨d, hd⟩ := Nat.le.dest hge
    cases d with
    | zero => exact absurd (hd.symm.trans (Nat.add_zero x')) hne
    | succ d =>
      have hx2 : (x : Int) = (x' : Int) + ((d : Int) + ((1 : Nat) : Int)) := by
        rw [← hd, Int.natCast_add, Int.natCast_add]
      have e : (x : Int) - (x' : Int) = ((d + 1 : Nat) : Int) := by
        rw [hx2, Int.natCast_add]
        exact ring2 (x' : Int) (d : Int) (fun a d => a + (d + 1) - a) (fun _ d => d + 1) rfl
      rw [e]
      apply not_cg_small (Nat.succ_pos d)
      rw [← hd] at hx
      lin [x', d, p] using hx
theorem safe_AA {p u u' : Nat} (hu : SafeLbl p u) (hu' : SafeLbl p u') (hne : u ≠ u') :
    ¬ Cg (p : Int) (det ptE (ptA u) (ptA u')) 0 := by
  rw [det_EAA]; exact diff_ne (lt_p_of_safe hu) (lt_p_of_safe hu') hne
theorem safe_BB {p v v' : Nat} (hv : SafeLbl p v) (hv' : SafeLbl p v') (hne : v ≠ v') :
    ¬ Cg (p : Int) (det ptE (ptB v) (ptB v')) 0 := by
  rw [det_EBB]; exact diff_ne (lt_p_of_safe hv) (lt_p_of_safe hv') hne
theorem safe_CC {p w w' : Nat} (hw : SafeLbl p w) (hw' : SafeLbl p w') (hne : w ≠ w') :
    ¬ Cg (p : Int) (det ptE (ptC w) (ptC w')) 0 := by
  rw [det_ECC]; exact diff_ne (lt_p_of_safe hw) (lt_p_of_safe hw') hne
theorem safe_BiBi {p u v : Nat} {u' v' : Int} (hu : SafeLbl p u) (hv : SafeLbl p v) (hne : u ≠ v)
    (hiu : Cg (p : Int) ((u : Int) * u') 1) (hiv : Cg (p : Int) ((v : Int) * v') 1) :
    ¬ Cg (p : Int) (det ptE (ptB u') (ptB v')) 0 := by
  rw [det_EBB]
  intro h
  have h1 := cg_scale ((u : Int) * (v : Int)) h
  rw [zmul_zero] at h1
  have e : (u : Int) * (v : Int) * (u' - v') = (v : Int) * ((u : Int) * u') - (u : Int) * ((v : Int) * v') :=
    ring4 (u : Int) (v : Int) u' v' (fun u v u' v' => u * v * (u' - v')) (fun u v u' v' => v * (u * u') - u * (v * v')) rfl
  rw [e] at h1
  have h2 : Cg (p : Int) ((v : Int) * ((u : Int) * u') - (u : Int) * ((v : Int) * v')) ((v : Int) * 1 - (u : Int) * 1) := by
    have := cg_add (cg_scale (v : Int) hiu) (safe_ABi.cg_neg (cg_scale (u : Int) hiv))
    rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at this; exact this
  have h3 := cg_trans (cg_symm h2) h1
  rw [zmul_one, zmul_one] at h3
  exact diff_ne (lt_p_of_safe hv) (lt_p_of_safe hu) (fun e => hne e.symm) h3
theorem safe_BBi {p u v : Nat} {v' : Int} (hp : 8 ≤ p) (hu : SafeLbl p u) (hv : SafeLbl p v) (hne : u * v ≠ 1)
    (hiv : Cg (p : Int) ((v : Int) * v') 1) : ¬ Cg (p : Int) (det ptE (ptB u) (ptB v')) 0 := by
  rw [det_EBB]
  intro h
  have h1 := cg_scale (v : Int) h
  rw [zmul_zero] at h1
  have e : (v : Int) * ((u : Int) - v') = (u : Int) * (v : Int) - (v : Int) * v' :=
    ring3 (u : Int) (v : Int) v' (fun u v v' => v * (u - v')) (fun u v v' => u * v - v * v') rfl
  rw [e] at h1
  have h2 : Cg (p : Int) ((u : Int) * (v : Int) - (v : Int) * v') ((u : Int) * (v : Int) - 1) := by
    have := cg_add (cg_refl (p : Int) ((u : Int) * (v : Int))) (safe_ABi.cg_neg hiv)
    rw [← Int.sub_eq_add_neg, ← Int.sub_eq_add_neg] at this; exact this
  have h3 := cg_trans (cg_symm h2) h1
  have huv : 1 ≤ u * v := one_le_mul hu.1 hv.1
  have huv2 : 2 ≤ u * v := Nat.lt_of_le_of_ne huv (fun e => hne e.symm)
  obtain ⟨d, hd⟩ := Nat.le.dest huv2
  have e2 : (u : Int) * (v : Int) - 1 = ((d + 1 : Nat) : Int) := by
    rw [← Int.natCast_mul, ← hd, Int.natCast_add, Int.natCast_add]
    exact ring1'' (d : Int)
  rw [e2] at h3
  refine not_cg_small (Nat.succ_pos d) ?_ h3
  have h4 := two_ab_lt hv.1 hu.2.2 hv.2.2 hp
  have h5 : 2 + d < p := by rw [hd]; exact Nat.lt_of_le_of_lt (by lin [u, v] using Nat.zero_le (u * v)) h4
  lin [d, p] using h5
where
  ring1'' (d : Int) : ((2 : Nat) : Int) + d - 1 = d + ((1 : Nat) : Int) :=
    ChainSums.ring1 d (fun d => 2 + d - 1) (fun d => d + 1) rfl
structure Row where
  i : Nat
  j : Nat
  k : Nat
  w : Int
def rowDet (v : Nat → V3) (r : Row) : Int := det (v r.i) (v r.j) (v r.k)
def gradRow (v : Nat → V3) (r : Row) (t : Nat) : V3 :=
  vadd (vadd (bif Nat.beq r.i t then smul r.w (cross (v r.j) (v r.k)) else v0)
    (bif Nat.beq r.j t then smul r.w (cross (v r.k) (v r.i)) else v0))
    (bif Nat.beq r.k t then smul r.w (cross (v r.i) (v r.j)) else v0)
def grad (v : Nat → V3) : List Row → Nat → V3
  | [], _ => v0
  | r :: rs, t => vadd (gradRow v r t) (grad v rs t)
def totW (v : Nat → V3) (p : Int) : List Row → Int
  | [] => 0
  | r :: rs => r.w * (rowDet v r / p) + totW v p rs
def dvI (p a : Int) : Bool := decide (a = p * (a / p))
def dvV (p : Int) (a : V3) : Bool := dvI p a.x && (dvI p a.y && dvI p a.z)
def rowsOK (v : Nat → V3) (p : Int) (n : Nat) : List Row → Bool
  | [] => true
  | r :: rs => (Nat.blt r.i n && (Nat.blt r.j n && (Nat.blt r.k n && dvI p (rowDet v r)))) && rowsOK v p n rs
def mentions (r : Row) (t : Nat) : Bool := Nat.beq r.i t || (Nat.beq r.j t || Nat.beq r.k t)
def filt : List Row → Nat → List Row
  | [], _ => []
  | r :: rs, t => bif mentions r t then r :: filt rs t else filt rs t
def gradOK (v : Nat → V3) (p : Int) (rows : List Row) : Nat → Bool
  | 0 => true
  | t + 1 => gradOK v p rows t && dvV p (grad v (filt rows t) t)
def remOK (p : Nat) (T : Int) : Bool :=
  decide (T = (p : Int) * (T / (p : Int)) + (((T % (p : Int)).toNat : Nat) : Int)) &&
    (Nat.blt 0 (T % (p : Int)).toNat && Nat.blt (T % (p : Int)).toNat p)
def certOK (p : Nat) (v : Nat → V3) (n : Nat) (rows : List Row) : Bool :=
  rowsOK v p n rows && (gradOK v p rows n && remOK p (totW v p rows))
def liftV (p : Int) (lam : Nat → Int) (h : Nat → V3) (v : Nat → V3) (t : Nat) : V3 :=
  vadd (smul (lam t) (v t)) (smul p (h t))
theorem dvI_spec {p a : Int} (h : dvI p a = true) : a = p * (a / p) := of_decide_eq_true h
theorem remOK_spec {p : Nat} {T : Int} (h : remOK p T = true) : ¬ Cg (p : Int) T 0 := by
  have h1 := of_decide_eq_true (band_left h)
  have h2 := blt_lt (band_left (band_right h))
  have h3 := blt_lt (band_right (band_right h))
  generalize T / (p : Int) = q at h1
  generalize (T % (p : Int)).toNat = r at h1 h2 h3
  intro hc
  obtain ⟨k, hk⟩ := hc
  rw [zsub_zero, h1] at hk
  apply not_cg_small h2 h3
  refine ⟨k - q, ?_⟩
  rw [zsub_zero]
  have e : (r : Int) = (p : Int) * q + (r : Int) - (p : Int) * q :=
    ring3 (r : Int) (p : Int) q (fun r p q => r) (fun r p q => p * q + r - p * q) rfl
  rw [e, hk]
  exact ring3 (p : Int) k q (fun p k q => p * k - p * q) (fun p k q => p * (k - q)) rfl
theorem dot_v0 (a : V3) : dot a v0 = 0 :=
  ring3 a.x a.y a.z (fun x y z => x * 0 + y * 0 + z * 0) (fun _ _ _ => 0) rfl
theorem dot_vadd (a b c : V3) : dot a (vadd b c) = dot a b + dot a c := by
  have := ringE (env [a.x, a.y, a.z, b.x, b.y, b.z, c.x, c.y, c.z])
    (dotE (varV 0) (vaddE (varV 3) (varV 6))) (dotE (varV 0) (varV 3) + dotE (varV 0) (varV 6)) (by decide +kernel)
  exact this
theorem dot_smul (a b : V3) (k : Int) : dot a (smul k b) = k * dot a b := by
  have := ringE (env [a.x, a.y, a.z, b.x, b.y, b.z, k])
    (dotE (varV 0) (smulE (.v 6) (varV 3))) (.v 6 * dotE (varV 0) (varV 3)) (by decide +kernel)
  exact this
theorem dot_smul_left (a b : V3) (k : Int) : dot (smul k a) b = k * dot a b := by
  have := ringE (env [a.x, a.y, a.z, b.x, b.y, b.z, k])
    (dotE (smulE (.v 6) (varV 0)) (varV 3)) (.v 6 * dotE (varV 0) (varV 3)) (by decide +kernel)
  exact this
theorem dot_bif (a x : V3) (b : Bool) : dot a (bif b then x else v0) = ChainSums.ind b * dot a x := by
  cases b with
  | true => show dot a x = 1 * dot a x; rw [Int.one_mul]
  | false => show dot a v0 = 0 * dot a x; rw [dot_v0, zzero_mul]
theorem sum_gradRow (v : Nat → V3) (hh : Nat → V3) (r : Row) {n : Nat} (hi : r.i < n) (hj : r.j < n) (hk : r.k < n) :
    ChainSums.S n (fun t => dot (hh t) (gradRow v r t))
      = r.w * (dot (hh r.i) (cross (v r.j) (v r.k)) + dot (hh r.j) (cross (v r.k) (v r.i))
          + dot (hh r.k) (cross (v r.i) (v r.j))) := by
  have e : ∀ t, dot (hh t) (gradRow v r t)
      = ChainSums.ind (Nat.beq r.i t) * (r.w * dot (hh t) (cross (v r.j) (v r.k)))
        + ChainSums.ind (Nat.beq r.j t) * (r.w * dot (hh t) (cross (v r.k) (v r.i)))
        + ChainSums.ind (Nat.beq r.k t) * (r.w * dot (hh t) (cross (v r.i) (v r.j))) := by
    intro t
    unfold gradRow
    rw [dot_vadd, dot_vadd, dot_bif, dot_bif, dot_bif, dot_smul, dot_smul, dot_smul]
  rw [ChainSums.S_congr (fun t _ => e t), ChainSums.S_add, ChainSums.S_add, ChainSums.S_beq hi, ChainSums.S_beq hj,
    ChainSums.S_beq hk, ← zmul_add, ← zmul_add]
def linW (v : Nat → V3) (hh : Nat → V3) : List Row → Int
  | [] => 0
  | r :: rs => r.w * (dot (hh r.i) (cross (v r.j) (v r.k)) + dot (hh r.j) (cross (v r.k) (v r.i))
      + dot (hh r.k) (cross (v r.i) (v r.j))) + linW v hh rs
theorem rowsOK_cons {v : Nat → V3} {p : Int} {n : Nat} {r : Row} {rs : List Row} (h : rowsOK v p n (r :: rs) = true) :
    r.i < n ∧ r.j < n ∧ r.k < n ∧ rowDet v r = p * (rowDet v r / p) ∧ rowsOK v p n rs = true := by
  have a := band_left h
  exact ⟨blt_lt (band_left a), blt_lt (band_left (band_right a)), blt_lt (band_left (band_right (band_right a))),
    dvI_spec (band_right (band_right (band_right a))), band_right h⟩
theorem sum_grad (v : Nat → V3) (hh : Nat → V3) (p : Int) (n : Nat) : ∀ rows : List Row, rowsOK v p n rows = true →
    ChainSums.S n (fun t => dot (hh t) (grad v rows t)) = linW v hh rows
  | [], _ => ChainSums.S_eq_zero (fun t _ => dot_v0 (hh t))
  | r :: rs, h => by
    obtain ⟨hi, hj, hk, _, hrs⟩ := rowsOK_cons h
    show ChainSums.S n (fun t => dot (hh t) (vadd (gradRow v r t) (grad v rs t))) = _ + linW v hh rs
    rw [ChainSums.S_congr (fun t _ => dot_vadd (hh t) _ _), ChainSums.S_add, sum_gradRow v hh r hi hj hk,
      sum_grad v hh p n rs hrs]
theorem zero_vadd (a : V3) : vadd v0 a = a := by
  show (⟨0 + a.x, 0 + a.y, 0 + a.z⟩ : V3) = a
  rw [zzero_add, zzero_add, zzero_add]
theorem gradRow_zero (v : Nat → V3) (r : Row) (t : Nat) (h : mentions r t = false) :
    gradRow v r t = v0 := by
  have h1 := bor_false_left h
  have h2 := bor_false_left (bor_false_right h)
  have h3 := bor_false_right (bor_false_right h)
  show vadd (vadd (bif Nat.beq r.i t then _ else v0) (bif Nat.beq r.j t then _ else v0))
    (bif Nat.beq r.k t then _ else v0) = v0
  rw [h1, h2, h3]
  show (⟨0 + 0 + 0, 0 + 0 + 0, 0 + 0 + 0⟩ : V3) = v0
  rw [zadd_zero, zadd_zero]
  rfl
theorem filt_cons_true {r : Row} {t : Nat} (rs : List Row) (h : mentions r t = true) :
    filt (r :: rs) t = r :: filt rs t := by
  show (bif mentions r t then r :: filt rs t else filt rs t) = _
  rw [h]; rfl
theorem filt_cons_false {r : Row} {t : Nat} (rs : List Row) (h : mentions r t = false) :
    filt (r :: rs) t = filt rs t := by
  show (bif mentions r t then r :: filt rs t else filt rs t) = _
  rw [h]; rfl
theorem grad_filt (v : Nat → V3) (t : Nat) : ∀ rows : List Row,
    grad v (filt rows t) t = grad v rows t
  | [] => rfl
  | r :: rs => by
    show grad v (filt (r :: rs) t) t = vadd (gradRow v r t) (grad v rs t)
    cases h : mentions r t with
    | true =>
      rw [filt_cons_true rs h]
      show vadd (gradRow v r t) (grad v (filt rs t) t) = vadd (gradRow v r t) (grad v rs t)
      rw [grad_filt v t rs]
    | false =>
      rw [filt_cons_false rs h, grad_filt v t rs, gradRow_zero v r t h, zero_vadd]
theorem gradOK_spec {v : Nat → V3} {p : Int} {rows : List Row} : ∀ {n : Nat}, gradOK v p rows n = true →
    ∀ t, t < n → dvV p (grad v rows t) = true
  | 0, _, t, ht => absurd ht (Nat.not_lt_zero t)
  | n + 1, h, t, ht => by
    cases lt_or_eq_of_le' (Nat.le_of_lt_succ ht) with
    | inl hl => exact gradOK_spec (band_left h) t hl
    | inr he => rw [he, ← grad_filt v n rows]; exact band_right h
theorem cg_dot_of_dvV {p : Int} {a : V3} (h : dvV p a = true) (b : V3) : Cg p (dot b a) 0 := by
  obtain ⟨qx, hx⟩ : ∃ q, a.x = p * q := ⟨_, dvI_spec (band_left h)⟩
  obtain ⟨qy, hy⟩ : ∃ q, a.y = p * q := ⟨_, dvI_spec (band_left (band_right h))⟩
  obtain ⟨qz, hz⟩ : ∃ q, a.z = p * q := ⟨_, dvI_spec (band_right (band_right h))⟩
  refine ⟨b.x * qx + b.y * qy + b.z * qz, ?_⟩
  rw [zsub_zero]
  show b.x * a.x + b.y * a.y + b.z * a.z = _
  rw [hx, hy, hz]
  have := ringE (env [b.x, b.y, b.z, qx, qy, qz, p])
    (.v 0 * (.v 6 * .v 3) + .v 1 * (.v 6 * .v 4) + .v 2 * (.v 6 * .v 5))
    (.v 6 * (.v 0 * .v 3 + .v 1 * .v 4 + .v 2 * .v 5)) (by decide +kernel)
  exact this
theorem cg_S_zero {P : Int} : ∀ {n : Nat} {f : Nat → Int}, (∀ t, t < n → Cg P (f t) 0) → Cg P (ChainSums.S n f) 0
  | 0, _, _ => cg_refl P 0
  | n + 1, f, h => by
    show Cg P (ChainSums.S n f + f n) 0
    have := cg_add (cg_S_zero (fun t ht => h t (Nat.lt_succ_of_lt ht))) (h n (Nat.lt_succ_self n))
    rw [zadd_zero] at this; exact this
theorem cg_div_p {P Z Y : Int} (hP : P ≠ 0) (h : Cg (P * P) (P * Z + P * P * Y) 0) : Cg P Z 0 := by
  obtain ⟨k, hk⟩ := h
  rw [zsub_zero] at hk
  refine ⟨k - Y, ?_⟩
  rw [zsub_zero]
  apply zmul_left_cancel hP
  have e1 : P * Z = P * Z + P * P * Y - P * P * Y :=
    ring3 P Z Y (fun P Z _ => P * Z) (fun P Z Y => P * Z + P * P * Y - P * P * Y) rfl
  rw [e1, hk]
  exact ring3 P k Y (fun P k Y => P * P * k - P * P * Y) (fun P k Y => P * (P * (k - Y))) rfl
theorem row_alg {P l1 l2 l3 m1 m2 m3 D A B C Y : Int} (hP : P ≠ 0)
    (e1 : Cg P (l1 * m1) 1) (e2 : Cg P (l2 * m2) 1) (e3 : Cg P (l3 * m3) 1)
    (h : Cg (P * P) (l1 * l2 * l3 * (P * D) + P * (l2 * l3 * A + l1 * l3 * B + l1 * l2 * C) + P * P * Y) 0) :
    Cg P (D + (m1 * A + m2 * B + m3 * C)) 0 := by
  have e : l1 * l2 * l3 * (P * D) + P * (l2 * l3 * A + l1 * l3 * B + l1 * l2 * C) + P * P * Y
      = P * (l1 * l2 * l3 * D + (l2 * l3 * A + l1 * l3 * B + l1 * l2 * C)) + P * P * Y := by
    have hr := ringE (env [P, l1, l2, l3, D, A, B, C, Y])
      (.v 1 * .v 2 * .v 3 * (.v 0 * .v 4) + .v 0 * (.v 2 * .v 3 * .v 5 + .v 1 * .v 3 * .v 6 + .v 1 * .v 2 * .v 7)
        + .v 0 * .v 0 * .v 8)
      (.v 0 * (.v 1 * .v 2 * .v 3 * .v 4 + (.v 2 * .v 3 * .v 5 + .v 1 * .v 3 * .v 6 + .v 1 * .v 2 * .v 7))
        + .v 0 * .v 0 * .v 8) (by decide +kernel)
    exact hr
  rw [e] at h
  have h1 := cg_scale (m1 * m2 * m3) (cg_div_p hP h)
  rw [zmul_zero] at h1
  have e' : m1 * m2 * m3 * (l1 * l2 * l3 * D + (l2 * l3 * A + l1 * l3 * B + l1 * l2 * C))
      = (l1 * m1) * (l2 * m2) * (l3 * m3) * D + m1 * ((l2 * m2) * (l3 * m3)) * A
        + m2 * ((l1 * m1) * (l3 * m3)) * B + m3 * ((l1 * m1) * (l2 * m2)) * C := by
    have hr := ringE (env [l1, l2, l3, m1, m2, m3, D, A, B, C])
      (.v 3 * .v 4 * .v 5 * (.v 0 * .v 1 * .v 2 * .v 6 + (.v 1 * .v 2 * .v 7 + .v 0 * .v 2 * .v 8 + .v 0 * .v 1 * .v 9)))
      ((.v 0 * .v 3) * (.v 1 * .v 4) * (.v 2 * .v 5) * .v 6 + .v 3 * ((.v 1 * .v 4) * (.v 2 * .v 5)) * .v 7
        + .v 4 * ((.v 0 * .v 3) * (.v 2 * .v 5)) * .v 8 + .v 5 * ((.v 0 * .v 3) * (.v 1 * .v 4)) * .v 9)
      (by decide +kernel)
    exact hr
  rw [e'] at h1
  have c := cg_add (cg_add (cg_add (cg_mul (cg_mul (cg_mul e1 e2) e3) (cg_refl P D))
      (cg_mul (cg_mul (cg_refl P m1) (cg_mul e2 e3)) (cg_refl P A)))
      (cg_mul (cg_mul (cg_refl P m2) (cg_mul e1 e3)) (cg_refl P B)))
      (cg_mul (cg_mul (cg_refl P m3) (cg_mul e1 e2)) (cg_refl P C))
  have h2 := cg_trans (cg_symm c) h1
  have e2' : (1 : Int) * 1 * 1 * D + m1 * (1 * 1) * A + m2 * (1 * 1) * B + m3 * (1 * 1) * C
      = D + (m1 * A + m2 * B + m3 * C) := by
    have hr := ringE (env [D, m1, A, m2, B, m3, C])
      (1 * 1 * 1 * .v 0 + .v 1 * (1 * 1) * .v 2 + .v 3 * (1 * 1) * .v 4 + .v 5 * (1 * 1) * .v 6)
      (.v 0 + (.v 1 * .v 2 + .v 3 * .v 4 + .v 5 * .v 6)) (by decide +kernel)
    exact hr
  rw [e2'] at h2
  exact h2
theorem row_step {P : Int} (hP : P ≠ 0) (a b c ha hb hc : V3) (l1 l2 l3 m1 m2 m3 D : Int)
    (hD : det a b c = P * D) (e1 : Cg P (l1 * m1) 1) (e2 : Cg P (l2 * m2) 1) (e3 : Cg P (l3 * m3) 1)
    (h : Cg (P * P) (det (vadd (smul l1 a) (smul P ha)) (vadd (smul l2 b) (smul P hb))
      (vadd (smul l3 c) (smul P hc))) 0) :
    Cg P (D + (dot (smul m1 ha) (cross b c) + dot (smul m2 hb) (cross c a) + dot (smul m3 hc) (cross a b))) 0 := by
  rw [det_lift_expand, hD] at h
  rw [dot_smul_left, dot_smul_left, dot_smul_left]
  exact row_alg hP e1 e2 e3 h
theorem comb {P w D G T L : Int} (h1 : Cg P (D + G) 0) (h2 : Cg P (T + L) 0) : Cg P (w * D + T + (w * G + L)) 0 := by
  have := cg_add (cg_scale w h1) h2
  rw [zmul_zero, zadd_zero] at this
  have e : w * D + T + (w * G + L) = w * (D + G) + (T + L) :=
    ring5 w D T G L (fun w D T G L => w * D + T + (w * G + L)) (fun w D T G L => w * (D + G) + (T + L)) rfl
  rw [e]; exact this
theorem rows_cg {P : Int} (hP : P ≠ 0) (v : Nat → V3) (n : Nat) (lam mu : Nat → Int) (hh : Nat → V3)
    (hmu : ∀ t, t < n → Cg P (lam t * mu t) 1) :
    ∀ rows : List Row, rowsOK v P n rows = true →
      (∀ r, r ∈ rows → Cg (P * P) (det (liftV P lam hh v r.i) (liftV P lam hh v r.j) (liftV P lam hh v r.k)) 0) →
      Cg P (totW v P rows + linW v (fun t => smul (mu t) (hh t)) rows) 0
  | [], _, _ => cg_of_eq (zadd_zero 0)
  | r :: rs, hok, hall => by
    obtain ⟨hi, hj, hk, hD, hrs⟩ := rowsOK_cons hok
    have h1 := row_step hP (v r.i) (v r.j) (v r.k) (hh r.i) (hh r.j) (hh r.k) (lam r.i) (lam r.j) (lam r.k)
      (mu r.i) (mu r.j) (mu r.k) (rowDet v r / P) hD (hmu _ hi) (hmu _ hj) (hmu _ hk) (hall r (List.Mem.head _))
    have h2 := rows_cg hP v n lam mu hh hmu rs hrs (fun r' hr' => hall r' (List.Mem.tail _ hr'))
    show Cg P (r.w * (rowDet v r / P) + totW v P rs
      + (r.w * (dot (smul (mu r.i) (hh r.i)) (cross (v r.j) (v r.k)) + dot (smul (mu r.j) (hh r.j)) (cross (v r.k) (v r.i))
        + dot (smul (mu r.k) (hh r.k)) (cross (v r.i) (v r.j))) + linW v (fun t => smul (mu t) (hh t)) rs)) 0
    exact comb h1 h2
theorem remOK_pos {p : Nat} {T : Int} (h : remOK p T = true) : 0 < p :=
  Nat.lt_trans (blt_lt (band_left (band_right h))) (blt_lt (band_right (band_right h)))
theorem no_lift {p : Nat} {v : Nat → V3} {n : Nat} {rows : List Row} (hc : certOK p v n rows = true)
    (lam mu : Nat → Int) (hh : Nat → V3) (hmu : ∀ t, t < n → Cg (p : Int) (lam t * mu t) 1) :
    ¬ (∀ r, r ∈ rows → Cg ((p : Int) * (p : Int))
        (det (liftV p lam hh v r.i) (liftV p lam hh v r.j) (liftV p lam hh v r.k)) 0) := by
  intro hall
  have hrows := band_left hc
  have hgrad := band_left (band_right hc)
  have hrem := band_right (band_right hc)
  have hp := remOK_pos hrem
  have hP : (p : Int) ≠ 0 := by
    intro e
    have e' : p = 0 := Int.ofNat.inj e
    rw [e'] at hp; exact Nat.lt_irrefl 0 hp
  have h1 := rows_cg hP v n lam mu hh hmu rows hrows hall
  rw [← sum_grad v _ p n rows hrows] at h1
  have h2 : Cg (p : Int) (ChainSums.S n (fun t => dot (smul (mu t) (hh t)) (grad v rows t))) 0 :=
    cg_S_zero (fun t ht => cg_dot_of_dvV (gradOK_spec hgrad t ht) _)
  have h3 := cg_trans (cg_add (cg_refl (p : Int) (totW v p rows)) (cg_symm h2)) h1
  rw [zadd_zero] at h3
  exact remOK_spec hrem h3
end PositiveChain
