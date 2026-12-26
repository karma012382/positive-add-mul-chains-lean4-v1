import PositiveChain.Lift
set_option genInjectivity false
set_option genCtorIdx false
namespace PositiveChain
open ChainSums (zadd_zero zmul_zero zzero_mul zmul_one zsub_self ring2 ring3 ringE env)
def hf : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => hf n + 1
def lone : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => lone n
theorem hf_lone : ∀ n, 2 * hf n + lone n = n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    have h : 2 * hf n + lone n = n := hf_lone n
    show 2 * (hf n + 1) + lone n = n + 2
    generalize hf n = a at h ⊢
    generalize lone n = b at h ⊢
    rw [← h]
    nring [a, b]
theorem lone_le_one : ∀ n, lone n ≤ 1
  | 0 => Nat.zero_le 1
  | 1 => Nat.le_refl 1
  | n + 2 => lone_le_one n
theorem sumF_const (c : Nat) : ∀ N, sumF (fun _ => c) N = N * c
  | 0 => by show (0 : Nat) = 0 * c; rw [Nat.zero_mul]
  | N + 1 => by
    show sumF (fun _ => c) N + c = (N + 1) * c
    rw [sumF_const c N, Nat.succ_mul]
def pairM (nu : Nat → Nat) (D : Nat) : Nat := sumF (fun e => hf (nu e)) D
def loneU (nu : Nat → Nat) (D : Nat) : Nat := sumF (fun e => lone (nu e)) D
theorem pair_split (nu : Nat → Nat) : ∀ D, 2 * pairM nu D + loneU nu D = sumF nu D
  | 0 => rfl
  | D + 1 => by
    have h1 : 2 * sumF (fun e => hf (nu e)) D + sumF (fun e => lone (nu e)) D = sumF nu D :=
      pair_split nu D
    have h2 := hf_lone (nu D)
    show 2 * (sumF (fun e => hf (nu e)) D + hf (nu D))
      + (sumF (fun e => lone (nu e)) D + lone (nu D)) = sumF nu D + nu D
    generalize sumF (fun e => hf (nu e)) D = A at h1 ⊢
    generalize sumF (fun e => lone (nu e)) D = B at h1 ⊢
    generalize hf (nu D) = a at h2 ⊢
    generalize lone (nu D) = b at h2 ⊢
    rw [← h1, ← h2]
    nring [A, B, a, b]
theorem pippenger_MU {nu : Nat → Nat} {D R T : Nat} (h : sumF nu D ≤ R * T) :
    2 * pairM nu D + loneU nu D ≤ R * T := by
  rw [pair_split]; exact h
theorem loneU_le (nu : Nat → Nat) (D : Nat) : loneU nu D ≤ D := by
  have h := sumF_mono (f := fun e => lone (nu e)) (g := fun _ => 1) (fun e => lone_le_one (nu e)) D
  rw [sumF_const 1 D, Nat.mul_one] at h
  exact h
theorem loneU_groups (nug : Nat → Nat → Nat) (D H : Nat) :
    sumF (fun g => loneU (nug g) D) H ≤ H * D := by
  have h := sumF_mono (f := fun g => loneU (nug g) D) (g := fun _ => D)
    (fun g => loneU_le (nug g) D) H
  rw [sumF_const D H] at h
  exact h
theorem add_mul' (a b c : Nat) : (a + b) * c = a * c + b * c := by nring [a, b, c]
theorem group_pairs {c : Nat} {r : Nat → Nat} : ∀ {H : Nat}, (∀ g, g < H → r g ≤ c) →
    sumF (fun g => r g * (r g - 1)) H ≤ sumF r H * (c - 1)
  | 0, _ => by show (0 : Nat) ≤ 0 * (c - 1); rw [Nat.zero_mul]; exact Nat.le_refl 0
  | H + 1, h => by
    show sumF (fun g => r g * (r g - 1)) H + r H * (r H - 1) ≤ (sumF r H + r H) * (c - 1)
    rw [add_mul']
    exact Nat.add_le_add (group_pairs (fun g hg => h g (Nat.lt_succ_of_lt hg)))
      (Nat.mul_le_mul_left (r H) (Nat.sub_le_sub_right (h H (Nat.lt_succ_self H)) 1))
theorem ceil_exists {H : Nat} (hH : 1 ≤ H) : ∀ R, ∃ c, R ≤ H * c ∧ H * (c - 1) ≤ R
  | 0 => ⟨0, Nat.le_refl 0, Nat.zero_le _⟩
  | R + 1 => by
    obtain ⟨c, h1, h2⟩ := ceil_exists hH R
    cases Nat.lt_or_ge (H * c) (R + 1) with
    | inr hge => exact ⟨c, hge, Nat.le_trans h2 (Nat.le_succ R)⟩
    | inl hlt =>
      refine ⟨c + 1, ?_, ?_⟩
      · show R + 1 ≤ H * (c + 1)
        rw [Nat.mul_succ]
        exact Nat.add_le_add h1 hH
      · show H * (c + 1 - 1) ≤ R + 1
        rw [Nat.succ_sub_succ]
        exact Nat.le_trans (Nat.le_of_lt_succ hlt) (Nat.le_succ R)
theorem pair_F_bound {H F R c : Nat} (hF : 2 * F ≤ R * (c - 1)) (hc : H * (c - 1) ≤ R) :
    2 * (H * F) ≤ R * R := by
  have h1 : H * (2 * F) ≤ H * (R * (c - 1)) := Nat.mul_le_mul_left H hF
  have h2 : R * (H * (c - 1)) ≤ R * R := Nat.mul_le_mul_left R hc
  have e1 : H * (2 * F) = 2 * (H * F) := by nring [H, F]
  have e2 : H * (R * (c - 1)) = R * (H * (c - 1)) := by nring [H, R, c - 1]
  rw [e1, e2] at h1
  exact Nat.le_trans h1 h2
theorem pw_le {q : Nat} (hq : 1 ≤ q) {m n : Nat} (h : m ≤ n) : q ^ m ≤ q ^ n := by
  obtain ⟨d, hd⟩ := Nat.le.dest h
  rw [← hd, pw_add]
  exact le_mul_of_pos_right _ (pw_pos hq d)
theorem two_pow_pos (i : Nat) : 1 ≤ 2 ^ i := pw_pos (by decide) i
def Odd1 (n : Nat) : Prop := ∃ k, n = 2 * k + 1
theorem int_parity : ∀ t : Int, ∃ q, t = 2 * q ∨ t = 2 * q + 1
  | Int.ofNat n => by
    obtain ⟨q, hq⟩ := ChainSums.mod_spec n 2
    have hr : n % 2 < 2 := Nat.mod_lt n (by decide)
    cases Nat.lt_succ_iff_lt_or_eq.mp hr with
    | inr he =>
      refine ⟨(q : Int), Or.inr ?_⟩
      show ((n : Nat) : Int) = 2 * (q : Int) + 1
      rw [hq, he, Int.natCast_add, Int.natCast_mul]; rfl
    | inl hl =>
      have he : n % 2 = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hl) (Nat.zero_le _)
      refine ⟨(q : Int), Or.inl ?_⟩
      show ((n : Nat) : Int) = 2 * (q : Int)
      rw [hq, he, Nat.add_zero, Int.natCast_mul]; rfl
  | Int.negSucc n => by
    obtain ⟨q, hq⟩ := ChainSums.mod_spec n 2
    have hr : n % 2 < 2 := Nat.mod_lt n (by decide)
    have hn : Int.negSucc n = -((n : Int) + 1) := Int.negSucc_eq n
    cases Nat.lt_succ_iff_lt_or_eq.mp hr with
    | inr he =>
      refine ⟨-((q : Int) + 1), Or.inl ?_⟩
      rw [hn]
      have hq' : (n : Int) = 2 * (q : Int) + 1 := by
        rw [hq, he, Int.natCast_add, Int.natCast_mul]; rfl
      rw [hq']
      exact ring2 (q : Int) 0 (fun q _ => -(2 * q + 1 + 1)) (fun q _ => 2 * -(q + 1)) rfl
    | inl hl =>
      have he : n % 2 = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hl) (Nat.zero_le _)
      refine ⟨-((q : Int) + 1), Or.inr ?_⟩
      rw [hn]
      have hq' : (n : Int) = 2 * (q : Int) := by
        rw [hq, he, Nat.add_zero, Int.natCast_mul]; rfl
      rw [hq']
      exact ring2 (q : Int) 0 (fun q _ => -(2 * q + 1)) (fun q _ => 2 * -(q + 1) + 1) rfl
theorem cast_pow2 (i : Nat) : (((2 : Nat) ^ (i + 1) : Nat) : Int) = (((2 : Nat) ^ i : Nat) : Int) * 2 := by
  show (((2 : Nat) ^ i * 2 : Nat) : Int) = _
  rw [Int.natCast_mul]; rfl
theorem bitfix (i : Nat) {U m : Nat} (hodd : Odd1 U)
    (h : Cg (((2 : Nat) ^ (i + 1) : Nat) : Int) (U : Int) (m : Int)) :
    ∃ U' : Nat, Odd1 U' ∧ U ≤ U' ∧ U' ≤ U * (1 + 2 ^ (i + 1))
      ∧ Cg (((2 : Nat) ^ (i + 2) : Nat) : Int) (U' : Int) (m : Int) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨q, hq⟩ := int_parity t
  cases hq with
  | inl he =>
    refine ⟨U, ⟨k, hk⟩, Nat.le_refl U, le_mul_of_pos_right U (Nat.le_add_right 1 _), q, ?_⟩
    rw [ht, he, cast_pow2 (i + 1)]
    exact ring2 (((2 : Nat) ^ (i + 1) : Nat) : Int) q (fun P q => P * (2 * q)) (fun P q => P * 2 * q) rfl
  | inr he =>
    refine ⟨U * (1 + 2 ^ (i + 1)), ⟨k + (2 * k + 1) * 2 ^ i, ?_⟩, le_mul_of_pos_right U (Nat.le_add_right 1 _),
      Nat.le_refl _, q + k + 1, ?_⟩
    · rw [hk]
      show (2 * k + 1) * (1 + 2 ^ i * 2) = 2 * (k + (2 * k + 1) * 2 ^ i) + 1
      nring [k, 2 ^ i]
    · have hc : ((U * (1 + 2 ^ (i + 1)) : Nat) : Int)
          = (U : Int) + (U : Int) * ((2 : Nat) ^ (i + 1) : Nat) := by
        rw [Int.natCast_mul, Int.natCast_add]
        show (U : Int) * (1 + (((2 : Nat) ^ (i + 1) : Nat) : Int)) = _
        exact ring2 (U : Int) ((((2 : Nat) ^ (i + 1) : Nat) : Int))
          (fun U P => U * (1 + P)) (fun U P => U + U * P) rfl
      have hU : (U : Int) = 2 * (k : Int) + 1 := by
        rw [hk, Int.natCast_add, Int.natCast_mul]; rfl
      rw [hc, cast_pow2 (i + 1)]
      have e1 : (U : Int) + (U : Int) * (((2 : Nat) ^ (i + 1) : Nat) : Int) - (m : Int)
          = ((U : Int) - (m : Int)) + (U : Int) * (((2 : Nat) ^ (i + 1) : Nat) : Int) :=
        ring3 (U : Int) (m : Int) ((((2 : Nat) ^ (i + 1) : Nat) : Int))
          (fun U m P => U + U * P - m) (fun U m P => U - m + U * P) rfl
      rw [e1, ht, he, hU]
      exact ring3 ((((2 : Nat) ^ (i + 1) : Nat) : Int)) q (k : Int)
        (fun P q k => P * (2 * q + 1) + (2 * k + 1) * P) (fun P q k => P * 2 * (q + k + 1))
        (by decide +kernel)
def qprod : Nat → Nat
  | 0 => 1
  | i + 1 => qprod i * (1 + 2 ^ (i + 1))
theorem qprod_le : ∀ j, qprod j ≤ 2 ^ ((j + 1) * (j + 1))
  | 0 => by decide
  | j + 1 => by
    show qprod j * (1 + 2 ^ (j + 1)) ≤ 2 ^ ((j + 2) * (j + 2))
    have h1 : 1 + 2 ^ (j + 1) ≤ 2 ^ (j + 2) := by
      show 1 + 2 ^ (j + 1) ≤ 2 ^ (j + 1) * 2
      have := two_pow_pos (j + 1)
      lin [2 ^ (j + 1)] using this
    have h2 : qprod j * (1 + 2 ^ (j + 1)) ≤ 2 ^ ((j + 1) * (j + 1)) * 2 ^ (j + 2) :=
      Nat.mul_le_mul (qprod_le j) h1
    rw [← pw_add] at h2
    exact Nat.le_trans h2 (pw_le (by decide) (by lin [j]))
theorem greedy {m : Nat} (hm : Odd1 m) : ∀ j, ∃ U : Nat, Odd1 U ∧ U ≤ qprod j
    ∧ Cg ((((2 : Nat) ^ (j + 1)) : Nat) : Int) (U : Int) (m : Int)
  | 0 => by
    obtain ⟨k, hk⟩ := hm
    have hmc : (m : Int) = 2 * (k : Int) + 1 := by rw [hk, Int.natCast_add, Int.natCast_mul]; rfl
    refine ⟨1, ⟨0, rfl⟩, Nat.le_refl 1, -(k : Int), ?_⟩
    rw [hmc]
    show (1 : Int) - (2 * (k : Int) + 1) = (2 : Int) * -(k : Int)
    exact ring2 (k : Int) 0 (fun k _ => 1 - (2 * k + 1)) (fun k _ => 2 * -k) rfl
  | j + 1 => by
    obtain ⟨U, hodd, hle, hcg⟩ := greedy hm j
    obtain ⟨U', hodd', _, hub, hcg'⟩ := bitfix j hodd hcg
    exact ⟨U', hodd', Nat.le_trans hub (Nat.mul_le_mul_right _ hle), hcg'⟩
theorem descent {m j : Nat} (hm : Odd1 m) (hbig : 2 ^ ((j + 1) * (j + 1)) + 2 ^ (j + 1) ≤ m) :
    ∃ U n' : Nat, Odd1 U ∧ U ≤ 2 ^ ((j + 1) * (j + 1)) ∧ m = 2 ^ (j + 1) * n' + U ∧ 1 ≤ n' := by
  obtain ⟨U, hodd, hle, hcg⟩ := greedy hm j
  have hU : U ≤ 2 ^ ((j + 1) * (j + 1)) := Nat.le_trans hle (qprod_le j)
  have hUm : U ≤ m := Nat.le_trans hU (Nat.le_trans (Nat.le_add_right _ _) hbig)
  obtain ⟨d, hd⟩ := Nat.le.dest hUm
  obtain ⟨t, ht⟩ := hcg
  have hmc : (m : Int) = (U : Int) + (d : Int) := by rw [← hd, Int.natCast_add]
  have hdc : Cg ((((2 : Nat) ^ (j + 1)) : Nat) : Int) ((d : Nat) : Int) 0 := by
    refine ⟨-t, ?_⟩
    rw [zsub_zero]
    have e : (d : Int) = -((U : Int) - (m : Int)) := by
      rw [hmc]
      exact ring2 (U : Int) (d : Int) (fun _ d => d) (fun U d => -(U - (U + d))) rfl
    rw [e, ht]
    exact ring2 ((((2 : Nat) ^ (j + 1)) : Nat) : Int) t (fun P t => -(P * t)) (fun P t => P * -t) rfl
  obtain ⟨n', hn'⟩ := dv_of_cg_nat (two_pow_pos (j + 1)) hdc
  refine ⟨U, n', hodd, hU, ?_, ?_⟩
  · rw [← hd, ← hn']; exact Nat.add_comm U d
  · cases n' with
    | succ n'' => exact Nat.succ_le_succ (Nat.zero_le n'')
    | zero =>
      rw [Nat.mul_zero] at hn'
      have hdU : m = U := by rw [← hd, hn', Nat.add_zero]
      have h1 : 2 ^ ((j + 1) * (j + 1)) + 2 ^ (j + 1) ≤ 2 ^ ((j + 1) * (j + 1)) := by
        rw [hdU] at hbig; exact Nat.le_trans hbig hU
      have hlt : 2 ^ ((j + 1) * (j + 1)) < 2 ^ ((j + 1) * (j + 1)) + 2 ^ (j + 1) := by
        have := two_pow_pos (j + 1)
        lin [2 ^ ((j + 1) * (j + 1)), 2 ^ (j + 1)] using this
      exact absurd (Nat.lt_of_lt_of_le hlt h1) (Nat.lt_irrefl _)
end PositiveChain
