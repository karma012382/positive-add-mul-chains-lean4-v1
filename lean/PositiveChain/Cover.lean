import PositiveChain.Count
set_option genInjectivity false
set_option genCtorIdx false
namespace PositiveChain
open ChainSums (nbeq_refl nbeq_eq band_left band_right band_intro nsub_add_cancel nadd_sub_cancel)
theorem sumF_congr {f g : Nat → Nat} : ∀ {T : Nat}, (∀ b, b < T → f b = g b) → sumF f T = sumF g T
  | 0, _ => rfl
  | T + 1, h => by
    show sumF f T + f T = sumF g T + g T
    rw [sumF_congr (fun b hb => h b (Nat.lt_succ_of_lt hb)), h T (Nat.lt_succ_self T)]
theorem sumF_add (f g : Nat → Nat) : ∀ T, sumF (fun b => f b + g b) T = sumF f T + sumF g T
  | 0 => rfl
  | T + 1 => by
    show sumF (fun b => f b + g b) T + (f T + g T) = sumF f T + f T + (sumF g T + g T)
    rw [sumF_add f g T]; nring [sumF f T, sumF g T, f T, g T]
theorem sumF_mul_right (c : Nat) (f : Nat → Nat) (T : Nat) : sumF (fun b => f b * c) T = sumF f T * c := by
  rw [Nat.mul_comm, ← sumF_mul]; exact sumF_congr (fun b _ => Nat.mul_comm _ _)
theorem sumF_zero : ∀ T, sumF (fun _ => 0) T = 0
  | 0 => rfl
  | T + 1 => by show sumF (fun _ => 0) T + 0 = 0; rw [sumF_zero T]
theorem sumF_swap (F : Nat → Nat → Nat) (N : Nat) : ∀ M,
    sumF (fun u => sumF (fun x => F u x) N) M = sumF (fun x => sumF (fun u => F u x) M) N
  | 0 => (sumF_zero N).symm
  | M + 1 => by
    show sumF (fun u => sumF (fun x => F u x) N) M + sumF (fun x => F M x) N
      = sumF (fun x => sumF (fun u => F u x) M + F M x) N
    rw [sumF_swap F N M, sumF_add]
theorem sumF_delta {r : Nat} (g : Nat → Nat) : ∀ {N : Nat}, r < N →
    sumF (fun y => bif Nat.beq r y then g y else 0) N = g r
  | 0, h => absurd h (Nat.not_lt_zero r)
  | N + 1, h => by
    show sumF (fun y => bif Nat.beq r y then g y else 0) N + (bif Nat.beq r N then g N else 0) = g r
    cases lt_or_eq_of_le' (Nat.le_of_lt_succ h) with
    | inl hl =>
      rw [sumF_delta g hl, beq_false_of_ne (ne_of_lt' hl)]; rfl
    | inr he =>
      rw [he, nbeq_refl]
      show sumF (fun y => bif Nat.beq N y then g y else 0) N + g N = g N
      rw [sumF_congr (g := fun _ => 0) (fun y hy => by rw [beq_false_of_ne (ne_of_gt' hy)]; rfl), sumF_zero,
        Nat.zero_add]
theorem sum_bij {N : Nat} {σ τ : Nat → Nat} (hσ : ∀ u, u < N → σ u < N) (hτ : ∀ y, y < N → τ y < N)
    (h1 : ∀ u, u < N → τ (σ u) = u) (h2 : ∀ y, y < N → σ (τ y) = y) (g : Nat → Nat) :
    sumF (fun u => g (σ u)) N = sumF g N := by
  have e1 : sumF (fun u => g (σ u)) N
      = sumF (fun u => sumF (fun y => bif Nat.beq (σ u) y then g y else 0) N) N :=
    sumF_congr (fun u hu => (sumF_delta g (hσ u hu)).symm)
  rw [e1, sumF_swap]
  apply sumF_congr
  intro y hy
  have e2 : ∀ u, u < N → (bif Nat.beq (σ u) y then g y else 0) = bif Nat.beq (τ y) u then g y else 0 := by
    intro u hu
    cases hb : Nat.beq (σ u) y with
    | true =>
      have e := nbeq_eq hb
      have e' : τ y = u := by rw [← e, h1 u hu]
      rw [e', nbeq_refl]
    | false =>
      have ne := beq_false_ne hb
      have ne' : τ y ≠ u := fun e => ne (by rw [← e, h2 y hy])
      rw [beq_false_of_ne ne']
  rw [sumF_congr e2]
  exact sumF_delta (fun _ => g y) (hτ y hy)
structure FinGroup (N : Nat) where
  mul : Nat → Nat → Nat
  e : Nat
  inv : Nat → Nat
  mul_lt : ∀ a b, a < N → b < N → mul a b < N
  e_lt : e < N
  inv_lt : ∀ a, a < N → inv a < N
  assoc : ∀ a b c, a < N → b < N → c < N → mul (mul a b) c = mul a (mul b c)
  e_mul : ∀ a, a < N → mul e a = a
  mul_e : ∀ a, a < N → mul a e = a
  inv_mul : ∀ a, a < N → mul (inv a) a = e
  mul_inv : ∀ a, a < N → mul a (inv a) = e
def cntB (N : Nat) (p : Nat → Bool) : Nat := sumF (fun x => bif p x then 1 else 0) N
def expand {N : Nat} (G : FinGroup N) (A : Nat → Bool) (u : Nat) : Nat → Bool :=
  fun x => A x || A (G.mul (G.inv u) x)
def unc (N : Nat) (A : Nat → Bool) : Nat := cntB N (fun x => !A x)
theorem expand_spec {N : Nat} (G : FinGroup N) (A : Nat → Bool) {u x : Nat} (hu : u < N) (hx : x < N) :
    expand G A u x = true ↔ (A x = true ∨ ∃ a, a < N ∧ A a = true ∧ x = G.mul u a) := by
  constructor
  · intro h
    cases bor_cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 =>
      refine Or.inr ⟨G.mul (G.inv u) x, G.mul_lt _ _ (G.inv_lt u hu) hx, h2, ?_⟩
      rw [← G.assoc _ _ _ hu (G.inv_lt u hu) hx, G.mul_inv u hu, G.e_mul x hx]
  · intro h
    cases h with
    | inl h1 => show (A x || _) = true; rw [h1]; rfl
    | inr h2 =>
      obtain ⟨a, ha, hA, hxa⟩ := h2
      show (A x || A (G.mul (G.inv u) x)) = true
      rw [hxa, ← G.assoc _ _ _ (G.inv_lt u hu) hu ha, G.inv_mul u hu, G.e_mul a ha, hA]
      cases A (G.mul u a) <;> rfl
theorem bnot_or (a b : Bool) : (bif !(a || b) then 1 else 0) = (bif !b then 1 else 0) * (bif !a then 1 else 0) := by
  cases a <;> cases b <;> rfl
theorem er_double_count {N : Nat} (G : FinGroup N) (A : Nat → Bool) :
    sumF (fun u => unc N (expand G A u)) N = unc N A * unc N A := by
  have step1 : ∀ u, u < N → unc N (expand G A u)
      = sumF (fun c => (bif !A (G.mul u c) then 1 else 0) * (bif !A c then 1 else 0)) N := by
    intro u hu
    show sumF (fun x => bif !(A x || A (G.mul (G.inv u) x)) then 1 else 0) N = _
    rw [← sum_bij (σ := fun c => G.mul u c) (τ := fun x => G.mul (G.inv u) x)
      (fun c hc => G.mul_lt _ _ hu hc) (fun x hx => G.mul_lt _ _ (G.inv_lt u hu) hx)
      (fun c hc => by
        show G.mul (G.inv u) (G.mul u c) = c
        rw [← G.assoc _ _ _ (G.inv_lt u hu) hu hc, G.inv_mul u hu, G.e_mul c hc])
      (fun x hx => by
        show G.mul u (G.mul (G.inv u) x) = x
        rw [← G.assoc _ _ _ hu (G.inv_lt u hu) hx, G.mul_inv u hu, G.e_mul x hx])]
    apply sumF_congr
    intro c hc
    show (bif !(A (G.mul u c) || A (G.mul (G.inv u) (G.mul u c))) then 1 else 0) = _
    rw [← G.assoc _ _ _ (G.inv_lt u hu) hu hc, G.inv_mul u hu, G.e_mul c hc, bnot_or, Nat.mul_comm]
  rw [sumF_congr step1, sumF_swap]
  have step2 : ∀ c, c < N →
      sumF (fun u => (bif !A (G.mul u c) then 1 else 0) * (bif !A c then 1 else 0)) N
        = unc N A * (bif !A c then 1 else 0) := by
    intro c hc
    rw [sumF_mul_right]
    congr 1
    exact sum_bij (σ := fun u => G.mul u c) (τ := fun y => G.mul y (G.inv c))
      (fun u hu => G.mul_lt _ _ hu hc) (fun y hy => G.mul_lt _ _ hy (G.inv_lt c hc))
      (fun u hu => by
        show G.mul (G.mul u c) (G.inv c) = u
        rw [G.assoc _ _ _ hu hc (G.inv_lt c hc), G.mul_inv c hc, G.mul_e u hu])
      (fun y hy => by
        show G.mul (G.mul y (G.inv c)) c = y
        rw [G.assoc _ _ _ hy (G.inv_lt c hc) hc, G.inv_mul c hc, G.mul_e y hy])
      (fun y => bif !A y then 1 else 0)
  rw [sumF_congr step2, sumF_mul]
  rfl
theorem exists_or_all (p : Nat → Bool) : ∀ N, (∃ u, u < N ∧ p u = true) ∨ (∀ u, u < N → p u = false)
  | 0 => Or.inr (fun u h => absurd h (Nat.not_lt_zero u))
  | N + 1 => by
    cases exists_or_all p N with
    | inl h => obtain ⟨u, hu, hp⟩ := h; exact Or.inl ⟨u, Nat.lt_succ_of_lt hu, hp⟩
    | inr h =>
      cases hp : p N with
      | true => exact Or.inl ⟨N, Nat.lt_succ_self N, hp⟩
      | false =>
        refine Or.inr (fun u hu => ?_)
        cases lt_or_eq_of_le' (Nat.le_of_lt_succ hu) with
        | inl hl => exact h u hl
        | inr he => rw [he]; exact hp
theorem sumF_ge_const {f : Nat → Nat} {c : Nat} : ∀ {N : Nat}, (∀ u, u < N → c ≤ f u) → N * c ≤ sumF f N
  | 0, _ => by rw [Nat.zero_mul]; exact Nat.le_refl 0
  | N + 1, h => by
    show (N + 1) * c ≤ sumF f N + f N
    rw [Nat.succ_mul]
    exact Nat.add_le_add (sumF_ge_const (fun u hu => h u (Nat.lt_succ_of_lt hu))) (h N (Nat.lt_succ_self N))
theorem exists_le_avg {N M : Nat} {f : Nat → Nat} (hN : 0 < N) (h : sumF f N = M) :
    ∃ u, u < N ∧ f u * N ≤ M := by
  cases exists_or_all (fun u => Nat.ble (f u * N) M) N with
  | inl hx =>
    obtain ⟨u, hu, hp⟩ := hx
    exact ⟨u, hu, Nat.le_of_ble_eq_true hp⟩
  | inr hall =>
    have hgt : ∀ u, u < N → M + 1 ≤ f u * N := by
      intro u hu
      have := hall u hu
      cases Nat.lt_or_ge M (f u * N) with
      | inl hl => exact hl
      | inr hg => rw [Nat.ble_eq_true_of_le hg] at this; exact Bool.noConfusion this
    have hs := sumF_ge_const hgt
    rw [sumF_mul_right, h] at hs
    have : N * (M + 1) ≤ N * M := by rw [Nat.mul_comm N M]; exact hs
    rw [Nat.mul_succ] at this
    exact absurd this (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hN))
theorem er_step {N : Nat} (G : FinGroup N) (A : Nat → Bool) :
    ∃ u, u < N ∧ unc N (expand G A u) * N ≤ unc N A * unc N A :=
  exists_le_avg (Nat.lt_of_le_of_lt (Nat.zero_le _) G.e_lt) (er_double_count G A)
def iterE {N : Nat} (G : FinGroup N) : (Nat → Bool) → List Nat → (Nat → Bool)
  | A, [] => A
  | A, u :: us => iterE G (expand G A u) us
theorem pow_le_pow_l {a b : Nat} (h : a ≤ b) : ∀ k, a ^ k ≤ b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_pow_l h k) h
theorem mul_pow' (a b : Nat) : ∀ k, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => by
    show (a * b) ^ k * (a * b) = a ^ k * a * (b ^ k * b)
    rw [mul_pow' a b k]; nring [a ^ k, b ^ k, a, b]
theorem er_iter {N : Nat} (G : FinGroup N) : ∀ (m : Nat) (A : Nat → Bool),
    ∃ us : List Nat, us.length = m ∧ (∀ u, u ∈ us → u < N) ∧
      unc N (iterE G A us) * N ^ (2 ^ m) ≤ unc N A ^ (2 ^ m) * N
  | 0, A => by
    refine ⟨[], rfl, ?_, ?_⟩
    · intro u h; exact nomatch h
    · show unc N A * N ^ 1 ≤ unc N A ^ 1 * N
      rw [pw_one, pw_one]; exact Nat.le_refl _
  | m + 1, A => by
    obtain ⟨u, hu, hstep⟩ := er_step G A
    obtain ⟨us, hlen, hmem, hih⟩ := er_iter G m (expand G A u)
    refine ⟨u :: us, by rw [← hlen]; rfl, ?_, ?_⟩
    · intro v hv
      cases hv with
      | head => exact hu
      | tail _ h => exact hmem v h
    · show unc N (iterE G (expand G A u) us) * N ^ (2 ^ m * 2) ≤ unc N A ^ (2 ^ m * 2) * N
      generalize unc N (iterE G (expand G A u) us) = f at hih ⊢
      generalize unc N (expand G A u) = a at hih hstep
      generalize unc N A = c at hstep ⊢
      generalize 2 ^ m = K at hih ⊢
      have e2 : K * 2 = K + K := Nat.mul_two K
      rw [e2, pw_add, pw_add]
      have h1 : (a * N) ^ K ≤ (c * c) ^ K := pow_le_pow_l hstep K
      rw [mul_pow', mul_pow'] at h1
      have h2 : f * N ^ K * N ^ K ≤ a ^ K * N * N ^ K := Nat.mul_le_mul_right _ hih
      have h3 : a ^ K * N * N ^ K = a ^ K * N ^ K * N := by nring [a ^ K, N, N ^ K]
      have h4 : a ^ K * N ^ K * N ≤ c ^ K * c ^ K * N := Nat.mul_le_mul_right _ h1
      have h5 : f * (N ^ K * N ^ K) = f * N ^ K * N ^ K := (ChainNat.mul_assoc _ _ _).symm
      rw [h5]
      exact Nat.le_trans h2 (h3 ▸ h4)
theorem er_cover {N : Nat} (G : FinGroup N) (A : Nat → Bool) (m : Nat)
    (h : unc N A ^ (2 ^ m) * N < N ^ (2 ^ m)) :
    ∃ us : List Nat, us.length = m ∧ (∀ u, u ∈ us → u < N) ∧ ∀ x, x < N → iterE G A us x = true := by
  obtain ⟨us, hlen, hmem, hb⟩ := er_iter G m A
  refine ⟨us, hlen, hmem, ?_⟩
  have h0 : unc N (iterE G A us) = 0 := by
    cases hz : unc N (iterE G A us) with
    | zero => rfl
    | succ k =>
      rw [hz] at hb
      have : N ^ (2 ^ m) ≤ (k + 1) * N ^ (2 ^ m) := le_mul_of_pos_left _ (Nat.succ_pos k)
      exact absurd (Nat.lt_of_lt_of_le h (Nat.le_trans this hb)) (Nat.lt_irrefl _)
  intro x hx
  cases hA : iterE G A us x with
  | true => rfl
  | false =>
    have hpos : 0 < unc N (iterE G A us) := by
      have := sumF_pos (f := fun y => bif !iterE G A us y then 1 else 0) hx (by show (bif !iterE G A us x then 1 else 0) ≥ 1; rw [hA]; exact Nat.le_refl 1)
      exact this
    rw [h0] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
where
  sumF_pos {f : Nat → Nat} {x : Nat} : ∀ {N : Nat}, x < N → f x ≥ 1 → 0 < sumF f N
    | 0, h, _ => absurd h (Nat.not_lt_zero x)
    | N + 1, h, hf => by
      show 0 < sumF f N + f N
      cases lt_or_eq_of_le' (Nat.le_of_lt_succ h) with
      | inl hl => exact Nat.lt_of_lt_of_le (sumF_pos hl hf) (Nat.le_add_right _ _)
      | inr he => rw [← he]; exact Nat.lt_of_lt_of_le hf (Nat.le_add_left _ _)
end PositiveChain
