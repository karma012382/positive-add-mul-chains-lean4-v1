import PositiveChain.Basic
set_option genInjectivity false
set_option genCtorIdx false
namespace PositiveChain
open ChainSums (band_left band_right nbeq_eq)
theorem chain_spec {c : List Op} {A N L : Nat}
    (h : (wfFrom c 1 && (usedAll c && (Nat.beq (adds c) A && Nat.beq (out c) N))) = true)
    (hl : c.length = L) :
    WF c ∧ usedAll c = true ∧ adds c = A ∧ out c = N ∧ c.length = L :=
  ⟨band_left h, band_left (band_right h), nbeq_eq (band_left (band_right (band_right h))),
    nbeq_eq (band_right (band_right (band_right h))), hl⟩
def sumLen : List (List Op) → Nat
  | [] => 0
  | c :: l => c.length + sumLen l
def sumAdds : List (List Op) → Nat
  | [] => 0
  | c :: l => adds c + sumAdds l
end PositiveChain
