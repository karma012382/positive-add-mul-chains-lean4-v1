import PositiveChain.Chains
import PositiveChain.Plane0
import PositiveChain.Plane1
import PositiveChain.Plane2
import PositiveChain.Plane3
import PositiveChain.Plane4
import PositiveChain.Plane5
import PositiveChain.Plane6
import PositiveChain.Plane7
import PositiveChain.Pair
set_option genInjectivity false
set_option genCtorIdx false
set_option maxRecDepth 8000
namespace PositiveChain
theorem ch0_row_bound : ∀ i, i < adds ch0 →
    4 * mono i (rsOf ch0).g (fun j => (rsOf ch0).rp i j + (rsOf ch0).rn i j)
      ≤ (rsOf ch0).g i * (rsOf ch0).g i :=
  fact7_row_bound ch0
theorem ch0_decode :
    out ch0 = mono (adds ch0) (regenG (rsOf ch0).rp (rsOf ch0).rn (adds ch0)) ((rsOf ch0).ex ch0.length) :=
  fact7_decode ch0
theorem ch0_gen_le : ∀ i, i < adds ch0 → (rsOf ch0).g i ≤ out ch0 :=
  fact7_gen_le_out ch0_spec.1 ch0_spec.2.1
theorem ch0_prune :
    WF (prune ch0) ∧ usedAll (prune ch0) = true ∧ out (prune ch0) = out ch0 ∧
      adds (prune ch0) ≤ adds ch0 ∧ (prune ch0).length ≤ ch0.length ∧
      ∀ k, k ≤ (prune ch0).length → getv (vals (prune ch0)) k ≤ out ch0 :=
  prune_spec ch0_spec.1
theorem descent_16 : ∃ U n' : Nat, Odd1 U ∧ U ≤ 2 ^ 4 ∧ 2 ^ 16 + 1 = 2 ^ 2 * n' + U ∧ 1 ≤ n' :=
  descent (j := 1) ⟨2 ^ 15, by decide +kernel⟩ (by decide +kernel)
theorem descent_35 : ∃ U n' : Nat, Odd1 U ∧ U ≤ 2 ^ 4 ∧ 2 ^ 35 + 1 = 2 ^ 2 * n' + U ∧ 1 ≤ n' :=
  descent (j := 1) ⟨2 ^ 34, by decide +kernel⟩ (by decide +kernel)
theorem descent_64 : ∃ U n' : Nat, Odd1 U ∧ U ≤ 2 ^ 16 ∧ 2 ^ 64 + 1 = 2 ^ 4 * n' + U ∧ 1 ≤ n' :=
  descent (j := 3) ⟨2 ^ 63, by decide +kernel⟩ (by decide +kernel)
theorem descent_129 : ∃ U n' : Nat, Odd1 U ∧ U ≤ 2 ^ 25 ∧ 2 ^ 129 + 1 = 2 ^ 5 * n' + U ∧ 1 ≤ n' :=
  descent (j := 4) ⟨2 ^ 128, by decide +kernel⟩ (by decide +kernel)
theorem descent_255 : ∃ U n' : Nat, Odd1 U ∧ U ≤ 2 ^ 49 ∧ 2 ^ 255 + 1 = 2 ^ 7 * n' + U ∧ 1 ≤ n' :=
  descent (j := 6) ⟨2 ^ 254, by decide +kernel⟩ (by decide +kernel)
theorem descent_511 : ∃ U n' : Nat, Odd1 U ∧ U ≤ 2 ^ 121 ∧ 2 ^ 511 + 1 = 2 ^ 11 * n' + U ∧ 1 ≤ n' :=
  descent (j := 10) ⟨2 ^ 510, by decide +kernel⟩ (by decide +kernel)
theorem descent_1023 : ∃ U n' : Nat, Odd1 U ∧ U ≤ 2 ^ 225 ∧ 2 ^ 1023 + 1 = 2 ^ 15 * n' + U ∧ 1 ≤ n' :=
  descent (j := 14) ⟨2 ^ 1022, by decide +kernel⟩ (by decide +kernel)
theorem ball_23 : ball 2 3 = 25 := by decide +kernel
theorem ball_35 : ball 3 5 = 231 := by decide +kernel
theorem ball_44 : ball 4 4 = 321 := by decide +kernel
theorem ball_35_both : (ballL 3 5).length = 231 ∧ 231 ≤ 2 ^ 3 * ChainNat.choose (5 + 3) 3 := by
  refine ⟨?_, by decide +kernel⟩
  rw [ballL_length, ball_35]
end PositiveChain
