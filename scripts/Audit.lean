module

import all EconProof.Definitions
import all EconProof.Lemmas
import all EconProof.Wedge
import all EconProof.Barrier
import all EconProof.Escape
import all EconProof.Atoms
import all EconProof.Dichotomy
import all EconProof.Tail
import all EconProof.Probes
import all EconProof.Law
import all EconProof.Regular
import all EconProof.Light
import all EconProof.Noise
import all EconProof.Heavy
import all EconProof.Prop3
import all Solution
meta import Lean

#print axioms HolmstromRefutations.L04.L04_C12_false
#print axioms HolmstromRefutations.R1.R1_false
#print axioms HolmstromRefutations.H79.R3_conc_false
#print axioms HolmstromRefutations.P3.P3_false
#print axioms HolmstromRefutations.P3.R4_P_conc_false

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `Solution || (`EconProof).isPrefixOf m then
      unless env.header.imports.any (fun i => i.module == m && i.importAll) do
        throwError "Missing private inventory for {m}"
      for c in data.constNames do
        for ax in ← collectAxioms c do
          unless allowed.contains ax do throwError "{c} assumes {ax}"
      count := count + 1
      logInfo m!"Checked {data.constNames.size} declarations in {m}"
  unless count == 16 do throwError "Expected sixteen solution modules"
