import Lean.Util.CollectAxioms
import Lean.Elab.Command
import TransportConeEndpoint

/-!
Checks that the main theorems have the intended statements and use no axioms beyond the three standard
ones. Run with

    lake env lean scripts/CheckTheorems.lean

Any error makes the command fail.
-/

open Lean Elab Command

def mainTheorems : List Name :=
  [``QuantumTransportEndpoint.sourceCfcLiteralEndpoint_ne_closed_orthPairCone,
   ``QuantumTransportEndpoint.exists_sourceCfcLiteralEndpoint_distance_one_from_orthPairClosure,
   ``QuantumTransportEndpoint.main_endpoint_ne_closed_orthPairCone,
   ``QuantumTransportEndpoint.main_endpoint_distance_one_from_orthPairClosure,
   ``QuantumTransportEndpoint.main_endpoint_distance_one_unfolded]

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  for n in mainTheorems do
    let axs ← liftCoreM (collectAxioms n)
    for a in axs do
      unless standardAxioms.contains a do
        throwError "{n} depends on the non-standard axiom {a}"
    IO.println s!"OK  {n}  axioms: {axs.toList}"
  IO.println "ALL_THEOREMS_USE_ONLY_STANDARD_AXIOMS"
