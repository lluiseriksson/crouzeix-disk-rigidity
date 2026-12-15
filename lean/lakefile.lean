import Lake
open Lake DSL

package crouzeixRigidity where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib CrouzeixRigidity where
  roots := #[`CrouzeixRigidity]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]