import Lake
open Lake DSL

package «legalize-es» where

@[default_target]
lean_lib LegalizeEs where

lean_exe «legalize-check» where
  root := `Main

lean_exe «legalize-et» where
  root := `EtTool
