import Lake
open Lake DSL

package father where

lean_lib Father where
  srcDir := "."

@[default_target]
lean_exe father where
  root := `Main

lean_exe father_evidence where
  root := `EvidenceMain

lean_exe father_tests where
  root := `Tests

lean_exe father_composition where
  root := `CompositionMain

lean_exe father_composition_tests where
  root := `CompositionTests

lean_exe father_bounded_tests where
  root := `BoundedTests

lean_exe father_dag_tests where
  root := `DAGTests

lean_exe father_reuse_fixture where
  root := `ReuseFixtureMain

lean_exe father_reuse where
  root := `ReuseMain

lean_exe father_reuse_tests where
  root := `ReuseTests

lean_exe father_continuous where
  root := `ContinuousMain

lean_exe father_experience_tests where
  root := `ExperienceTests

lean_exe father_kernel where
  root := `KernelMain

lean_exe father_lambda_tests where
  root := `LambdaTests

target pure_bootstrap pkg : System.FilePath := do
  let src ← inputFile (pkg.dir / "System" / "pure_bootstrap.c") true
  buildO (pkg.buildDir / "native" / "pure_bootstrap.o") src #[] #["-O2"] (← getLeanCc)

lean_exe father_full_kernel where
  root := `FullKernelMain
  moreLinkObjs := #[{key := .packageTarget .anonymous `pure_bootstrap}]
  moreLinkArgs := #["-s", "-Wl,--wrap=initialize_libuv"]

lean_exe father_stream_kernel where
  root := `StreamKernelMain
  moreLinkObjs := #[{key := .packageTarget .anonymous `pure_bootstrap}]
  moreLinkArgs := #["-s", "-Wl,--wrap=initialize_libuv"]

lean_exe father_paged_kernel where
  root := `PagedKernelMain
  moreLinkObjs := #[{key := .packageTarget .anonymous `pure_bootstrap}]
  moreLinkArgs := #["-s", "-Wl,--wrap=initialize_libuv"]

lean_exe father_opaque_kernel where
  root := `OpaquePagedKernelMain
  moreLinkObjs := #[{key := .packageTarget .anonymous `pure_bootstrap}]
  moreLinkArgs := #["-s", "-Wl,--wrap=initialize_libuv"]
