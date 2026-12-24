import Father.Kernel

open Father.Lambda

def check (label : String) (value : Bool) : IO Unit := do
  if value then IO.println ("PASS " ++ label) else throw (IO.userError ("FAIL " ++ label))

def identity : Term := .lam (.var 0)
def constant : Term := .lam (.lam (.var 1))
def churchTrue : Term := .lam (.lam (.var 1))
def churchFalse : Term := .lam (.lam (.var 0))

def main : IO Unit := do
  check "closed identity" (decide (Scoped 0 identity))
  check "open variable rejected" (!decide (Scoped 0 (.var 0)))
  check "capture avoiding free replacement" (instantiate (.lam (.var 1)) (.var 0) == .lam (.var 1))
  check "identity application" (runFuel 1 (.app identity identity) == .done identity)
  check "constant under binders" (runFuel 1 (.app constant identity) == .done (.lam identity))
  check "normal order ignores divergent argument" (runFuel 1 (.app (.lam identity) omega) == .done identity)
  check "full reduction under lambda" (runFuel 1 (.lam (.app identity (.var 0))) == .done identity)
  check "omega remains incomplete" (runFuel 30 omega == .incomplete omega)
  check "zero fuel not false" (runFuel 0 (.app identity identity) == .incomplete (.app identity identity))
  check "zero fuel already normal" (runFuel 0 identity == .done identity)
  check "bounded fuel incomplete" ((runBounded 0 256 omega).status == .fuel)
  check "bounded size incomplete" ((runBounded 20 1 identity).status == .size)
  check "bounded success" ((runBounded 20 256 (.app identity identity)).status == .done)
  check "church true selects first" (runFuel 2 (.app (.app churchTrue identity) churchFalse) == .done identity)
  check "church false selects second" (runFuel 2 (.app (.app churchFalse identity) churchTrue) == .done churchTrue)
  check "invalid binary code" (decode [] == none)
  check "truncated lambda code" (decode [false,true] == none)
  check "trailing code rejected" (decode (encode identity ++ [false]) == none)
  check "syntax alternatives remain different" (encode identity != encode (.app identity identity))
  let generated := generate 4 0 100
  check "constructive generation not empty" (!generated.isEmpty)
  check "generation cap" (generated.length ≤ 100)
  check "generated terms closed" (generated.all (fun t => decide (Scoped 0 t)))
  check "generation exact codec roundtrips" (generated.all (fun t => decode (encode t) == some t))
  check "quote programs as closed data" (decide (Scoped 0 (quote (.app identity identity))))
  check "nested renaming avoids capture" (rename Nat.succ (.lam (.var 1)) == .lam (.var 2))
  check "no invented prefix ambiguity" (parseCode 10 (encode identity ++ encode churchTrue) == some (identity,encode churchTrue))
  IO.println "LAMBDA_TESTS_PASSED 26"
