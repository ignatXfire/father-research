import Father.Language.Term

namespace Father.Lambda

def unary : Nat → List Bool
  | 0 => [false]
  | n+1 => true :: unary n

def readUnary : List Bool → Option (Nat × List Bool)
  | [] => none
  | false :: rest => some (0,rest)
  | true :: rest => (readUnary rest).map (fun (n,tail) => (n+1,tail))

def encode : Term → List Bool
  | .var i => false :: false :: unary i
  | .lam b => false :: true :: encode b
  | .app f a => true :: (encode f ++ encode a)

def height : Term → Nat
  | .var _ => 1
  | .lam b => 1 + height b
  | .app f a => 1 + max (height f) (height a)

def parseCode : Nat → List Bool → Option (Term × List Bool)
  | 0,_ => none
  | fuel+1,false :: false :: rest => (readUnary rest).map (fun (i,tail) => (.var i,tail))
  | fuel+1,false :: true :: rest => (parseCode fuel rest).map (fun (b,tail) => (.lam b,tail))
  | fuel+1,true :: rest => do
      let (f,rest) ← parseCode fuel rest
      let (a,tail) ← parseCode fuel rest
      pure (.app f a,tail)
  | _,_ => none

def decode (bits : List Bool) : Option Term := do
  let (term,rest) ← parseCode bits.length bits
  if rest.isEmpty then some term else none

theorem readUnary_suffix (n : Nat) (rest : List Bool) :
    readUnary (unary n ++ rest) = some (n,rest) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary,readUnary,ih]

theorem parseCode_suffix (t : Term) (fuel : Nat) (rest : List Bool)
    (enough : height t ≤ fuel) : parseCode fuel (encode t ++ rest) = some (t,rest) := by
  induction t generalizing fuel rest with
  | var i =>
    cases fuel with
    | zero => simp [height] at enough
    | succ fuel => simp [encode,parseCode,readUnary_suffix]
  | lam b ih =>
    cases fuel with
    | zero => simp [height] at enough
    | succ fuel =>
      have bound : height b ≤ fuel := by simp only [height] at enough; omega
      simp [encode,parseCode,ih fuel rest bound]
  | app f a ihf iha =>
    cases fuel with
    | zero => simp [height] at enough
    | succ fuel =>
      have hf : height f ≤ fuel := by
        have := Nat.le_max_left (height f) (height a)
        simp only [height] at enough; omega
      have ha : height a ≤ fuel := by
        have := Nat.le_max_right (height f) (height a)
        simp only [height] at enough; omega
      simp [encode,List.append_assoc,parseCode,ihf fuel (encode a ++ rest) hf,iha fuel rest ha]

theorem height_le_code_length (t : Term) : height t ≤ (encode t).length := by
  induction t with
  | var i => simp [height,encode]
  | lam b ih => simp [height,encode]; omega
  | app f a ihf iha => simp [height,encode,List.length_append]; omega

theorem decode_encode (t : Term) : decode (encode t) = some t := by
  have parsed := parseCode_suffix t (encode t).length [] (height_le_code_length t)
  simpa [decode,parsed] using congrArg (fun result => result.bind
    (fun (term,rest) => if rest.isEmpty then some term else none)) parsed

/-- Parsing uniqueness holds even with arbitrary trailing bits. -/
theorem code_unique_suffix (a b : Term) (xs ys : List Bool)
    (same : encode a ++ xs = encode b ++ ys) : a = b ∧ xs = ys := by
  let fuel := max (height a) (height b)
  have left := parseCode_suffix a fuel xs (Nat.le_max_left _ _)
  have right := parseCode_suffix b fuel ys (Nat.le_max_right _ _)
  rw [same,right] at left
  exact Prod.mk.inj ((Option.some.inj left).symm)

theorem encode_injective (a b : Term) (same : encode a = encode b) : a = b := by
  have eq := congrArg decode same
  simpa only [decode_encode,Option.some.injEq] using eq

/-- No complete codeword is a strict prefix of another complete codeword.
This does not claim that any infinite prior over programs has been normalized. -/
theorem encode_prefix_free (a b : Term) (suffix : List Bool)
    (prefixed : encode a ++ suffix = encode b) : suffix = [] := by
  exact (code_unique_suffix a b suffix [] (by simpa using prefixed)).2

def churchBool (b : Bool) : Term := .lam (.lam (.var (if b then 1 else 0)))
def listBody : List Bool → Term
  | [] => .var 1
  | b :: rest => .app (.app (.var 0) (churchBool b)) (listBody rest)

/-- The syntax of a program can itself be represented as ordinary lambda data. -/
def quote (t : Term) : Term := .lam (.lam (listBody (encode t)))

theorem listBody_scoped (bits : List Bool) : Scoped 2 (listBody bits) := by
  induction bits with
  | nil => decide
  | cons b rest ih => cases b <;> simp [listBody,churchBool,Scoped,ih]

theorem quote_closed (t : Term) : Scoped 0 (quote t) := listBody_scoped _

theorem capture_avoiding_example :
    instantiate (.lam (.var 1)) (.var 0) = .lam (.var 1) := rfl

end Father.Lambda
