import Father.Language.DAG
import Lean.Data.Json

namespace Father.DAGJson
open Language DAG Lean

def arr (values : List Json) : Json := .arr values.toArray
def number (n : Nat) : Json := toJson n
def bitsJson (bits : BitSeq) : Json :=
  toJson (String.ofList (bits.map (fun b => if b then '1' else '0')))

def treeJson : Expr → Json
  | .identity => arr [number 0]
  | .invert => arr [number 1]
  | .rotate n => arr [number 2,number n]
  | .xorMask bits => arr [number 3,bitsJson bits]
  | .seq a b => arr [number 4,treeJson a,treeJson b]

def decodeBits (value : Json) : Except String BitSeq := do
  let s ← value.getStr?
  let cs := s.toList
  if cs.all (fun c => c == '0' || c == '1') then pure (cs.map (fun c => c == '1'))
  else throw "invalid bit string"

/-- Decoder recursion is resource bounded; round-trip tests state their finite domain. -/
def decodeTree : Nat → Json → Except String Expr
  | 0, _ => .error "tree decode depth limit"
  | fuel+1, value => do
      let fields ← value.getArr?
      match fields.toList with
      | [tag] =>
          match ← tag.getNat? with
          | 0 => pure .identity
          | 1 => pure .invert
          | _ => throw "invalid nullary constructor"
      | [tag,arg] =>
          match ← tag.getNat? with
          | 2 => pure (.rotate (← arg.getNat?))
          | 3 => pure (.xorMask (← decodeBits arg))
          | _ => throw "invalid unary constructor"
      | [tag,a,b] =>
          if (← tag.getNat?) = 4 then pure (.seq (← decodeTree fuel a) (← decodeTree fuel b))
          else throw "invalid sequence constructor"
      | _ => throw "invalid tree arity"

def nodeJson : RawNode → Json
  | .atom .identity => arr [number 0]
  | .atom .invert => arr [number 1]
  | .atom (.rotate n) => arr [number 2,number n]
  | .atom (.xorMask bits) => arr [number 3,bitsJson bits]
  | .seq a b => arr [number 4,number a,number b]

def graphJson (nodes : List RawNode) (roots : List Nat) : Json :=
  arr [arr (nodes.map nodeJson),arr (roots.map number)]

def decodeNode (value : Json) : Except String RawNode := do
  let fields ← value.getArr?
  match fields.toList with
  | [tag] =>
      match ← tag.getNat? with
      | 0 => pure (.atom .identity)
      | 1 => pure (.atom .invert)
      | _ => throw "invalid atom"
  | [tag,arg] =>
      match ← tag.getNat? with
      | 2 => pure (.atom (.rotate (← arg.getNat?)))
      | 3 => pure (.atom (.xorMask (← decodeBits arg)))
      | _ => throw "invalid atom data"
  | [tag,a,b] =>
      if (← tag.getNat?) = 4 then pure (.seq (← a.getNat?) (← b.getNat?))
      else throw "invalid edge tag"
  | _ => throw "invalid node arity"

def decodeGraph (value : Json) : Except String (List RawNode × List Nat) := do
  let fields ← value.getArr?
  match fields.toList with
  | [ns,rs] =>
      let nodes ← (← ns.getArr?).toList.mapM decodeNode
      let roots ← (← rs.getArr?).toList.mapM Json.getNat?
      match validate nodes with
      | none => throw "forward, cyclic or missing reference"
      | some packed =>
          if roots.all (fun r => r < packed.size) then pure (nodes,roots)
          else throw "missing root"
  | _ => throw "invalid graph arity"

def bytes (value : Json) : Nat := value.compress.toUTF8.size
def forestJson (programs : List Expr) : Json := arr (programs.map treeJson)

end Father.DAGJson
