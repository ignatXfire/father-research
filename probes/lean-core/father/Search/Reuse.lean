import Father.Search.Bounded
import Father.Language.DAGJson
import Father.Language.SemanticIdentity

namespace Father.Reuse
open Language Search Composition DAG DAGJson

def exact (program : Expr) (samples : List Transition) : Bool :=
  samples.all (fun sample => eval program sample.before == sample.after)

def minimumDescriptions (programs : List Expr) (samples : List Transition) : List Expr :=
  let fits := programs.filter (fun p => exact p samples)
  match fits with
  | [] => []
  | p :: ps =>
      let best := ps.foldl (fun current q => min current (bytes (treeJson q))) (bytes (treeJson p))
      fits.filter (fun q => bytes (treeJson q) == best)

def fragments : Expr → List Expr
  | .seq a b => .seq a b :: fragments a ++ fragments b
  | _ => []

/-- Extract common composite syntax from distinct solved task families. No fixture,
hidden rule, human label or external observation constructor is available here. -/
def commonFragments (families : List (List Expr)) : List Expr :=
  if families.length < 2 || families.any List.isEmpty then [] else
  (dedup (families.flatMap (fun fs => fs.flatMap fragments))).filter (fun fragment =>
    families.all (fun family => family.any (fun p => fragment ∈ fragments p)))

def alternatives : List (List Expr) → List (List Expr)
  | [] => [[]]
  | family :: rest => family.flatMap (fun p => (alternatives rest).map (fun ps => p :: ps))

def forestBytes (programs : List Expr) : Nat := bytes (forestJson programs)
def dagBytes (programs : List Expr) : Nat :=
  let (nodes,roots) := compileMany programs
  bytes (graphJson nodes roots)

def combinationCount (families : List (List Expr)) : Nat :=
  families.foldl (fun count family => count * family.length) 1

def bestShared (trialCap : Nat) (families : List (List Expr)) : List (List Expr) :=
  let choices := if combinationCount families ≤ trialCap then alternatives families else []
  match choices with
  | [] => []
  | p :: ps =>
      let best := ps.foldl (fun current q => min current (dagBytes q)) (dagBytes p)
      choices.filter (fun q => dagBytes q == best)

def bestAppend (nodes : List RawNode) (roots : List Nat) (choices : List Expr) : List Expr :=
  let size := fun p =>
    let (next,root) := compile nodes p
    bytes (graphJson next (roots ++ [root]))
  match choices with
  | [] => []
  | p :: ps =>
      let best := ps.foldl (fun current q => min current (size q)) (size p)
      choices.filter (fun q => size q == best)

def walk (nodes : List RawNode) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel+1, root :: todo, seen =>
      if root ∈ seen then walk nodes fuel todo seen else
      match nodes[root]? with
      | none => walk nodes fuel todo (root :: seen)
      | some (.atom _) => walk nodes fuel todo (root :: seen)
      | some (.seq a b) => walk nodes fuel (a :: b :: todo) (root :: seen)

def reachable (nodes : List RawNode) (root : Nat) : List Nat :=
  walk nodes (2*nodes.length+1) [root] []

def sharedCompositeNodes (nodes : List RawNode) (roots : List Nat) : List Nat :=
  ((List.range nodes.length).filter (fun index =>
    match nodes[index]? with
    | some (.seq _ _) =>
        1 < (roots.filter (fun root => index ∈ reachable nodes root)).length
    | _ => false))

end Father.Reuse
