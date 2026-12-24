import Father.Language.Expr
import Father.Search.Enumerate

namespace Father
namespace World

open Language Search

abbrev Grid := BitSeq

def width : Nat := 32
def height : Nat := 32
def cellCount : Nat := width * height

/-- A deterministic raw bit pattern with repeated local structure.
The learner is not told that this is an image or that 32 means spatial width. -/
def seedBit (i : Nat) : Bool :=
  match i % 8 with
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => true
  | 4 => false
  | 5 => false
  | 6 => true
  | _ => false

def baseGrid : Grid :=
  (List.range cellCount).map seedBit

/-- Hidden law of the toy world: every next observation is a flat rotation by 7.
"7" is deliberately NOT exposed to the learner. -/
def hiddenStep (grid : Grid) : Grid :=
  rotateLeft grid 7

partial def generateFrames : Nat → Grid → List Grid
  | 0, _ => []
  | n + 1, current => current :: generateFrames n (hiddenStep current)

private def pairTransitions : List Grid → List Transition
  | a :: b :: rest => ⟨a, b⟩ :: pairTransitions (b :: rest)
  | _ => []

def trainingTransitions (frameCount : Nat) : List Transition :=
  pairTransitions (generateFrames frameCount baseGrid)

/-- Render only for humans. It is not fed back into the Father core. -/
def renderGrid (grid : Grid) : String :=
  let rows := (List.range height).map (fun row =>
    let cells := (grid.drop (row * width)).take width
    String.mk (cells.map (fun b => if b then '#' else '.')))
  String.intercalate "\n" rows

end World
end Father
