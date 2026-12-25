import Mathlib

namespace AutomatonSource

abbrev State := Fin 7
abbrev Letter := Fin 4

def row (s : State) : List State :=
  match s.val with
  | 0 => [1, 2, 0, 3]
  | 1 => [4, 0, 2, 5]
  | 2 => [2, 5, 6, 0]
  | 3 => [0, 6, 4, 1]
  | 4 => [6, 1, 1, 4]
  | 5 => [3, 3, 5, 2]
  | _ => [5, 4, 0, 6]

def step (s : State) (a : Letter) : State :=
  (row s)[a.val]!

def machine : DFA Letter State where
  step := step
  start := 0
  accept := Set.univ

#check DFA.evalFrom_split

end AutomatonSource
