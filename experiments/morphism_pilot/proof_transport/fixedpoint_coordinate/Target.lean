import Mathlib

namespace DataFlowTarget

abbrev State := Fin 32

def upperMask (x : State) : Nat :=
  ([1074274305,4027576335,1073881092,1073815560,4294967295,1212686625,1210130760,1209147780,
    1207968000,3425907660,1515890085,1768515945,3221434380,1073750016,1611227145,1342873605,
    1073807360,1073872896,4027514880,1074266112,1209139200,1210122240,1212678144,4294901760,
    1768488960,1515847680,3425894400,1207959552,1342832640,1611202560,1073741824,3221422080] : List Nat)[x.val]!

def FlowLe (x y : State) : Prop :=
  (upperMask x).testBit y.val = true

instance (x y : State) : Decidable (FlowLe x y) := by
  unfold FlowLe
  infer_instance

def MonotoneRel (f : State → State) : Prop :=
  ∀ x y, FlowLe x y → FlowLe (f x) (f y)

def LeastStatement : Prop :=
  ∀ f : State → State, MonotoneRel f →
    ∃ z, f z = z ∧ ∀ y, f y = y → FlowLe z y

def GreatestStatement : Prop :=
  ∀ f : State → State, MonotoneRel f →
    ∃ z, f z = z ∧ ∀ y, f y = y → FlowLe y z

end DataFlowTarget
