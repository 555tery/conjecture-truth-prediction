import json
from run import X, arrow, normalize


def tuple_tree(x):
    return tuple(tuple_tree(a) for a in x) if isinstance(x, list) else x


def evaluate(frozen):
    candidates = json.loads(frozen)
    carrier = arrow(X, X)
    mt = arrow(carrier, arrow(carrier, carrier))
    identity = ("lam", ("var", 0))
    composition = ("lam", ("lam", ("lam", ("app", ("var", 0), ("app", ("var", 1), ("var", 2))))))
    target_one = normalize(carrier, identity)
    target_mul = normalize(mt, composition)
    matching = [
        a["id"] for a in candidates
        if tuple_tree(a["carrier"]) == carrier
        and tuple_tree(a["one"]) == target_one
        and tuple_tree(a["mul"]) == target_mul
    ]
    pieces = ["""
def pow {A : Type} (M : Presentation A) (a : A) : Nat → A
  | 0 => M.one
  | Nat.succ n => M.mul a (pow M a n)

theorem pow_add {A : Type} (M : Presentation A) (a : A) (m n : Nat) :
    pow M a (m + n) = M.mul (pow M a m) (pow M a n) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow, M.left_id]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [pow, ih, M.assoc]

#print axioms pow_add

def targetIter {X : Type} (f : X → X) : Nat → X → X
  | 0 => fun x => x
  | Nat.succ n => fun x => f (targetIter f n x)
"""]
    for i in matching:
        pieces.append(f"""
theorem bridge{i} (X : Type) (f : X → X) (n : Nat) :
    pow (model{i} X) f n = targetIter f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (model{i} X).mul f (pow (model{i} X) f n) = targetIter f (Nat.succ n)
    rw [ih] <;> rfl

theorem transported{i} (X : Type) (f : X → X) (m n : Nat) (x : X) :
    targetIter f (m + n) x = targetIter f m (targetIter f n x) := by
  have h := pow_add (model{i} X) f m n
  simp only [bridge{i}] at h
  exact congrFun h x

#print axioms bridge{i}
#print axioms transported{i}
""")
    return matching, "\n".join(pieces)
