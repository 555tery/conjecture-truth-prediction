def corrupted (x y : Bool) : Bool := (Bool.xor (Bool.xor (Bool.xor (Bool.xor false true) (Bool.and true x)) (Bool.and true y)) (Bool.and (Bool.and true x) y))
example : corrupted false false = true := by decide
example : corrupted false false = false := by decide
