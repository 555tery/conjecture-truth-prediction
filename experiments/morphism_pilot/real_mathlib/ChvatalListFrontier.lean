import Mathlib

namespace ChvatalListFrontier

set_option maxHeartbeats 0

def edgeTable : List (Nat × Nat) := [(0, 1), (0, 4), (0, 6), (0, 9), (1, 2), (1, 5), (1, 7), (2, 3), (2, 6), (2, 8), (3, 4), (3, 7), (3, 9), (4, 5), (4, 8), (5, 10), (5, 11), (6, 10), (6, 11), (7, 8), (7, 11), (8, 10), (9, 10), (9, 11)]

def adj (u v : Fin 12) : Bool :=
  edgeTable.contains (min u.val v.val, max u.val v.val)

def source : SimpleGraph (Fin 12) where
  Adj u v := adj u v = true
  symm := ⟨by intro u v h; simpa [adj, min_comm, max_comm] using h⟩
  loopless := ⟨by
    intro u
    change ¬ adj u u = true
    fin_cases u <;> decide⟩

def target : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by intro u h; exact h rfl⟩

private theorem fin3Cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

theorem noThreeColor (f : Fin 12 → Fin 3)
    (h : ∀ u v, source.Adj u v → f u ≠ f v) : False := by
  rcases fin3Cases (f 0) with h0 | h0 | h0
  · rcases fin3Cases (f 1) with h1 | h1 | h1
    · exact (h 0 1 (show adj 0 1 = true from by decide)) (h0.trans h1.symm)
    · rcases fin3Cases (f 2) with h2 | h2 | h2
      · rcases fin3Cases (f 3) with h3 | h3 | h3
        · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
          · rcases fin3Cases (f 5) with h5 | h5 | h5
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
            · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
            · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · rcases fin3Cases (f 5) with h5 | h5 | h5
                    · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                    · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                    · rcases fin3Cases (f 11) with h11 | h11 | h11
                      · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
                      · exact (h 9 11 (show adj 9 11 = true from by decide)) (h9.trans h11.symm)
                      · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
      · exact (h 1 2 (show adj 1 2 = true from by decide)) (h1.trans h2.symm)
      · rcases fin3Cases (f 6) with h6 | h6 | h6
        · exact (h 0 6 (show adj 0 6 = true from by decide)) (h0.trans h6.symm)
        · rcases fin3Cases (f 3) with h3 | h3 | h3
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
            · rcases fin3Cases (f 11) with h11 | h11 | h11
              · rcases fin3Cases (f 5) with h5 | h5 | h5
                · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                · rcases fin3Cases (f 4) with h4 | h4 | h4
                  · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
                  · rcases fin3Cases (f 8) with h8 | h8 | h8
                    · rcases fin3Cases (f 10) with h10 | h10 | h10
                      · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                      · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                      · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                    · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
                    · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
                  · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
              · exact (h 6 11 (show adj 6 11 = true from by decide)) (h6.trans h11.symm)
              · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
          · rcases fin3Cases (f 4) with h4 | h4 | h4
            · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
            · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
            · rcases fin3Cases (f 5) with h5 | h5 | h5
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                  · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
              · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
              · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
          · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
        · exact (h 2 6 (show adj 2 6 = true from by decide)) (h2.trans h6.symm)
    · rcases fin3Cases (f 2) with h2 | h2 | h2
      · rcases fin3Cases (f 3) with h3 | h3 | h3
        · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · rcases fin3Cases (f 5) with h5 | h5 | h5
                    · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                    · rcases fin3Cases (f 11) with h11 | h11 | h11
                      · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
                      · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                      · exact (h 9 11 (show adj 9 11 = true from by decide)) (h9.trans h11.symm)
                    · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · rcases fin3Cases (f 5) with h5 | h5 | h5
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
            · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
            · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
      · rcases fin3Cases (f 6) with h6 | h6 | h6
        · exact (h 0 6 (show adj 0 6 = true from by decide)) (h0.trans h6.symm)
        · exact (h 2 6 (show adj 2 6 = true from by decide)) (h2.trans h6.symm)
        · rcases fin3Cases (f 3) with h3 | h3 | h3
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
            · rcases fin3Cases (f 11) with h11 | h11 | h11
              · rcases fin3Cases (f 5) with h5 | h5 | h5
                · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                · rcases fin3Cases (f 4) with h4 | h4 | h4
                  · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
                  · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
                  · rcases fin3Cases (f 8) with h8 | h8 | h8
                    · rcases fin3Cases (f 10) with h10 | h10 | h10
                      · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                      · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                      · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                    · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
                    · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
                · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
              · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
              · exact (h 6 11 (show adj 6 11 = true from by decide)) (h6.trans h11.symm)
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
          · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
          · rcases fin3Cases (f 4) with h4 | h4 | h4
            · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
            · rcases fin3Cases (f 5) with h5 | h5 | h5
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
              · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
              · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
            · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
      · exact (h 1 2 (show adj 1 2 = true from by decide)) (h1.trans h2.symm)
  · rcases fin3Cases (f 1) with h1 | h1 | h1
    · rcases fin3Cases (f 2) with h2 | h2 | h2
      · exact (h 1 2 (show adj 1 2 = true from by decide)) (h1.trans h2.symm)
      · rcases fin3Cases (f 3) with h3 | h3 | h3
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · rcases fin3Cases (f 5) with h5 | h5 | h5
            · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
            · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
        · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · rcases fin3Cases (f 5) with h5 | h5 | h5
                    · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                    · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                    · rcases fin3Cases (f 11) with h11 | h11 | h11
                      · exact (h 9 11 (show adj 9 11 = true from by decide)) (h9.trans h11.symm)
                      · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
                      · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
      · rcases fin3Cases (f 6) with h6 | h6 | h6
        · rcases fin3Cases (f 3) with h3 | h3 | h3
          · rcases fin3Cases (f 4) with h4 | h4 | h4
            · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
            · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
            · rcases fin3Cases (f 5) with h5 | h5 | h5
              · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
              · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
            · rcases fin3Cases (f 11) with h11 | h11 | h11
              · exact (h 6 11 (show adj 6 11 = true from by decide)) (h6.trans h11.symm)
              · rcases fin3Cases (f 5) with h5 | h5 | h5
                · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                · rcases fin3Cases (f 4) with h4 | h4 | h4
                  · rcases fin3Cases (f 8) with h8 | h8 | h8
                    · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
                    · rcases fin3Cases (f 10) with h10 | h10 | h10
                      · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                      · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                      · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                    · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
                  · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
                  · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
              · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
          · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
        · exact (h 0 6 (show adj 0 6 = true from by decide)) (h0.trans h6.symm)
        · exact (h 2 6 (show adj 2 6 = true from by decide)) (h2.trans h6.symm)
    · exact (h 0 1 (show adj 0 1 = true from by decide)) (h0.trans h1.symm)
    · rcases fin3Cases (f 2) with h2 | h2 | h2
      · rcases fin3Cases (f 6) with h6 | h6 | h6
        · exact (h 2 6 (show adj 2 6 = true from by decide)) (h2.trans h6.symm)
        · exact (h 0 6 (show adj 0 6 = true from by decide)) (h0.trans h6.symm)
        · rcases fin3Cases (f 3) with h3 | h3 | h3
          · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · rcases fin3Cases (f 11) with h11 | h11 | h11
              · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
              · rcases fin3Cases (f 5) with h5 | h5 | h5
                · rcases fin3Cases (f 4) with h4 | h4 | h4
                  · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
                  · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
                  · rcases fin3Cases (f 8) with h8 | h8 | h8
                    · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
                    · rcases fin3Cases (f 10) with h10 | h10 | h10
                      · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                      · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                      · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                    · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
                · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
              · exact (h 6 11 (show adj 6 11 = true from by decide)) (h6.trans h11.symm)
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
          · rcases fin3Cases (f 4) with h4 | h4 | h4
            · rcases fin3Cases (f 5) with h5 | h5 | h5
              · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                  · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
              · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
            · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
            · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
      · rcases fin3Cases (f 3) with h3 | h3 | h3
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · rcases fin3Cases (f 5) with h5 | h5 | h5
                    · rcases fin3Cases (f 11) with h11 | h11 | h11
                      · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                      · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
                      · exact (h 9 11 (show adj 9 11 = true from by decide)) (h9.trans h11.symm)
                    · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                    · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
        · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · rcases fin3Cases (f 5) with h5 | h5 | h5
            · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
            · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
      · exact (h 1 2 (show adj 1 2 = true from by decide)) (h1.trans h2.symm)
  · rcases fin3Cases (f 1) with h1 | h1 | h1
    · rcases fin3Cases (f 2) with h2 | h2 | h2
      · exact (h 1 2 (show adj 1 2 = true from by decide)) (h1.trans h2.symm)
      · rcases fin3Cases (f 6) with h6 | h6 | h6
        · rcases fin3Cases (f 3) with h3 | h3 | h3
          · rcases fin3Cases (f 4) with h4 | h4 | h4
            · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
            · rcases fin3Cases (f 5) with h5 | h5 | h5
              · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
              · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
            · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
            · rcases fin3Cases (f 11) with h11 | h11 | h11
              · exact (h 6 11 (show adj 6 11 = true from by decide)) (h6.trans h11.symm)
              · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
              · rcases fin3Cases (f 5) with h5 | h5 | h5
                · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                · rcases fin3Cases (f 4) with h4 | h4 | h4
                  · rcases fin3Cases (f 8) with h8 | h8 | h8
                    · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
                    · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
                    · rcases fin3Cases (f 10) with h10 | h10 | h10
                      · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                      · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                      · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
                  · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
                · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
        · exact (h 2 6 (show adj 2 6 = true from by decide)) (h2.trans h6.symm)
        · exact (h 0 6 (show adj 0 6 = true from by decide)) (h0.trans h6.symm)
      · rcases fin3Cases (f 3) with h3 | h3 | h3
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
          · rcases fin3Cases (f 5) with h5 | h5 | h5
            · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
            · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · rcases fin3Cases (f 5) with h5 | h5 | h5
                    · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                    · rcases fin3Cases (f 11) with h11 | h11 | h11
                      · exact (h 9 11 (show adj 9 11 = true from by decide)) (h9.trans h11.symm)
                      · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                      · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
                    · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
        · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
    · rcases fin3Cases (f 2) with h2 | h2 | h2
      · rcases fin3Cases (f 6) with h6 | h6 | h6
        · exact (h 2 6 (show adj 2 6 = true from by decide)) (h2.trans h6.symm)
        · rcases fin3Cases (f 3) with h3 | h3 | h3
          · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
          · rcases fin3Cases (f 4) with h4 | h4 | h4
            · rcases fin3Cases (f 5) with h5 | h5 | h5
              · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
              · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
            · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
            · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · rcases fin3Cases (f 11) with h11 | h11 | h11
              · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
              · exact (h 6 11 (show adj 6 11 = true from by decide)) (h6.trans h11.symm)
              · rcases fin3Cases (f 5) with h5 | h5 | h5
                · rcases fin3Cases (f 4) with h4 | h4 | h4
                  · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
                  · rcases fin3Cases (f 8) with h8 | h8 | h8
                    · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
                    · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
                    · rcases fin3Cases (f 10) with h10 | h10 | h10
                      · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                      · exact (h 6 10 (show adj 6 10 = true from by decide)) (h6.trans h10.symm)
                      · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
                · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
        · exact (h 0 6 (show adj 0 6 = true from by decide)) (h0.trans h6.symm)
      · exact (h 1 2 (show adj 1 2 = true from by decide)) (h1.trans h2.symm)
      · rcases fin3Cases (f 3) with h3 | h3 | h3
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
          · rcases fin3Cases (f 7) with h7 | h7 | h7
            · exact (h 3 7 (show adj 3 7 = true from by decide)) (h3.trans h7.symm)
            · exact (h 1 7 (show adj 1 7 = true from by decide)) (h1.trans h7.symm)
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · rcases fin3Cases (f 5) with h5 | h5 | h5
                    · rcases fin3Cases (f 11) with h11 | h11 | h11
                      · exact (h 5 11 (show adj 5 11 = true from by decide)) (h5.trans h11.symm)
                      · exact (h 9 11 (show adj 9 11 = true from by decide)) (h9.trans h11.symm)
                      · exact (h 7 11 (show adj 7 11 = true from by decide)) (h7.trans h11.symm)
                    · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
                    · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
        · rcases fin3Cases (f 4) with h4 | h4 | h4
          · rcases fin3Cases (f 5) with h5 | h5 | h5
            · exact (h 4 5 (show adj 4 5 = true from by decide)) (h4.trans h5.symm)
            · exact (h 1 5 (show adj 1 5 = true from by decide)) (h1.trans h5.symm)
            · rcases fin3Cases (f 8) with h8 | h8 | h8
              · exact (h 4 8 (show adj 4 8 = true from by decide)) (h4.trans h8.symm)
              · rcases fin3Cases (f 9) with h9 | h9 | h9
                · rcases fin3Cases (f 10) with h10 | h10 | h10
                  · exact (h 9 10 (show adj 9 10 = true from by decide)) (h9.trans h10.symm)
                  · exact (h 8 10 (show adj 8 10 = true from by decide)) (h8.trans h10.symm)
                  · exact (h 5 10 (show adj 5 10 = true from by decide)) (h5.trans h10.symm)
                · exact (h 3 9 (show adj 3 9 = true from by decide)) (h3.trans h9.symm)
                · exact (h 0 9 (show adj 0 9 = true from by decide)) (h0.trans h9.symm)
              · exact (h 2 8 (show adj 2 8 = true from by decide)) (h2.trans h8.symm)
          · exact (h 3 4 (show adj 3 4 = true from by decide)) (h3.trans h4.symm)
          · exact (h 0 4 (show adj 0 4 = true from by decide)) (h0.trans h4.symm)
        · exact (h 2 3 (show adj 2 3 = true from by decide)) (h2.trans h3.symm)
    · exact (h 0 1 (show adj 0 1 = true from by decide)) (h0.trans h1.symm)

def colorRow (p : Fin 12) : List (Fin 4) :=
  match p.val with
  | 0 => [3, 0, 2, 0, 2, 1, 1, 2, 1, 1, 0, 0]
  | 1 => [0, 3, 2, 0, 2, 1, 1, 2, 1, 1, 0, 0]
  | 2 => [2, 0, 3, 2, 0, 1, 1, 1, 2, 1, 0, 0]
  | 3 => [2, 0, 2, 3, 0, 1, 1, 2, 1, 1, 0, 0]
  | 4 => [2, 0, 2, 0, 3, 1, 1, 2, 1, 1, 0, 0]
  | 5 => [0, 1, 2, 0, 2, 3, 1, 2, 1, 1, 0, 0]
  | 6 => [2, 0, 1, 2, 0, 1, 3, 1, 2, 1, 0, 0]
  | 7 => [2, 1, 0, 2, 0, 2, 1, 3, 1, 1, 0, 0]
  | 8 => [2, 0, 2, 0, 1, 2, 1, 1, 3, 1, 0, 0]
  | 9 => [2, 0, 2, 1, 0, 1, 1, 2, 1, 3, 0, 0]
  | 10 => [2, 0, 2, 0, 1, 2, 1, 1, 0, 1, 3, 0]
  | 11 => [2, 1, 0, 2, 0, 2, 1, 0, 1, 1, 0, 3]
  | _ => []

def color (p u : Fin 12) : Fin 4 := (colorRow p)[u.val]!

private theorem colorEdge (p u v : Fin 12) :
    adj u v = true → color p u ≠ color p v := by
  fin_cases p <;> fin_cases u <;> fin_cases v <;> decide

def hom (p : Fin 12) : source →g target where
  toFun := color p
  map_rel' := by
    intro u v h
    exact colorEdge p u v h

theorem certificate (p u v : Fin 12) (h : source.Reachable u v) :
    target.Reachable (color p u) (color p v) :=
  SimpleGraph.Reachable.map (hom p) h

def listed (p : Fin 12) (f : Fin 12 → Fin 4) : Prop :=
  ∀ u, u ≠ p → (f u).val < 3

def preserves (f : Fin 12 → Fin 4) : Prop :=
  ∀ u v, source.Adj u v → target.Adj (f u) (f v)

private theorem rowListed (p u : Fin 12) :
    u ≠ p → (color p u).val < 3 := by
  fin_cases p <;> fin_cases u <;> decide

private theorem rowPivot (p : Fin 12) : color p p = 3 := by
  fin_cases p <;> decide

theorem positive_extension (p : Fin 12) :
    ∃ f : Fin 12 → Fin 4, f p = 3 ∧ listed p f ∧ preserves f := by
  exact ⟨color p, rowPivot p, rowListed p, fun u v h => colorEdge p u v h⟩

theorem refutes_bad_color (p : Fin 12) (q : Fin 4) (hq : q.val < 3) :
    ¬ (∃ f : Fin 12 → Fin 4, f p = q ∧ listed p f ∧ preserves f) := by
  rintro ⟨f, hp, hl, hm⟩
  have hsmall (u : Fin 12) : (f u).val < 3 := by
    by_cases h : u = p
    · simpa [h, hp] using hq
    · exact hl u h
  let c : Fin 12 → Fin 3 := fun u => ⟨(f u).val, hsmall u⟩
  apply noThreeColor c
  intro u v huv heq
  have hh := hm u v huv
  change f u ≠ f v at hh
  apply hh
  apply Fin.ext
  have hv := congrArg (fun z : Fin 3 => z.val) heq
  exact hv

#print axioms certificate
#print axioms positive_extension
#print axioms refutes_bad_color

end ChvatalListFrontier

#print axioms ChvatalListFrontier.certificate
#print axioms ChvatalListFrontier.positive_extension
#print axioms ChvatalListFrontier.refutes_bad_color
