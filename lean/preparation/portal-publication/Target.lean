import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let V := Fin 4 → ZMod 2 × ZMod 2
  let pairing (u v : V) : ZMod 2 :=
    Finset.sum Finset.univ fun j : Fin 4 =>
      (u j).1 * (v j).2 + (u j).2 * (v j).1
  let isLinearDoily (U : Submodule (ZMod 2) V) : Prop :=
    Module.finrank (ZMod 2) U = 4 ∧
      ∀ u ∈ U, (∀ v ∈ U, pairing u v = 0) → u = 0
  let inPolarPartner (U : Submodule (ZMod 2) V) (v : V) : Prop :=
    ∀ u ∈ U, pairing v u = 0

  -- Binary labels record the X and Z exponents in that order.
  -- The canonical Pauli matrix with both exponents equal to one is iXZ.
  let bitProduct (u : ZMod 2 × ZMod 2) : ZMod 4 :=
    ((u.1.val * u.2.val : ℕ) : ZMod 4)
  let localExponent (u v : ZMod 2 × ZMod 2) : ZMod 4 :=
    bitProduct u + bitProduct v - bitProduct (u + v) +
      2 * ((u.2.val * v.1.val : ℕ) : ZMod 4)
  let negativeLineCount (points : V → Prop) : ℕ :=
    let representatives := (Finset.univ : Finset (V × V)).filter fun p =>
      points p.1 ∧ points p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
        pairing p.1 p.2 = 0 ∧
        (Finset.sum Finset.univ fun j : Fin 4 => localExponent (p.1 j) (p.2 j)) = 2
    -- The image counts each unordered triple once.
    (representatives.image fun p => ({p.1, p.2, p.1 + p.2} : Finset V)).card

  let possiblePairs : Finset (ℕ × ℕ) :=
    {(3, 3), (3, 5), (3, 7), (3, 11), (5, 5), (5, 7), (7, 7), (7, 9), (9, 9)}
  exact ∀ m n : ℕ,
    (∃ U : Submodule (ZMod 2) V,
      let first := negativeLineCount fun v => v ∈ U
      let second := negativeLineCount (inPolarPartner U)
      isLinearDoily U ∧ min first second = m ∧ max first second = n) ↔
    (m, n) ∈ possiblePairs
