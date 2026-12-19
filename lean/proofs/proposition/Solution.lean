import Target

inductive Q2 | I | X | Z | Y deriving DecidableEq
inductive Z4 | z0 | z1 | z2 | z3 deriving DecidableEq
abbrev Q4 := Q2 × Q2 × Q2 × Q2
abbrev G4 := Nat × Bool × Nat × Nat × Nat × Nat
abbrev V4 := Fin 4 → ZMod 2 × ZMod 2

def q2Add : Q2 → Q2 → Q2
  | .I, b => b | a, .I => a
  | .X, .X => .I | .Z, .Z => .I | .Y, .Y => .I
  | .X, .Z => .Y | .Z, .X => .Y
  | .X, .Y => .Z | .Y, .X => .Z
  | .Z, .Y => .X | .Y, .Z => .X

def q2Symp : Q2 → Q2 → Bool
  | .I, _ => false | _, .I => false
  | .X, .X => false | .Z, .Z => false | .Y, .Y => false
  | _, _ => true

def q2Code : Q2 → Nat | .I => 0 | .X => 1 | .Z => 2 | .Y => 3
def q2Wt : Q2 → Nat | .I => 0 | _ => 1

def z4Add : Z4 → Z4 → Z4
  | .z0, b => b | a, .z0 => a
  | .z1, .z1 => .z2 | .z1, .z2 => .z3 | .z1, .z3 => .z0
  | .z2, .z1 => .z3 | .z2, .z2 => .z0 | .z2, .z3 => .z1
  | .z3, .z1 => .z0 | .z3, .z2 => .z1 | .z3, .z3 => .z2

def q2LocalExp : Q2 → Q2 → Z4
  | .X, .Z => .z3 | .Z, .X => .z1
  | .X, .Y => .z1 | .Y, .X => .z3
  | .Y, .Z => .z1 | .Z, .Y => .z3
  | _, _ => .z0

def q4Zero : Q4 := (.I, .I, .I, .I)
def q4Add (a b : Q4) : Q4 :=
  (q2Add a.1 b.1, q2Add a.2.1 b.2.1, q2Add a.2.2.1 b.2.2.1, q2Add a.2.2.2 b.2.2.2)
def q4Symp (a b : Q4) : Bool :=
  xor (xor (q2Symp a.1 b.1) (q2Symp a.2.1 b.2.1))
      (xor (q2Symp a.2.2.1 b.2.2.1) (q2Symp a.2.2.2 b.2.2.2))
def q4Code (a : Q4) : Nat :=
  q2Code a.1 + 4 * (q2Code a.2.1 + 4 * (q2Code a.2.2.1 + 4 * q2Code a.2.2.2))
def q4Wt (a : Q4) : Nat :=
  q2Wt a.1 + q2Wt a.2.1 + q2Wt a.2.2.1 + q2Wt a.2.2.2
def q4Neg (a b : Q4) : Bool :=
  match z4Add (z4Add (q2LocalExp a.1 b.1) (q2LocalExp a.2.1 b.2.1))
              (z4Add (q2LocalExp a.2.2.1 b.2.2.1) (q2LocalExp a.2.2.2 b.2.2.2)) with
  | .z2 => true
  | _ => false

def applyA3 : Nat → Q2 → Q2
  | 0, q => q
  | 1, .I => .I | 1, .X => .Z | 1, .Z => .Y | 1, .Y => .X
  | 2, .I => .I | 2, .X => .Y | 2, .Z => .X | 2, .Y => .Z
  | _, q => q

def invA3 : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 1 | k => k

def applySwap : Bool → Q2 → Q2
  | false, q => q
  | true, .X => .Z | true, .Z => .X | true, q => q

def applyP4 (pi : Nat) (a : Q4) : Q4 :=
  let get : Nat → Q2 | 0 => a.1 | 1 => a.2.1 | 2 => a.2.2.1 | _ => a.2.2.2
  match pi with
  | 0 => (get 0, get 1, get 2, get 3)
  | 1 => (get 0, get 1, get 3, get 2)
  | 2 => (get 0, get 2, get 1, get 3)
  | 3 => (get 0, get 2, get 3, get 1)
  | 4 => (get 0, get 3, get 1, get 2)
  | 5 => (get 0, get 3, get 2, get 1)
  | 6 => (get 1, get 0, get 2, get 3)
  | 7 => (get 1, get 0, get 3, get 2)
  | 8 => (get 1, get 2, get 0, get 3)
  | 9 => (get 1, get 2, get 3, get 0)
  | 10 => (get 1, get 3, get 0, get 2)
  | 11 => (get 1, get 3, get 2, get 0)
  | 12 => (get 2, get 0, get 1, get 3)
  | 13 => (get 2, get 0, get 3, get 1)
  | 14 => (get 2, get 1, get 0, get 3)
  | 15 => (get 2, get 1, get 3, get 0)
  | 16 => (get 2, get 3, get 0, get 1)
  | 17 => (get 2, get 3, get 1, get 0)
  | 18 => (get 3, get 0, get 1, get 2)
  | 19 => (get 3, get 0, get 2, get 1)
  | 20 => (get 3, get 1, get 0, get 2)
  | 21 => (get 3, get 1, get 2, get 0)
  | 22 => (get 3, get 2, get 0, get 1)
  | 23 => (get 3, get 2, get 1, get 0)
  | _ => a

def invP4 : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5
  | 6 => 6 | 7 => 7 | 8 => 12 | 9 => 18 | 10 => 13 | 11 => 19
  | 12 => 8 | 13 => 10 | 14 => 14 | 15 => 20 | 16 => 16 | 17 => 22
  | 18 => 9 | 19 => 11 | 20 => 15 | 21 => 21 | 22 => 17 | 23 => 23
  | k => k

def applyG (g : G4) (a : Q4) : Q4 :=
  let b := applyP4 g.1 a
  let c0 := applySwap g.2.1 b.1
  let c1 := applySwap g.2.1 b.2.1
  let c2 := applySwap g.2.1 b.2.2.1
  let c3 := applySwap g.2.1 b.2.2.2
  (applyA3 g.2.2.1 c0, applyA3 g.2.2.2.1 c1, applyA3 g.2.2.2.2.1 c2, applyA3 g.2.2.2.2.2 c3)

def applyGInv (g : G4) (a : Q4) : Q4 :=
  let c0 := applySwap g.2.1 (applyA3 (invA3 g.2.2.1) a.1)
  let c1 := applySwap g.2.1 (applyA3 (invA3 g.2.2.2.1) a.2.1)
  let c2 := applySwap g.2.1 (applyA3 (invA3 g.2.2.2.2.1) a.2.2.1)
  let c3 := applySwap g.2.1 (applyA3 (invA3 g.2.2.2.2.2) a.2.2.2)
  applyP4 (invP4 g.1) (c0, c1, c2, c3)

def allQ2 : List Q2 := [.I, .X, .Z, .Y]
def allQ4 : List Q4 :=
  allQ2.flatMap fun a => allQ2.flatMap fun b => allQ2.flatMap fun c => allQ2.map fun d => (a, b, c, d)

def spanList (e1 f1 e2 f2 : Q4) : List Q4 :=
  let v3 := q4Add e1 f1
  let v5 := q4Add e1 e2
  let v6 := q4Add f1 e2
  let v7 := q4Add v3 e2
  [e1, f1, v3, e2, v5, v6, v7, f2, q4Add e1 f2, q4Add f1 f2, q4Add v3 f2,
   q4Add e2 f2, q4Add v5 f2, q4Add v6 f2, q4Add v7 f2]

def countNegWith (x : Q4) : List Q4 → Nat
  | [] => 0
  | y :: ys => (if !q4Symp x y && q4Neg x y then 1 else 0) + countNegWith x ys

def countNegPairs : List Q4 → Nat
  | [] => 0
  | x :: xs => countNegWith x xs + countNegPairs xs

def inPair3 (a b : Nat) : Bool :=
  match a with
  | 9 => b == 9 || b == 15 || b == 21 || b == 33
  | 15 => b == 9 || b == 15 || b == 21
  | 21 => b == 9 || b == 15 || b == 21 || b == 27
  | 27 => b == 21 || b == 27
  | 33 => b == 9
  | _ => false

def a3ToX : Q2 → Nat | .Z => 2 | .Y => 1 | _ => 0
def p4OfMask : Bool → Bool → Bool → Bool → Nat
  | false, false, false, false => 0
  | false, false, false, true => 18
  | false, false, true, false => 12
  | false, false, true, true => 16
  | false, true, false, false => 6
  | false, true, false, true => 10
  | false, true, true, false => 8
  | false, true, true, true => 9
  | true, false, false, false => 0
  | true, false, false, true => 4
  | true, false, true, false => 2
  | true, false, true, true => 3
  | true, true, false, false => 0
  | true, true, false, true => 1
  | true, true, true, false => 0
  | true, true, true, true => 0

def normV1 (a : Q4) : G4 :=
  let pi := p4OfMask (a.1 != .I) (a.2.1 != .I) (a.2.2.1 != .I) (a.2.2.2 != .I)
  let b := applyP4 pi a
  (pi, false, a3ToX b.1, a3ToX b.2.1, a3ToX b.2.2.1, a3ToX b.2.2.2)

def v1Reps : List Q4 :=
  [(Q2.X, Q2.I, Q2.I, Q2.I), (Q2.X, Q2.X, Q2.I, Q2.I), (Q2.X, Q2.X, Q2.X, Q2.I), (Q2.X, Q2.X, Q2.X, Q2.X)]

theorem hNormV1 : ∀ a b c d : Q2, (a, b, c, d) ≠ q4Zero →
    v1Reps.contains (applyG (normV1 (a, b, c, d)) (a, b, c, d)) = true := by
  intro a b c d h
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact absurd rfl h | decide

def isSympBasisQ4 (e1 f1 e2 f2 : Q4) : Bool :=
  q4Symp e1 f1 && q4Symp e2 f2 && !q4Symp e1 e2 && !q4Symp e1 f2 && !q4Symp f1 e2 && !q4Symp f1 f2

def checkWitness (e1 f1 e2 f2 : Q4) (m n : Nat) : Bool :=
  let pol := allQ4.filter fun x => x != q4Zero && !q4Symp e1 x && !q4Symp f1 x && !q4Symp e2 x && !q4Symp f2 x
  isSympBasisQ4 e1 f1 e2 f2 &&
  countNegPairs (spanList e1 f1 e2 f2) == 3 * m &&
  countNegPairs pol == 3 * n

def checkV2Table (v1 : Q4) (w : Nat) (reps : List Q4) (tbl : List (Q4 × G4)) : Bool :=
  (tbl.map Prod.fst == allQ4.filter fun x => x != q4Zero && q4Symp v1 x && decide (w ≤ q4Wt x) && decide (w ≤ q4Wt (q4Add v1 x))) &&
  tbl.all fun p =>
    applyG p.2 v1 == v1 &&
    (reps.contains (applyG p.2 p.1) || reps.contains (q4Add v1 (applyG p.2 p.1)))

def checkE2Table (v1 v2 : Q4) (w : Nat) (reps : List Q4) (tbl : List (Q4 × G4)) : Bool :=
  (tbl.map Prod.fst == allQ4.filter fun x =>
    x != q4Zero && !q4Symp v1 x && !q4Symp v2 x &&
    decide (w ≤ q4Wt x) && decide (w ≤ q4Wt (q4Add v1 x)) &&
    decide (w ≤ q4Wt (q4Add v2 x)) && decide (w ≤ q4Wt (q4Add (q4Add v1 v2) x))) &&
  tbl.all fun p =>
    applyG p.2 v1 == v1 &&
    (applyG p.2 v2 == v2 || applyG p.2 v2 == q4Add v1 v2) &&
    reps.contains (applyG p.2 p.1)

def checkOrbitFast (v1 v2 : Q4) (w : Nat) (e2s : List Q4) : Bool :=
  let perp12 := allQ4.filter fun x => x != q4Zero && !q4Symp v1 x && !q4Symp v2 x
  e2s.all fun e2 =>
    let perp123 := perp12.filter fun x => !q4Symp e2 x
    perp12.all fun f2 =>
      if q4Symp e2 f2 && q4Code f2 < q4Code (q4Add e2 f2) then
        let sp := spanList v1 v2 e2 f2
        if sp.all (fun x => decide (w ≤ q4Wt x)) then
          let c1 := countNegPairs sp
          let pol := perp123.filter fun x => !q4Symp f2 x
          let c2 := countNegPairs pol
          inPair3 c1 c2
        else true
      else true


lemma checkOrbitFast_append (v1 v2 : Q4) (w : Nat) (xs ys : List Q4)
    (hx : checkOrbitFast v1 v2 w xs = true) (hy : checkOrbitFast v1 v2 w ys = true) :
    checkOrbitFast v1 v2 w (xs ++ ys) = true := by
  simp only [checkOrbitFast, List.all_append, Bool.and_eq_true] at hx hy ⊢
  exact ⟨hx, hy⟩

theorem hWt4None :
    (allQ4.filter fun x => x != q4Zero && q4Symp (Q2.X, Q2.X, Q2.X, Q2.X) x &&
      decide (4 ≤ q4Wt x) && decide (4 ≤ q4Wt (q4Add (Q2.X, Q2.X, Q2.X, Q2.X) x))) = [] := by decide

def v2Reps_0 : List Q4 := [(Q2.Z, Q2.I, Q2.I, Q2.I), (Q2.Z, Q2.I, Q2.I, Q2.X), (Q2.Z, Q2.I, Q2.X, Q2.X), (Q2.Z, Q2.X, Q2.X, Q2.X)]
def v2Reps_1 : List Q4 := [(Q2.I, Q2.Z, Q2.I, Q2.X), (Q2.I, Q2.Z, Q2.X, Q2.X)]
def v2Reps_2 : List Q4 := [(Q2.I, Q2.X, Q2.Z, Q2.X), (Q2.Z, Q2.Z, Q2.Z, Q2.I), (Q2.Z, Q2.Z, Q2.Z, Q2.X), (Q2.Z, Q2.Z, Q2.Y, Q2.I), (Q2.Z, Q2.Z, Q2.Y, Q2.X)]
def v2Table_0 : List (Q4 × G4) := [
  ((Q2.Z, Q2.I, Q2.I, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.I, Q2.Z), (0, false, 0, 0, 0, 2)),
  ((Q2.Z, Q2.I, Q2.I, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.Z, Q2.I, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.I, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.Z, Q2.I, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.Z, Q2.I, Q2.Z, Q2.I), (1, false, 0, 0, 0, 2)),
  ((Q2.Z, Q2.I, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.Z, Q2.I, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 2)), ((Q2.Z, Q2.I, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 1)),
  ((Q2.Z, Q2.I, Q2.Y, Q2.I), (1, false, 0, 0, 0, 1)), ((Q2.Z, Q2.I, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)), ((Q2.Z, Q2.I, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 2)),
  ((Q2.Z, Q2.I, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 1)), ((Q2.Z, Q2.X, Q2.I, Q2.I), (3, false, 0, 0, 0, 0)), ((Q2.Z, Q2.X, Q2.I, Q2.X), (2, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.X, Q2.I, Q2.Z), (2, false, 0, 0, 0, 2)), ((Q2.Z, Q2.X, Q2.I, Q2.Y), (2, false, 0, 0, 0, 1)), ((Q2.Z, Q2.X, Q2.X, Q2.I), (4, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.X, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.Z, Q2.X, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.Z, Q2.X, Q2.Z, Q2.I), (4, false, 0, 0, 0, 2)), ((Q2.Z, Q2.X, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.Z, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 2)),
  ((Q2.Z, Q2.X, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 1)), ((Q2.Z, Q2.X, Q2.Y, Q2.I), (4, false, 0, 0, 0, 1)), ((Q2.Z, Q2.X, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)),
  ((Q2.Z, Q2.X, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 2)), ((Q2.Z, Q2.X, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 1)), ((Q2.Z, Q2.Z, Q2.I, Q2.I), (3, false, 0, 0, 0, 2)),
  ((Q2.Z, Q2.Z, Q2.I, Q2.X), (2, false, 0, 0, 2, 0)), ((Q2.Z, Q2.Z, Q2.I, Q2.Z), (2, false, 0, 0, 2, 2)), ((Q2.Z, Q2.Z, Q2.I, Q2.Y), (2, false, 0, 0, 2, 1)),
  ((Q2.Z, Q2.Z, Q2.X, Q2.I), (4, false, 0, 0, 2, 0)), ((Q2.Z, Q2.Z, Q2.X, Q2.X), (0, false, 0, 2, 0, 0)), ((Q2.Z, Q2.Z, Q2.X, Q2.Z), (0, false, 0, 2, 0, 2)),
  ((Q2.Z, Q2.Z, Q2.X, Q2.Y), (0, false, 0, 2, 0, 1)), ((Q2.Z, Q2.Z, Q2.Z, Q2.I), (4, false, 0, 0, 2, 2)), ((Q2.Z, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 2, 2, 0)),
  ((Q2.Z, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 2, 2, 2)), ((Q2.Z, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 2, 2, 1)), ((Q2.Z, Q2.Z, Q2.Y, Q2.I), (4, false, 0, 0, 2, 1)),
  ((Q2.Z, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 2, 1, 0)), ((Q2.Z, Q2.Z, Q2.Y, Q2.Z), (0, false, 0, 2, 1, 2)), ((Q2.Z, Q2.Z, Q2.Y, Q2.Y), (0, false, 0, 2, 1, 1)),
  ((Q2.Z, Q2.Y, Q2.I, Q2.I), (3, false, 0, 0, 0, 1)), ((Q2.Z, Q2.Y, Q2.I, Q2.X), (2, false, 0, 0, 1, 0)), ((Q2.Z, Q2.Y, Q2.I, Q2.Z), (2, false, 0, 0, 1, 2)),
  ((Q2.Z, Q2.Y, Q2.I, Q2.Y), (2, false, 0, 0, 1, 1)), ((Q2.Z, Q2.Y, Q2.X, Q2.I), (4, false, 0, 0, 1, 0)), ((Q2.Z, Q2.Y, Q2.X, Q2.X), (0, false, 0, 1, 0, 0)),
  ((Q2.Z, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 1, 0, 2)), ((Q2.Z, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 1, 0, 1)), ((Q2.Z, Q2.Y, Q2.Z, Q2.I), (4, false, 0, 0, 1, 2)),
  ((Q2.Z, Q2.Y, Q2.Z, Q2.X), (0, false, 0, 1, 2, 0)), ((Q2.Z, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 1, 2, 2)), ((Q2.Z, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 1, 2, 1)),
  ((Q2.Z, Q2.Y, Q2.Y, Q2.I), (4, false, 0, 0, 1, 1)), ((Q2.Z, Q2.Y, Q2.Y, Q2.X), (0, false, 0, 1, 1, 0)), ((Q2.Z, Q2.Y, Q2.Y, Q2.Z), (0, false, 0, 1, 1, 2)),
  ((Q2.Z, Q2.Y, Q2.Y, Q2.Y), (0, false, 0, 1, 1, 1)), ((Q2.Y, Q2.I, Q2.I, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.I, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.I, Q2.I, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.Y, Q2.I, Q2.I, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.Y, Q2.I, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.I, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.I, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.Y, Q2.I, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.Y, Q2.I, Q2.Z, Q2.I), (1, false, 0, 0, 0, 2)), ((Q2.Y, Q2.I, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.Y, Q2.I, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 2)),
  ((Q2.Y, Q2.I, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 1)), ((Q2.Y, Q2.I, Q2.Y, Q2.I), (1, false, 0, 0, 0, 1)), ((Q2.Y, Q2.I, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)),
  ((Q2.Y, Q2.I, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 2)), ((Q2.Y, Q2.I, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 1)), ((Q2.Y, Q2.X, Q2.I, Q2.I), (3, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.X, Q2.I, Q2.X), (2, false, 0, 0, 0, 0)), ((Q2.Y, Q2.X, Q2.I, Q2.Z), (2, false, 0, 0, 0, 2)), ((Q2.Y, Q2.X, Q2.I, Q2.Y), (2, false, 0, 0, 0, 1)),
  ((Q2.Y, Q2.X, Q2.X, Q2.I), (4, false, 0, 0, 0, 0)), ((Q2.Y, Q2.X, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)),
  ((Q2.Y, Q2.X, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.Y, Q2.X, Q2.Z, Q2.I), (4, false, 0, 0, 0, 2)), ((Q2.Y, Q2.X, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)),
  ((Q2.Y, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 2)), ((Q2.Y, Q2.X, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 1)), ((Q2.Y, Q2.X, Q2.Y, Q2.I), (4, false, 0, 0, 0, 1)),
  ((Q2.Y, Q2.X, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)), ((Q2.Y, Q2.X, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 2)), ((Q2.Y, Q2.X, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 1)),
  ((Q2.Y, Q2.Z, Q2.I, Q2.I), (3, false, 0, 0, 0, 2)), ((Q2.Y, Q2.Z, Q2.I, Q2.X), (2, false, 0, 0, 2, 0)), ((Q2.Y, Q2.Z, Q2.I, Q2.Z), (2, false, 0, 0, 2, 2)),
  ((Q2.Y, Q2.Z, Q2.I, Q2.Y), (2, false, 0, 0, 2, 1)), ((Q2.Y, Q2.Z, Q2.X, Q2.I), (4, false, 0, 0, 2, 0)), ((Q2.Y, Q2.Z, Q2.X, Q2.X), (0, false, 0, 2, 0, 0)),
  ((Q2.Y, Q2.Z, Q2.X, Q2.Z), (0, false, 0, 2, 0, 2)), ((Q2.Y, Q2.Z, Q2.X, Q2.Y), (0, false, 0, 2, 0, 1)), ((Q2.Y, Q2.Z, Q2.Z, Q2.I), (4, false, 0, 0, 2, 2)),
  ((Q2.Y, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 2, 2, 0)), ((Q2.Y, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 2, 2, 2)), ((Q2.Y, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 2, 2, 1)),
  ((Q2.Y, Q2.Z, Q2.Y, Q2.I), (4, false, 0, 0, 2, 1)), ((Q2.Y, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 2, 1, 0)), ((Q2.Y, Q2.Z, Q2.Y, Q2.Z), (0, false, 0, 2, 1, 2)),
  ((Q2.Y, Q2.Z, Q2.Y, Q2.Y), (0, false, 0, 2, 1, 1)), ((Q2.Y, Q2.Y, Q2.I, Q2.I), (3, false, 0, 0, 0, 1)), ((Q2.Y, Q2.Y, Q2.I, Q2.X), (2, false, 0, 0, 1, 0)),
  ((Q2.Y, Q2.Y, Q2.I, Q2.Z), (2, false, 0, 0, 1, 2)), ((Q2.Y, Q2.Y, Q2.I, Q2.Y), (2, false, 0, 0, 1, 1)), ((Q2.Y, Q2.Y, Q2.X, Q2.I), (4, false, 0, 0, 1, 0)),
  ((Q2.Y, Q2.Y, Q2.X, Q2.X), (0, false, 0, 1, 0, 0)), ((Q2.Y, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 1, 0, 2)), ((Q2.Y, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 1, 0, 1)),
  ((Q2.Y, Q2.Y, Q2.Z, Q2.I), (4, false, 0, 0, 1, 2)), ((Q2.Y, Q2.Y, Q2.Z, Q2.X), (0, false, 0, 1, 2, 0)), ((Q2.Y, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 1, 2, 2)),
  ((Q2.Y, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 1, 2, 1)), ((Q2.Y, Q2.Y, Q2.Y, Q2.I), (4, false, 0, 0, 1, 1)), ((Q2.Y, Q2.Y, Q2.Y, Q2.X), (0, false, 0, 1, 1, 0)),
  ((Q2.Y, Q2.Y, Q2.Y, Q2.Z), (0, false, 0, 1, 1, 2)), ((Q2.Y, Q2.Y, Q2.Y, Q2.Y), (0, false, 0, 1, 1, 1))
]
def v2Table_1 : List (Q4 × G4) := [
  ((Q2.I, Q2.Z, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.I, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.I, Q2.Z, Q2.I, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.I, Q2.Z, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)),
  ((Q2.I, Q2.Z, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.I, Q2.Z, Q2.Z, Q2.I), (1, false, 0, 0, 0, 2)), ((Q2.I, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)),
  ((Q2.I, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 2)), ((Q2.I, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 1)), ((Q2.I, Q2.Z, Q2.Y, Q2.I), (1, false, 0, 0, 0, 1)),
  ((Q2.I, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)), ((Q2.I, Q2.Z, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 2)), ((Q2.I, Q2.Z, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 1)),
  ((Q2.I, Q2.Y, Q2.I, Q2.X), (0, true, 2, 2, 0, 2)), ((Q2.I, Q2.Y, Q2.I, Q2.Z), (0, true, 2, 2, 0, 0)), ((Q2.I, Q2.Y, Q2.I, Q2.Y), (0, true, 2, 2, 0, 1)),
  ((Q2.I, Q2.Y, Q2.X, Q2.I), (1, true, 2, 2, 0, 2)), ((Q2.I, Q2.Y, Q2.X, Q2.X), (0, true, 2, 2, 2, 2)), ((Q2.I, Q2.Y, Q2.X, Q2.Z), (0, true, 2, 2, 2, 0)),
  ((Q2.I, Q2.Y, Q2.X, Q2.Y), (0, true, 2, 2, 2, 1)), ((Q2.I, Q2.Y, Q2.Z, Q2.I), (1, true, 2, 2, 0, 0)), ((Q2.I, Q2.Y, Q2.Z, Q2.X), (0, true, 2, 2, 0, 2)),
  ((Q2.I, Q2.Y, Q2.Z, Q2.Z), (0, true, 2, 2, 0, 0)), ((Q2.I, Q2.Y, Q2.Z, Q2.Y), (0, true, 2, 2, 0, 1)), ((Q2.I, Q2.Y, Q2.Y, Q2.I), (1, true, 2, 2, 0, 1)),
  ((Q2.I, Q2.Y, Q2.Y, Q2.X), (0, true, 2, 2, 1, 2)), ((Q2.I, Q2.Y, Q2.Y, Q2.Z), (0, true, 2, 2, 1, 0)), ((Q2.I, Q2.Y, Q2.Y, Q2.Y), (0, true, 2, 2, 1, 1)),
  ((Q2.X, Q2.Z, Q2.I, Q2.X), (0, true, 2, 2, 0, 2)), ((Q2.X, Q2.Z, Q2.I, Q2.Z), (0, true, 2, 2, 0, 0)), ((Q2.X, Q2.Z, Q2.I, Q2.Y), (0, true, 2, 2, 0, 1)),
  ((Q2.X, Q2.Z, Q2.X, Q2.I), (1, true, 2, 2, 0, 2)), ((Q2.X, Q2.Z, Q2.X, Q2.X), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.Z, Q2.X, Q2.Z), (0, true, 2, 2, 2, 0)),
  ((Q2.X, Q2.Z, Q2.X, Q2.Y), (0, true, 2, 2, 2, 1)), ((Q2.X, Q2.Z, Q2.Z, Q2.I), (1, true, 2, 2, 0, 0)), ((Q2.X, Q2.Z, Q2.Z, Q2.X), (0, true, 2, 2, 0, 2)),
  ((Q2.X, Q2.Z, Q2.Z, Q2.Z), (0, true, 2, 2, 0, 0)), ((Q2.X, Q2.Z, Q2.Z, Q2.Y), (0, true, 2, 2, 0, 1)), ((Q2.X, Q2.Z, Q2.Y, Q2.I), (1, true, 2, 2, 0, 1)),
  ((Q2.X, Q2.Z, Q2.Y, Q2.X), (0, true, 2, 2, 1, 2)), ((Q2.X, Q2.Z, Q2.Y, Q2.Z), (0, true, 2, 2, 1, 0)), ((Q2.X, Q2.Z, Q2.Y, Q2.Y), (0, true, 2, 2, 1, 1)),
  ((Q2.X, Q2.Y, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.Y, Q2.I, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.X, Q2.Y, Q2.I, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.X, Q2.Y, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.X, Q2.Y, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)),
  ((Q2.X, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.X, Q2.Y, Q2.Z, Q2.I), (1, false, 0, 0, 0, 2)), ((Q2.X, Q2.Y, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)),
  ((Q2.X, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 2)), ((Q2.X, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 1)), ((Q2.X, Q2.Y, Q2.Y, Q2.I), (1, false, 0, 0, 0, 1)),
  ((Q2.X, Q2.Y, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)), ((Q2.X, Q2.Y, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 2)), ((Q2.X, Q2.Y, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 1)),
  ((Q2.Z, Q2.I, Q2.I, Q2.X), (6, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.I, Q2.Z), (6, false, 0, 0, 0, 2)), ((Q2.Z, Q2.I, Q2.I, Q2.Y), (6, false, 0, 0, 0, 1)),
  ((Q2.Z, Q2.I, Q2.X, Q2.I), (7, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.X, Q2.X), (6, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.X, Q2.Z), (6, false, 0, 0, 0, 2)),
  ((Q2.Z, Q2.I, Q2.X, Q2.Y), (6, false, 0, 0, 0, 1)), ((Q2.Z, Q2.I, Q2.Z, Q2.I), (7, false, 0, 0, 0, 2)), ((Q2.Z, Q2.I, Q2.Z, Q2.X), (6, false, 0, 0, 2, 0)),
  ((Q2.Z, Q2.I, Q2.Z, Q2.Z), (6, false, 0, 0, 2, 2)), ((Q2.Z, Q2.I, Q2.Z, Q2.Y), (6, false, 0, 0, 2, 1)), ((Q2.Z, Q2.I, Q2.Y, Q2.I), (7, false, 0, 0, 0, 1)),
  ((Q2.Z, Q2.I, Q2.Y, Q2.X), (6, false, 0, 0, 1, 0)), ((Q2.Z, Q2.I, Q2.Y, Q2.Z), (6, false, 0, 0, 1, 2)), ((Q2.Z, Q2.I, Q2.Y, Q2.Y), (6, false, 0, 0, 1, 1)),
  ((Q2.Z, Q2.X, Q2.I, Q2.X), (6, true, 2, 2, 0, 2)), ((Q2.Z, Q2.X, Q2.I, Q2.Z), (6, true, 2, 2, 0, 0)), ((Q2.Z, Q2.X, Q2.I, Q2.Y), (6, true, 2, 2, 0, 1)),
  ((Q2.Z, Q2.X, Q2.X, Q2.I), (7, true, 2, 2, 0, 2)), ((Q2.Z, Q2.X, Q2.X, Q2.X), (6, true, 2, 2, 2, 2)), ((Q2.Z, Q2.X, Q2.X, Q2.Z), (6, true, 2, 2, 2, 0)),
  ((Q2.Z, Q2.X, Q2.X, Q2.Y), (6, true, 2, 2, 2, 1)), ((Q2.Z, Q2.X, Q2.Z, Q2.I), (7, true, 2, 2, 0, 0)), ((Q2.Z, Q2.X, Q2.Z, Q2.X), (6, true, 2, 2, 0, 2)),
  ((Q2.Z, Q2.X, Q2.Z, Q2.Z), (6, true, 2, 2, 0, 0)), ((Q2.Z, Q2.X, Q2.Z, Q2.Y), (6, true, 2, 2, 0, 1)), ((Q2.Z, Q2.X, Q2.Y, Q2.I), (7, true, 2, 2, 0, 1)),
  ((Q2.Z, Q2.X, Q2.Y, Q2.X), (6, true, 2, 2, 1, 2)), ((Q2.Z, Q2.X, Q2.Y, Q2.Z), (6, true, 2, 2, 1, 0)), ((Q2.Z, Q2.X, Q2.Y, Q2.Y), (6, true, 2, 2, 1, 1)),
  ((Q2.Y, Q2.I, Q2.I, Q2.X), (6, true, 2, 2, 0, 2)), ((Q2.Y, Q2.I, Q2.I, Q2.Z), (6, true, 2, 2, 0, 0)), ((Q2.Y, Q2.I, Q2.I, Q2.Y), (6, true, 2, 2, 0, 1)),
  ((Q2.Y, Q2.I, Q2.X, Q2.I), (7, true, 2, 2, 0, 2)), ((Q2.Y, Q2.I, Q2.X, Q2.X), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.I, Q2.X, Q2.Z), (6, true, 2, 2, 2, 0)),
  ((Q2.Y, Q2.I, Q2.X, Q2.Y), (6, true, 2, 2, 2, 1)), ((Q2.Y, Q2.I, Q2.Z, Q2.I), (7, true, 2, 2, 0, 0)), ((Q2.Y, Q2.I, Q2.Z, Q2.X), (6, true, 2, 2, 0, 2)),
  ((Q2.Y, Q2.I, Q2.Z, Q2.Z), (6, true, 2, 2, 0, 0)), ((Q2.Y, Q2.I, Q2.Z, Q2.Y), (6, true, 2, 2, 0, 1)), ((Q2.Y, Q2.I, Q2.Y, Q2.I), (7, true, 2, 2, 0, 1)),
  ((Q2.Y, Q2.I, Q2.Y, Q2.X), (6, true, 2, 2, 1, 2)), ((Q2.Y, Q2.I, Q2.Y, Q2.Z), (6, true, 2, 2, 1, 0)), ((Q2.Y, Q2.I, Q2.Y, Q2.Y), (6, true, 2, 2, 1, 1)),
  ((Q2.Y, Q2.X, Q2.I, Q2.X), (6, false, 0, 0, 0, 0)), ((Q2.Y, Q2.X, Q2.I, Q2.Z), (6, false, 0, 0, 0, 2)), ((Q2.Y, Q2.X, Q2.I, Q2.Y), (6, false, 0, 0, 0, 1)),
  ((Q2.Y, Q2.X, Q2.X, Q2.I), (7, false, 0, 0, 0, 0)), ((Q2.Y, Q2.X, Q2.X, Q2.X), (6, false, 0, 0, 0, 0)), ((Q2.Y, Q2.X, Q2.X, Q2.Z), (6, false, 0, 0, 0, 2)),
  ((Q2.Y, Q2.X, Q2.X, Q2.Y), (6, false, 0, 0, 0, 1)), ((Q2.Y, Q2.X, Q2.Z, Q2.I), (7, false, 0, 0, 0, 2)), ((Q2.Y, Q2.X, Q2.Z, Q2.X), (6, false, 0, 0, 2, 0)),
  ((Q2.Y, Q2.X, Q2.Z, Q2.Z), (6, false, 0, 0, 2, 2)), ((Q2.Y, Q2.X, Q2.Z, Q2.Y), (6, false, 0, 0, 2, 1)), ((Q2.Y, Q2.X, Q2.Y, Q2.I), (7, false, 0, 0, 0, 1)),
  ((Q2.Y, Q2.X, Q2.Y, Q2.X), (6, false, 0, 0, 1, 0)), ((Q2.Y, Q2.X, Q2.Y, Q2.Z), (6, false, 0, 0, 1, 2)), ((Q2.Y, Q2.X, Q2.Y, Q2.Y), (6, false, 0, 0, 1, 1))
]
def v2Table_2 : List (Q4 × G4) := [
  ((Q2.I, Q2.X, Q2.Z, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.I, Q2.X, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.I, Q2.X, Q2.Y, Q2.X), (0, true, 2, 2, 2, 2)), ((Q2.I, Q2.X, Q2.Y, Q2.Z), (0, true, 2, 2, 2, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.Y), (0, true, 2, 2, 2, 1)),
  ((Q2.I, Q2.Z, Q2.X, Q2.X), (2, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.X, Q2.Z), (2, false, 0, 0, 0, 2)), ((Q2.I, Q2.Z, Q2.X, Q2.Y), (2, false, 0, 0, 0, 1)),
  ((Q2.I, Q2.Y, Q2.X, Q2.X), (2, true, 2, 2, 2, 2)), ((Q2.I, Q2.Y, Q2.X, Q2.Z), (2, true, 2, 2, 2, 0)), ((Q2.I, Q2.Y, Q2.X, Q2.Y), (2, true, 2, 2, 2, 1)),
  ((Q2.X, Q2.I, Q2.Z, Q2.X), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.I, Q2.Z, Q2.Z), (0, true, 2, 2, 2, 0)), ((Q2.X, Q2.I, Q2.Z, Q2.Y), (0, true, 2, 2, 2, 1)),
  ((Q2.X, Q2.I, Q2.Y, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.Y, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.X, Q2.I, Q2.Y, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.X, Q2.Z, Q2.I, Q2.X), (2, true, 2, 2, 2, 2)), ((Q2.X, Q2.Z, Q2.I, Q2.Z), (2, true, 2, 2, 2, 0)), ((Q2.X, Q2.Z, Q2.I, Q2.Y), (2, true, 2, 2, 2, 1)),
  ((Q2.X, Q2.Y, Q2.I, Q2.X), (2, false, 0, 0, 0, 0)), ((Q2.X, Q2.Y, Q2.I, Q2.Z), (2, false, 0, 0, 0, 2)), ((Q2.X, Q2.Y, Q2.I, Q2.Y), (2, false, 0, 0, 0, 1)),
  ((Q2.Z, Q2.I, Q2.X, Q2.X), (8, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.X, Q2.Z), (8, false, 0, 0, 0, 2)), ((Q2.Z, Q2.I, Q2.X, Q2.Y), (8, false, 0, 0, 0, 1)),
  ((Q2.Z, Q2.X, Q2.I, Q2.X), (8, true, 2, 2, 2, 2)), ((Q2.Z, Q2.X, Q2.I, Q2.Z), (8, true, 2, 2, 2, 0)), ((Q2.Z, Q2.X, Q2.I, Q2.Y), (8, true, 2, 2, 2, 1)),
  ((Q2.Z, Q2.Z, Q2.Z, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 2)),
  ((Q2.Z, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.Z, Q2.Z, Q2.Y, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Z, Q2.Y, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.Z, Q2.Z, Q2.Y, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.Z, Q2.Y, Q2.Z, Q2.I), (2, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Y, Q2.Z, Q2.X), (2, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.Z, Q2.Z), (2, false, 0, 0, 0, 2)), ((Q2.Z, Q2.Y, Q2.Z, Q2.Y), (2, false, 0, 0, 0, 1)),
  ((Q2.Z, Q2.Y, Q2.Y, Q2.I), (8, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.Y, Q2.X), (8, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.Y, Q2.Z), (8, false, 0, 0, 0, 2)),
  ((Q2.Z, Q2.Y, Q2.Y, Q2.Y), (8, false, 0, 0, 0, 1)), ((Q2.Y, Q2.I, Q2.X, Q2.X), (8, true, 2, 2, 2, 2)), ((Q2.Y, Q2.I, Q2.X, Q2.Z), (8, true, 2, 2, 2, 0)),
  ((Q2.Y, Q2.I, Q2.X, Q2.Y), (8, true, 2, 2, 2, 1)), ((Q2.Y, Q2.X, Q2.I, Q2.X), (8, false, 0, 0, 0, 0)), ((Q2.Y, Q2.X, Q2.I, Q2.Z), (8, false, 0, 0, 0, 2)),
  ((Q2.Y, Q2.X, Q2.I, Q2.Y), (8, false, 0, 0, 0, 1)), ((Q2.Y, Q2.Z, Q2.Z, Q2.I), (8, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.Z, Q2.X), (8, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Z, Q2.Z, Q2.Z), (8, false, 0, 0, 0, 2)), ((Q2.Y, Q2.Z, Q2.Z, Q2.Y), (8, false, 0, 0, 0, 1)), ((Q2.Y, Q2.Z, Q2.Y, Q2.I), (2, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Z, Q2.Y, Q2.X), (2, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.Y, Q2.Z), (2, false, 0, 0, 0, 2)), ((Q2.Y, Q2.Z, Q2.Y, Q2.Y), (2, false, 0, 0, 0, 1)),
  ((Q2.Y, Q2.Y, Q2.Z, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.Z, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 2)),
  ((Q2.Y, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.Y, Q2.Y, Q2.Y, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.Y, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Y, Q2.Y, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.Y, Q2.Y, Q2.Y, Q2.Y), (0, false, 0, 0, 0, 1))
]
def e2Reps_0 : List Q4 := [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.X, Q2.X)]
def e2Reps_1 : List Q4 := [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.I), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.X, Q2.I), (Q2.I, Q2.X, Q2.X, Q2.X), (Q2.X, Q2.I, Q2.I, Q2.Z), (Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z)]
def e2Reps_2 : List Q4 := [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.X, Q2.I, Q2.I), (Q2.I, Q2.X, Q2.I, Q2.X), (Q2.I, Q2.X, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.Z, Q2.Z), (Q2.I, Q2.X, Q2.Z, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.Z), (Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.I, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z)]
def e2Reps_3 : List Q4 := [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.X, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.Z, Q2.Z), (Q2.I, Q2.X, Q2.Z, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.Z), (Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z), (Q2.X, Q2.Z, Q2.Z, Q2.Z), (Q2.X, Q2.Z, Q2.Z, Q2.Y)]
def e2Reps_4 : List Q4 := [(Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.I, Q2.Z), (Q2.I, Q2.X, Q2.I, Q2.Y), (Q2.I, Q2.X, Q2.X, Q2.Z), (Q2.I, Q2.X, Q2.X, Q2.Y), (Q2.X, Q2.I, Q2.X, Q2.I), (Q2.X, Q2.I, Q2.X, Q2.X), (Q2.X, Q2.X, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.I), (Q2.Z, Q2.Z, Q2.X, Q2.I), (Q2.Z, Q2.Z, Q2.X, Q2.X), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.I, Q2.Y), (Q2.Z, Q2.Y, Q2.X, Q2.Z), (Q2.Z, Q2.Y, Q2.X, Q2.Y), (Q2.Y, Q2.Z, Q2.I, Q2.I), (Q2.Y, Q2.Z, Q2.X, Q2.I), (Q2.Y, Q2.Z, Q2.X, Q2.X), (Q2.Y, Q2.Y, Q2.I, Q2.Z), (Q2.Y, Q2.Y, Q2.I, Q2.Y), (Q2.Y, Q2.Y, Q2.X, Q2.Z), (Q2.Y, Q2.Y, Q2.X, Q2.Y)]
def e2Reps_5 : List Q4 := [(Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.I, Q2.Y, Q2.Y), (Q2.I, Q2.X, Q2.I, Q2.Z), (Q2.I, Q2.X, Q2.I, Q2.Y), (Q2.I, Q2.X, Q2.X, Q2.Z), (Q2.I, Q2.X, Q2.X, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.X), (Q2.X, Q2.I, Q2.Z, Q2.Z), (Q2.X, Q2.I, Q2.Z, Q2.Y), (Q2.X, Q2.I, Q2.Y, Q2.Y), (Q2.X, Q2.X, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.I), (Q2.Z, Q2.Z, Q2.I, Q2.X), (Q2.Z, Q2.Z, Q2.Z, Q2.Z), (Q2.Z, Q2.Z, Q2.Z, Q2.Y), (Q2.Z, Q2.Z, Q2.Y, Q2.Y), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.I, Q2.Y), (Q2.Z, Q2.Y, Q2.X, Q2.Z), (Q2.Z, Q2.Y, Q2.X, Q2.Y), (Q2.Y, Q2.Z, Q2.I, Q2.I), (Q2.Y, Q2.Z, Q2.I, Q2.X), (Q2.Y, Q2.Z, Q2.Z, Q2.Z), (Q2.Y, Q2.Z, Q2.Z, Q2.Y), (Q2.Y, Q2.Z, Q2.Y, Q2.Y), (Q2.Y, Q2.Y, Q2.I, Q2.Z), (Q2.Y, Q2.Y, Q2.I, Q2.Y), (Q2.Y, Q2.Y, Q2.X, Q2.Z), (Q2.Y, Q2.Y, Q2.X, Q2.Y)]
def e2Reps_6 : List Q4 := [(Q2.X, Q2.Z, Q2.Z, Q2.Z), (Q2.X, Q2.Z, Q2.Z, Q2.Y), (Q2.X, Q2.Y, Q2.Z, Q2.Z), (Q2.X, Q2.Y, Q2.Z, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.Z), (Q2.Z, Q2.Z, Q2.I, Q2.Y), (Q2.Z, Q2.Z, Q2.X, Q2.X), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.X, Q2.X), (Q2.Y, Q2.Z, Q2.I, Q2.Z), (Q2.Y, Q2.Z, Q2.X, Q2.X)]
def e2Reps_7 : List Q4 := [(Q2.X, Q2.Z, Q2.Y, Q2.X)]
def e2Reps_8 : List Q4 := [(Q2.I, Q2.Z, Q2.Y, Q2.Z)]
def e2Reps_9 : List Q4 := [(Q2.X, Q2.Z, Q2.Z, Q2.X), (Q2.Z, Q2.Y, Q2.X, Q2.X)]
def e2Reps_10 : List Q4 := [(Q2.I, Q2.Z, Q2.Z, Q2.Z), (Q2.I, Q2.Z, Q2.Z, Q2.Y), (Q2.Z, Q2.Y, Q2.I, Q2.Z)]
def e2Table_0 : List (Q4 × G4) := [
  ((Q2.I, Q2.I, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.I, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.I, Q2.I, Q2.I, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.I, Q2.I, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)),
  ((Q2.I, Q2.I, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.I, Q2.I, Q2.Z, Q2.I), (1, false, 0, 0, 0, 2)), ((Q2.I, Q2.I, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)),
  ((Q2.I, Q2.I, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 2)), ((Q2.I, Q2.I, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 1)), ((Q2.I, Q2.I, Q2.Y, Q2.I), (1, false, 0, 0, 0, 1)),
  ((Q2.I, Q2.I, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)), ((Q2.I, Q2.I, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 2)), ((Q2.I, Q2.I, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 1)),
  ((Q2.I, Q2.X, Q2.I, Q2.I), (3, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.I, Q2.X), (2, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.I, Q2.Z), (2, false, 0, 0, 0, 2)),
  ((Q2.I, Q2.X, Q2.I, Q2.Y), (2, false, 0, 0, 0, 1)), ((Q2.I, Q2.X, Q2.X, Q2.I), (4, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.I, Q2.X, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)), ((Q2.I, Q2.X, Q2.Z, Q2.I), (4, false, 0, 0, 0, 2)),
  ((Q2.I, Q2.X, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.I, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 2)), ((Q2.I, Q2.X, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 1)),
  ((Q2.I, Q2.X, Q2.Y, Q2.I), (4, false, 0, 0, 0, 1)), ((Q2.I, Q2.X, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 2)),
  ((Q2.I, Q2.X, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 1)), ((Q2.I, Q2.Z, Q2.I, Q2.I), (3, false, 0, 0, 0, 2)), ((Q2.I, Q2.Z, Q2.I, Q2.X), (2, false, 0, 0, 2, 0)),
  ((Q2.I, Q2.Z, Q2.I, Q2.Z), (2, false, 0, 0, 2, 2)), ((Q2.I, Q2.Z, Q2.I, Q2.Y), (2, false, 0, 0, 2, 1)), ((Q2.I, Q2.Z, Q2.X, Q2.I), (4, false, 0, 0, 2, 0)),
  ((Q2.I, Q2.Z, Q2.X, Q2.X), (0, false, 0, 2, 0, 0)), ((Q2.I, Q2.Z, Q2.X, Q2.Z), (0, false, 0, 2, 0, 2)), ((Q2.I, Q2.Z, Q2.X, Q2.Y), (0, false, 0, 2, 0, 1)),
  ((Q2.I, Q2.Z, Q2.Z, Q2.I), (4, false, 0, 0, 2, 2)), ((Q2.I, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 2, 2, 0)), ((Q2.I, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 2, 2, 2)),
  ((Q2.I, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 2, 2, 1)), ((Q2.I, Q2.Z, Q2.Y, Q2.I), (4, false, 0, 0, 2, 1)), ((Q2.I, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 2, 1, 0)),
  ((Q2.I, Q2.Z, Q2.Y, Q2.Z), (0, false, 0, 2, 1, 2)), ((Q2.I, Q2.Z, Q2.Y, Q2.Y), (0, false, 0, 2, 1, 1)), ((Q2.I, Q2.Y, Q2.I, Q2.I), (3, false, 0, 0, 0, 1)),
  ((Q2.I, Q2.Y, Q2.I, Q2.X), (2, false, 0, 0, 1, 0)), ((Q2.I, Q2.Y, Q2.I, Q2.Z), (2, false, 0, 0, 1, 2)), ((Q2.I, Q2.Y, Q2.I, Q2.Y), (2, false, 0, 0, 1, 1)),
  ((Q2.I, Q2.Y, Q2.X, Q2.I), (4, false, 0, 0, 1, 0)), ((Q2.I, Q2.Y, Q2.X, Q2.X), (0, false, 0, 1, 0, 0)), ((Q2.I, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 1, 0, 2)),
  ((Q2.I, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 1, 0, 1)), ((Q2.I, Q2.Y, Q2.Z, Q2.I), (4, false, 0, 0, 1, 2)), ((Q2.I, Q2.Y, Q2.Z, Q2.X), (0, false, 0, 1, 2, 0)),
  ((Q2.I, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 1, 2, 2)), ((Q2.I, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 1, 2, 1)), ((Q2.I, Q2.Y, Q2.Y, Q2.I), (4, false, 0, 0, 1, 1)),
  ((Q2.I, Q2.Y, Q2.Y, Q2.X), (0, false, 0, 1, 1, 0)), ((Q2.I, Q2.Y, Q2.Y, Q2.Z), (0, false, 0, 1, 1, 2)), ((Q2.I, Q2.Y, Q2.Y, Q2.Y), (0, false, 0, 1, 1, 1))
]
def e2Table_1 : List (Q4 × G4) := [
  ((Q2.I, Q2.I, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.X, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.I, Q2.Z, Q2.I), (0, false, 0, 0, 2, 0)), ((Q2.I, Q2.I, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.I, Q2.I, Q2.Y, Q2.I), (0, false, 0, 0, 1, 0)),
  ((Q2.I, Q2.I, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)), ((Q2.I, Q2.X, Q2.I, Q2.I), (2, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.I, Q2.X), (2, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.X, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Z, Q2.I), (0, false, 0, 0, 2, 0)),
  ((Q2.I, Q2.X, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.I), (0, false, 0, 0, 1, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)),
  ((Q2.I, Q2.Z, Q2.I, Q2.I), (2, false, 0, 0, 2, 0)), ((Q2.I, Q2.Z, Q2.I, Q2.X), (2, false, 0, 0, 2, 0)), ((Q2.I, Q2.Z, Q2.X, Q2.I), (0, false, 0, 2, 0, 0)),
  ((Q2.I, Q2.Z, Q2.X, Q2.X), (0, false, 0, 2, 0, 0)), ((Q2.I, Q2.Z, Q2.Z, Q2.I), (0, false, 0, 2, 2, 0)), ((Q2.I, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 2, 2, 0)),
  ((Q2.I, Q2.Z, Q2.Y, Q2.I), (0, false, 0, 2, 1, 0)), ((Q2.I, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 2, 1, 0)), ((Q2.I, Q2.Y, Q2.I, Q2.I), (2, false, 0, 0, 1, 0)),
  ((Q2.I, Q2.Y, Q2.I, Q2.X), (2, false, 0, 0, 1, 0)), ((Q2.I, Q2.Y, Q2.X, Q2.I), (0, false, 0, 1, 0, 0)), ((Q2.I, Q2.Y, Q2.X, Q2.X), (0, false, 0, 1, 0, 0)),
  ((Q2.I, Q2.Y, Q2.Z, Q2.I), (0, false, 0, 1, 2, 0)), ((Q2.I, Q2.Y, Q2.Z, Q2.X), (0, false, 0, 1, 2, 0)), ((Q2.I, Q2.Y, Q2.Y, Q2.I), (0, false, 0, 1, 1, 0)),
  ((Q2.I, Q2.Y, Q2.Y, Q2.X), (0, false, 0, 1, 1, 0)), ((Q2.X, Q2.I, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.I, Q2.Y), (0, true, 2, 0, 0, 2)),
  ((Q2.X, Q2.I, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.X, Q2.Y), (0, true, 2, 0, 2, 2)), ((Q2.X, Q2.I, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 0)),
  ((Q2.X, Q2.I, Q2.Z, Q2.Y), (0, true, 2, 0, 0, 2)), ((Q2.X, Q2.I, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 0)), ((Q2.X, Q2.I, Q2.Y, Q2.Y), (0, true, 2, 0, 1, 2)),
  ((Q2.X, Q2.X, Q2.I, Q2.Z), (2, false, 0, 0, 0, 0)), ((Q2.X, Q2.X, Q2.I, Q2.Y), (2, true, 2, 0, 2, 2)), ((Q2.X, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.X, Q2.X, Q2.Y), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 0)), ((Q2.X, Q2.X, Q2.Z, Q2.Y), (0, true, 2, 2, 0, 2)),
  ((Q2.X, Q2.X, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 0)), ((Q2.X, Q2.X, Q2.Y, Q2.Y), (0, true, 2, 2, 1, 2)), ((Q2.X, Q2.Z, Q2.I, Q2.Z), (2, false, 0, 0, 2, 0)),
  ((Q2.X, Q2.Z, Q2.I, Q2.Y), (2, true, 2, 0, 0, 2)), ((Q2.X, Q2.Z, Q2.X, Q2.Z), (0, false, 0, 2, 0, 0)), ((Q2.X, Q2.Z, Q2.X, Q2.Y), (0, true, 2, 0, 2, 2)),
  ((Q2.X, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 2, 2, 0)), ((Q2.X, Q2.Z, Q2.Z, Q2.Y), (0, true, 2, 0, 0, 2)), ((Q2.X, Q2.Z, Q2.Y, Q2.Z), (0, false, 0, 2, 1, 0)),
  ((Q2.X, Q2.Z, Q2.Y, Q2.Y), (0, true, 2, 0, 1, 2)), ((Q2.X, Q2.Y, Q2.I, Q2.Z), (2, false, 0, 0, 1, 0)), ((Q2.X, Q2.Y, Q2.I, Q2.Y), (2, true, 2, 0, 1, 2)),
  ((Q2.X, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 1, 0, 0)), ((Q2.X, Q2.Y, Q2.X, Q2.Y), (0, true, 2, 1, 2, 2)), ((Q2.X, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 1, 2, 0)),
  ((Q2.X, Q2.Y, Q2.Z, Q2.Y), (0, true, 2, 1, 0, 2)), ((Q2.X, Q2.Y, Q2.Y, Q2.Z), (0, false, 0, 1, 1, 0)), ((Q2.X, Q2.Y, Q2.Y, Q2.Y), (0, true, 2, 1, 1, 2))
]
def e2Table_2 : List (Q4 × G4) := [
  ((Q2.I, Q2.I, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.I, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.Y, Q2.Z), (0, true, 2, 0, 2, 2)),
  ((Q2.I, Q2.I, Q2.Y, Q2.Y), (0, true, 2, 0, 2, 2)), ((Q2.I, Q2.X, Q2.I, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.Z), (0, true, 2, 2, 2, 2)), ((Q2.I, Q2.X, Q2.Y, Q2.Y), (0, true, 2, 2, 2, 2)),
  ((Q2.I, Q2.Z, Q2.I, Q2.I), (0, false, 0, 2, 0, 0)), ((Q2.I, Q2.Z, Q2.I, Q2.X), (0, false, 0, 2, 0, 0)), ((Q2.I, Q2.Z, Q2.X, Q2.I), (1, false, 0, 2, 0, 0)),
  ((Q2.I, Q2.Z, Q2.X, Q2.X), (0, false, 0, 2, 0, 0)), ((Q2.I, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 2, 0, 0)), ((Q2.I, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 2, 0, 0)),
  ((Q2.I, Q2.Z, Q2.Y, Q2.Z), (0, true, 2, 0, 2, 2)), ((Q2.I, Q2.Z, Q2.Y, Q2.Y), (0, true, 2, 0, 2, 2)), ((Q2.I, Q2.Y, Q2.I, Q2.I), (0, false, 0, 1, 0, 0)),
  ((Q2.I, Q2.Y, Q2.I, Q2.X), (0, false, 0, 1, 0, 0)), ((Q2.I, Q2.Y, Q2.X, Q2.I), (1, false, 0, 1, 0, 0)), ((Q2.I, Q2.Y, Q2.X, Q2.X), (0, false, 0, 1, 0, 0)),
  ((Q2.I, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 1, 0, 0)), ((Q2.I, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 1, 0, 0)), ((Q2.I, Q2.Y, Q2.Y, Q2.Z), (0, true, 2, 1, 2, 2)),
  ((Q2.I, Q2.Y, Q2.Y, Q2.Y), (0, true, 2, 1, 2, 2)), ((Q2.X, Q2.I, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.I, Q2.Y), (0, true, 2, 0, 2, 2)),
  ((Q2.X, Q2.I, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.X, Q2.Y), (0, true, 2, 0, 2, 2)), ((Q2.X, Q2.I, Q2.Z, Q2.I), (1, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.I, Q2.Z, Q2.X), (1, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.Y, Q2.I), (1, true, 2, 0, 2, 2)), ((Q2.X, Q2.I, Q2.Y, Q2.X), (1, true, 2, 0, 2, 2)),
  ((Q2.X, Q2.X, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.X, Q2.I, Q2.Y), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.X, Q2.X, Q2.Y), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.X, Q2.Z, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.X, Q2.X, Q2.Z, Q2.X), (1, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.X, Q2.Y, Q2.I), (1, true, 2, 2, 2, 2)), ((Q2.X, Q2.X, Q2.Y, Q2.X), (1, true, 2, 2, 2, 2)), ((Q2.X, Q2.Z, Q2.I, Q2.Z), (0, false, 0, 2, 0, 0)),
  ((Q2.X, Q2.Z, Q2.I, Q2.Y), (0, true, 2, 0, 2, 2)), ((Q2.X, Q2.Z, Q2.X, Q2.Z), (0, false, 0, 2, 0, 0)), ((Q2.X, Q2.Z, Q2.X, Q2.Y), (0, true, 2, 0, 2, 2)),
  ((Q2.X, Q2.Z, Q2.Z, Q2.I), (1, false, 0, 2, 0, 0)), ((Q2.X, Q2.Z, Q2.Z, Q2.X), (1, false, 0, 2, 0, 0)), ((Q2.X, Q2.Z, Q2.Y, Q2.I), (1, true, 2, 0, 2, 2)),
  ((Q2.X, Q2.Z, Q2.Y, Q2.X), (1, true, 2, 0, 2, 2)), ((Q2.X, Q2.Y, Q2.I, Q2.Z), (0, false, 0, 1, 0, 0)), ((Q2.X, Q2.Y, Q2.I, Q2.Y), (0, true, 2, 1, 2, 2)),
  ((Q2.X, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 1, 0, 0)), ((Q2.X, Q2.Y, Q2.X, Q2.Y), (0, true, 2, 1, 2, 2)), ((Q2.X, Q2.Y, Q2.Z, Q2.I), (1, false, 0, 1, 0, 0)),
  ((Q2.X, Q2.Y, Q2.Z, Q2.X), (1, false, 0, 1, 0, 0)), ((Q2.X, Q2.Y, Q2.Y, Q2.I), (1, true, 2, 1, 2, 2)), ((Q2.X, Q2.Y, Q2.Y, Q2.X), (1, true, 2, 1, 2, 2))
]
def e2Table_3 : List (Q4 × G4) := [
  ((Q2.I, Q2.I, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.I, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.Y, Q2.Z), (0, true, 2, 2, 2, 2)),
  ((Q2.I, Q2.I, Q2.Y, Q2.Y), (0, true, 2, 2, 2, 2)), ((Q2.I, Q2.X, Q2.I, Q2.I), (3, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.I, Q2.X), (2, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.X, Q2.I), (4, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.Z), (0, true, 2, 2, 2, 2)), ((Q2.I, Q2.X, Q2.Y, Q2.Y), (0, true, 2, 2, 2, 2)),
  ((Q2.I, Q2.Z, Q2.I, Q2.Z), (2, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.I, Q2.Y), (2, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.X, Q2.Z), (2, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.Z, Q2.X, Q2.Y), (2, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.Z, Q2.I), (4, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.Z, Q2.X), (4, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.Z, Q2.Y, Q2.I), (4, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.Y, Q2.X), (4, false, 0, 0, 0, 0)), ((Q2.I, Q2.Y, Q2.I, Q2.Z), (2, true, 2, 2, 2, 2)),
  ((Q2.I, Q2.Y, Q2.I, Q2.Y), (2, true, 2, 2, 2, 2)), ((Q2.I, Q2.Y, Q2.X, Q2.Z), (2, true, 2, 2, 2, 2)), ((Q2.I, Q2.Y, Q2.X, Q2.Y), (2, true, 2, 2, 2, 2)),
  ((Q2.I, Q2.Y, Q2.Z, Q2.I), (4, true, 2, 2, 2, 2)), ((Q2.I, Q2.Y, Q2.Z, Q2.X), (4, true, 2, 2, 2, 2)), ((Q2.I, Q2.Y, Q2.Y, Q2.I), (4, true, 2, 2, 2, 2)),
  ((Q2.I, Q2.Y, Q2.Y, Q2.X), (4, true, 2, 2, 2, 2)), ((Q2.X, Q2.I, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.I, Q2.Y), (0, true, 2, 2, 2, 2)),
  ((Q2.X, Q2.I, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.X, Q2.Y), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.I, Q2.Z, Q2.I), (1, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.I, Q2.Z, Q2.X), (1, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.Y, Q2.I), (1, true, 2, 2, 2, 2)), ((Q2.X, Q2.I, Q2.Y, Q2.X), (1, true, 2, 2, 2, 2)),
  ((Q2.X, Q2.X, Q2.I, Q2.Z), (2, false, 0, 0, 0, 0)), ((Q2.X, Q2.X, Q2.I, Q2.Y), (2, true, 2, 2, 2, 2)), ((Q2.X, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.X, Q2.X, Q2.Y), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.X, Q2.Z, Q2.I), (4, false, 0, 0, 0, 0)), ((Q2.X, Q2.X, Q2.Z, Q2.X), (1, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.X, Q2.Y, Q2.I), (4, true, 2, 2, 2, 2)), ((Q2.X, Q2.X, Q2.Y, Q2.X), (1, true, 2, 2, 2, 2)), ((Q2.X, Q2.Z, Q2.I, Q2.I), (3, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.Z, Q2.I, Q2.X), (3, false, 0, 0, 0, 0)), ((Q2.X, Q2.Z, Q2.X, Q2.I), (5, false, 0, 0, 0, 0)), ((Q2.X, Q2.Z, Q2.X, Q2.X), (3, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.Z, Q2.Y, Q2.Z), (1, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.Z, Q2.Y, Q2.Y), (3, true, 2, 2, 2, 2)), ((Q2.X, Q2.Y, Q2.I, Q2.I), (3, true, 2, 2, 2, 2)), ((Q2.X, Q2.Y, Q2.I, Q2.X), (3, true, 2, 2, 2, 2)),
  ((Q2.X, Q2.Y, Q2.X, Q2.I), (5, true, 2, 2, 2, 2)), ((Q2.X, Q2.Y, Q2.X, Q2.X), (3, true, 2, 2, 2, 2)), ((Q2.X, Q2.Y, Q2.Z, Q2.Z), (3, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.Y, Q2.Z, Q2.Y), (1, true, 2, 2, 2, 2)), ((Q2.X, Q2.Y, Q2.Y, Q2.Z), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.Y, Q2.Y, Q2.Y), (0, true, 2, 2, 2, 2))
]
def e2Table_4 : List (Q4 × G4) := [
  ((Q2.I, Q2.I, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.I, Q2.I, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)),
  ((Q2.I, Q2.X, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.I, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.X, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 0)), ((Q2.I, Q2.X, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 0)),
  ((Q2.I, Q2.X, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 0)), ((Q2.X, Q2.I, Q2.X, Q2.I), (0, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.I, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.Z, Q2.I), (0, false, 0, 0, 2, 0)), ((Q2.X, Q2.I, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)),
  ((Q2.X, Q2.I, Q2.Y, Q2.I), (0, false, 0, 0, 1, 0)), ((Q2.X, Q2.I, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)), ((Q2.X, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.X, Q2.X, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.X, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 0)), ((Q2.X, Q2.X, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 0)),
  ((Q2.X, Q2.X, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 0)), ((Q2.X, Q2.X, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 0)), ((Q2.Z, Q2.Z, Q2.I, Q2.I), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Z, Q2.X, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.Z, Q2.I), (0, false, 0, 0, 2, 0)),
  ((Q2.Z, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.Z, Q2.Z, Q2.Y, Q2.I), (0, false, 0, 0, 1, 0)), ((Q2.Z, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)),
  ((Q2.Z, Q2.Y, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.I, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 0)), ((Q2.Z, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 0)),
  ((Q2.Z, Q2.Y, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 0)), ((Q2.Z, Q2.Y, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 0)), ((Q2.Y, Q2.Z, Q2.I, Q2.I), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Z, Q2.X, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.Z, Q2.I), (0, false, 0, 0, 2, 0)),
  ((Q2.Y, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 0, 2, 0)), ((Q2.Y, Q2.Z, Q2.Y, Q2.I), (0, false, 0, 0, 1, 0)), ((Q2.Y, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 0, 1, 0)),
  ((Q2.Y, Q2.Y, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.I, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 0, 2, 0)), ((Q2.Y, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 0, 2, 0)),
  ((Q2.Y, Q2.Y, Q2.Y, Q2.Z), (0, false, 0, 0, 1, 0)), ((Q2.Y, Q2.Y, Q2.Y, Q2.Y), (0, false, 0, 0, 1, 0))
]
def e2Table_5 : List (Q4 × G4) := [
  ((Q2.I, Q2.I, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.I, Q2.Y, Q2.Z), (1, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.I, Q2.Y, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.I, Q2.Y), (0, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.X, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Z, Q2.I), (1, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.X, Q2.Z, Q2.X), (1, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.I, Q2.X, Q2.Y, Q2.X), (1, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.I, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.I, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.Y, Q2.Z), (1, false, 0, 0, 0, 0)), ((Q2.X, Q2.I, Q2.Y, Q2.Y), (0, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.X, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.X, Q2.X, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.X, Q2.Z, Q2.X), (1, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.X, Q2.Y, Q2.X), (1, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.I, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Z, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Z, Q2.Y, Q2.Z), (1, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.Y, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Y, Q2.I, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Y, Q2.Z, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.Z, Q2.X), (1, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.Y, Q2.I), (1, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Y, Q2.Y, Q2.X), (1, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.I, Q2.I), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.I, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Z, Q2.X, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Z, Q2.Y, Q2.Z), (1, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.Y, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Y, Q2.I, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Y, Q2.Z, Q2.I), (1, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.Z, Q2.X), (1, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.Y, Q2.I), (1, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Y, Q2.Y, Q2.X), (1, false, 0, 0, 0, 0))
]
def e2Table_6 : List (Q4 × G4) := [
  ((Q2.X, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.Y, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.X, Q2.Y, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.X, Q2.Y, Q2.Z), (6, true, 2, 2, 2, 2)), ((Q2.Z, Q2.X, Q2.Y, Q2.Y), (6, true, 2, 2, 2, 2)),
  ((Q2.Z, Q2.Z, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.I, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Z, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Y, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.I, Q2.Y), (6, true, 2, 2, 2, 2)), ((Q2.Z, Q2.Y, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.X, Q2.Y, Q2.Z), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.X, Q2.Y, Q2.Y), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.Z, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.Z, Q2.I, Q2.Y), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.Z, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Y, Q2.I, Q2.Z), (6, true, 2, 2, 2, 2)),
  ((Q2.Y, Q2.Y, Q2.I, Q2.Y), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.Y, Q2.X, Q2.X), (6, true, 2, 2, 2, 2))
]
def e2Table_7 : List (Q4 × G4) := [
  ((Q2.X, Q2.Z, Q2.Y, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.Z, Q2.Y, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.X, Q2.Z, Q2.Y, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.X, Q2.Y, Q2.Z, Q2.X), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.Y, Q2.Z, Q2.Z), (0, true, 2, 2, 2, 0)), ((Q2.X, Q2.Y, Q2.Z, Q2.Y), (0, true, 2, 2, 2, 1)),
  ((Q2.Z, Q2.X, Q2.Y, Q2.X), (6, false, 0, 0, 0, 0)), ((Q2.Z, Q2.X, Q2.Y, Q2.Z), (6, false, 0, 0, 0, 2)), ((Q2.Z, Q2.X, Q2.Y, Q2.Y), (6, false, 0, 0, 0, 1)),
  ((Q2.Z, Q2.Y, Q2.X, Q2.X), (12, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.X, Q2.Z), (12, false, 0, 0, 0, 2)), ((Q2.Z, Q2.Y, Q2.X, Q2.Y), (12, false, 0, 0, 0, 1)),
  ((Q2.Y, Q2.X, Q2.Z, Q2.X), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.X, Q2.Z, Q2.Z), (6, true, 2, 2, 2, 0)), ((Q2.Y, Q2.X, Q2.Z, Q2.Y), (6, true, 2, 2, 2, 1)),
  ((Q2.Y, Q2.Z, Q2.X, Q2.X), (12, true, 2, 2, 2, 2)), ((Q2.Y, Q2.Z, Q2.X, Q2.Z), (12, true, 2, 2, 2, 0)), ((Q2.Y, Q2.Z, Q2.X, Q2.Y), (12, true, 2, 2, 2, 1))
]
def e2Table_8 : List (Q4 × G4) := [
  ((Q2.I, Q2.Z, Q2.Y, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.Y, Q2.Y), (2, true, 2, 2, 2, 2)), ((Q2.I, Q2.Y, Q2.Z, Q2.Z), (2, false, 0, 0, 0, 0)),
  ((Q2.I, Q2.Y, Q2.Z, Q2.Y), (0, true, 2, 2, 2, 2)), ((Q2.Z, Q2.I, Q2.Y, Q2.Z), (6, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.Y, Q2.Y), (8, true, 2, 2, 2, 2)),
  ((Q2.Z, Q2.Y, Q2.I, Q2.Z), (12, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.I, Q2.Y), (14, true, 2, 2, 2, 2)), ((Q2.Y, Q2.I, Q2.Z, Q2.Z), (8, false, 0, 0, 0, 0)),
  ((Q2.Y, Q2.I, Q2.Z, Q2.Y), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.Z, Q2.I, Q2.Z), (14, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.I, Q2.Y), (12, true, 2, 2, 2, 2))
]
def e2Table_9 : List (Q4 × G4) := [
  ((Q2.X, Q2.Z, Q2.Z, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.X, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.X, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.X, Q2.Y, Q2.Y, Q2.X), (0, true, 2, 2, 2, 2)), ((Q2.X, Q2.Y, Q2.Y, Q2.Z), (0, true, 2, 2, 2, 0)), ((Q2.X, Q2.Y, Q2.Y, Q2.Y), (0, true, 2, 2, 2, 1)),
  ((Q2.Z, Q2.X, Q2.Z, Q2.X), (6, false, 0, 0, 0, 0)), ((Q2.Z, Q2.X, Q2.Z, Q2.Z), (6, false, 0, 0, 0, 2)), ((Q2.Z, Q2.X, Q2.Z, Q2.Y), (6, false, 0, 0, 0, 1)),
  ((Q2.Z, Q2.Y, Q2.X, Q2.X), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.X, Q2.Z), (0, false, 0, 0, 0, 2)), ((Q2.Z, Q2.Y, Q2.X, Q2.Y), (0, false, 0, 0, 0, 1)),
  ((Q2.Y, Q2.X, Q2.Y, Q2.X), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.X, Q2.Y, Q2.Z), (6, true, 2, 2, 2, 0)), ((Q2.Y, Q2.X, Q2.Y, Q2.Y), (6, true, 2, 2, 2, 1)),
  ((Q2.Y, Q2.Z, Q2.X, Q2.X), (0, true, 2, 2, 2, 2)), ((Q2.Y, Q2.Z, Q2.X, Q2.Z), (0, true, 2, 2, 2, 0)), ((Q2.Y, Q2.Z, Q2.X, Q2.Y), (0, true, 2, 2, 2, 1))
]
def e2Table_10 : List (Q4 × G4) := [
  ((Q2.I, Q2.Z, Q2.Z, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.Z, Q2.Z, Q2.Y), (0, false, 0, 0, 0, 0)), ((Q2.I, Q2.Y, Q2.Y, Q2.Z), (0, true, 2, 2, 2, 2)),
  ((Q2.I, Q2.Y, Q2.Y, Q2.Y), (0, true, 2, 2, 2, 2)), ((Q2.Z, Q2.I, Q2.Z, Q2.Z), (6, false, 0, 0, 0, 0)), ((Q2.Z, Q2.I, Q2.Z, Q2.Y), (6, false, 0, 0, 0, 0)),
  ((Q2.Z, Q2.Y, Q2.I, Q2.Z), (0, false, 0, 0, 0, 0)), ((Q2.Z, Q2.Y, Q2.I, Q2.Y), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.I, Q2.Y, Q2.Z), (6, true, 2, 2, 2, 2)),
  ((Q2.Y, Q2.I, Q2.Y, Q2.Y), (6, true, 2, 2, 2, 2)), ((Q2.Y, Q2.Z, Q2.I, Q2.Z), (6, false, 0, 0, 0, 0)), ((Q2.Y, Q2.Z, Q2.I, Q2.Y), (0, true, 2, 2, 2, 2))
]
theorem hCheckV2_0 : checkV2Table (Q2.X, Q2.I, Q2.I, Q2.I) 1 v2Reps_0 v2Table_0 = true := by decide
theorem hCheckV2_1 : checkV2Table (Q2.X, Q2.X, Q2.I, Q2.I) 2 v2Reps_1 v2Table_1 = true := by decide
theorem hCheckV2_2 : checkV2Table (Q2.X, Q2.X, Q2.X, Q2.I) 3 v2Reps_2 v2Table_2 = true := by decide
theorem hCheckE2_0 : checkE2Table (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.I) 1 e2Reps_0 e2Table_0 = true := by decide
theorem hCheckE2_1 : checkE2Table (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.X) 1 e2Reps_1 e2Table_1 = true := by decide
theorem hCheckE2_2 : checkE2Table (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.X, Q2.X) 1 e2Reps_2 e2Table_2 = true := by decide
theorem hCheckE2_3 : checkE2Table (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.X, Q2.X, Q2.X) 1 e2Reps_3 e2Table_3 = true := by decide
theorem hCheckE2_4 : checkE2Table (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.X) 2 e2Reps_4 e2Table_4 = true := by decide
theorem hCheckE2_5 : checkE2Table (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 e2Reps_5 e2Table_5 = true := by decide
theorem hCheckE2_6 : checkE2Table (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.I, Q2.X, Q2.Z, Q2.X) 3 e2Reps_6 e2Table_6 = true := by decide
theorem hCheckE2_7 : checkE2Table (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.Z, Q2.Z, Q2.Z, Q2.I) 3 e2Reps_7 e2Table_7 = true := by decide
theorem hCheckE2_8 : checkE2Table (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.Z, Q2.Z, Q2.Z, Q2.X) 3 e2Reps_8 e2Table_8 = true := by decide
theorem hCheckE2_9 : checkE2Table (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.Z, Q2.Z, Q2.Y, Q2.I) 3 e2Reps_9 e2Table_9 = true := by decide
theorem hCheckE2_10 : checkE2Table (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.Z, Q2.Z, Q2.Y, Q2.X) 3 e2Reps_10 e2Table_10 = true := by decide
theorem hCheckOrb_0 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.I) 1 e2Reps_0 = true := by decide
theorem hCheckOrb_1_0 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.X) 1 [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.I), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.X, Q2.I), (Q2.I, Q2.X, Q2.X, Q2.X)] = true := by decide
theorem hCheckOrb_1_1 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.X) 1 [(Q2.X, Q2.I, Q2.I, Q2.Z), (Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z)] = true := by decide
theorem hCheckOrb_1 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.X) 1 e2Reps_1 = true := by
  have hsplit : e2Reps_1 = [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.I), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.X, Q2.I), (Q2.I, Q2.X, Q2.X, Q2.X)] ++ [(Q2.X, Q2.I, Q2.I, Q2.Z), (Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z)] := rfl
  rw [hsplit]
  exact checkOrbitFast_append _ _ _ _ _ (hCheckOrb_1_0) hCheckOrb_1_1
theorem hCheckOrb_2_0 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.X, Q2.X) 1 [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.X, Q2.I, Q2.I)] = true := by decide
theorem hCheckOrb_2_1 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.X, Q2.X) 1 [(Q2.I, Q2.X, Q2.I, Q2.X), (Q2.I, Q2.X, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.Z, Q2.Z), (Q2.I, Q2.X, Q2.Z, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.Z)] = true := by decide
theorem hCheckOrb_2_2 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.X, Q2.X) 1 [(Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.I, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z)] = true := by decide
theorem hCheckOrb_2 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.X, Q2.X) 1 e2Reps_2 = true := by
  have hsplit : e2Reps_2 = [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.X, Q2.I, Q2.I)] ++ [(Q2.I, Q2.X, Q2.I, Q2.X), (Q2.I, Q2.X, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.Z, Q2.Z), (Q2.I, Q2.X, Q2.Z, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.Z)] ++ [(Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.I, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z)] := rfl
  rw [hsplit]
  exact checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (hCheckOrb_2_0) hCheckOrb_2_1) hCheckOrb_2_2
theorem hCheckOrb_3_0 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.X, Q2.X, Q2.X) 1 [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.X, Q2.X, Q2.X)] = true := by decide
theorem hCheckOrb_3_1 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.X, Q2.X, Q2.X) 1 [(Q2.I, Q2.X, Q2.Z, Q2.Z), (Q2.I, Q2.X, Q2.Z, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.Z), (Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z)] = true := by decide
theorem hCheckOrb_3_2 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.X, Q2.X, Q2.X) 1 [(Q2.X, Q2.Z, Q2.Z, Q2.Z), (Q2.X, Q2.Z, Q2.Z, Q2.Y)] = true := by decide
theorem hCheckOrb_3 : checkOrbitFast (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.X, Q2.X, Q2.X) 1 e2Reps_3 = true := by
  have hsplit : e2Reps_3 = [(Q2.I, Q2.I, Q2.I, Q2.X), (Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.X, Q2.X, Q2.X)] ++ [(Q2.I, Q2.X, Q2.Z, Q2.Z), (Q2.I, Q2.X, Q2.Z, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.Z), (Q2.X, Q2.I, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Z)] ++ [(Q2.X, Q2.Z, Q2.Z, Q2.Z), (Q2.X, Q2.Z, Q2.Z, Q2.Y)] := rfl
  rw [hsplit]
  exact checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (hCheckOrb_3_0) hCheckOrb_3_1) hCheckOrb_3_2
theorem hCheckOrb_4_0 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.X) 2 [(Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.I, Q2.Z), (Q2.I, Q2.X, Q2.I, Q2.Y), (Q2.I, Q2.X, Q2.X, Q2.Z), (Q2.I, Q2.X, Q2.X, Q2.Y)] = true := by decide
theorem hCheckOrb_4_1 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.X) 2 [(Q2.X, Q2.I, Q2.X, Q2.I), (Q2.X, Q2.I, Q2.X, Q2.X), (Q2.X, Q2.X, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.I)] = true := by decide
theorem hCheckOrb_4_2 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.X) 2 [(Q2.Z, Q2.Z, Q2.X, Q2.I), (Q2.Z, Q2.Z, Q2.X, Q2.X), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.I, Q2.Y), (Q2.Z, Q2.Y, Q2.X, Q2.Z)] = true := by decide
theorem hCheckOrb_4_3 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.X) 2 [(Q2.Z, Q2.Y, Q2.X, Q2.Y), (Q2.Y, Q2.Z, Q2.I, Q2.I), (Q2.Y, Q2.Z, Q2.X, Q2.I), (Q2.Y, Q2.Z, Q2.X, Q2.X), (Q2.Y, Q2.Y, Q2.I, Q2.Z)] = true := by decide
theorem hCheckOrb_4_4 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.X) 2 [(Q2.Y, Q2.Y, Q2.I, Q2.Y), (Q2.Y, Q2.Y, Q2.X, Q2.Z), (Q2.Y, Q2.Y, Q2.X, Q2.Y)] = true := by decide
theorem hCheckOrb_4 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.X) 2 e2Reps_4 = true := by
  have hsplit : e2Reps_4 = [(Q2.I, Q2.I, Q2.X, Q2.X), (Q2.I, Q2.X, Q2.I, Q2.Z), (Q2.I, Q2.X, Q2.I, Q2.Y), (Q2.I, Q2.X, Q2.X, Q2.Z), (Q2.I, Q2.X, Q2.X, Q2.Y)] ++ [(Q2.X, Q2.I, Q2.X, Q2.I), (Q2.X, Q2.I, Q2.X, Q2.X), (Q2.X, Q2.X, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.I)] ++ [(Q2.Z, Q2.Z, Q2.X, Q2.I), (Q2.Z, Q2.Z, Q2.X, Q2.X), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.I, Q2.Y), (Q2.Z, Q2.Y, Q2.X, Q2.Z)] ++ [(Q2.Z, Q2.Y, Q2.X, Q2.Y), (Q2.Y, Q2.Z, Q2.I, Q2.I), (Q2.Y, Q2.Z, Q2.X, Q2.I), (Q2.Y, Q2.Z, Q2.X, Q2.X), (Q2.Y, Q2.Y, Q2.I, Q2.Z)] ++ [(Q2.Y, Q2.Y, Q2.I, Q2.Y), (Q2.Y, Q2.Y, Q2.X, Q2.Z), (Q2.Y, Q2.Y, Q2.X, Q2.Y)] := rfl
  rw [hsplit]
  exact checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (hCheckOrb_4_0) hCheckOrb_4_1) hCheckOrb_4_2) hCheckOrb_4_3) hCheckOrb_4_4
theorem hCheckOrb_5_0 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 [(Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.I, Q2.Y, Q2.Y), (Q2.I, Q2.X, Q2.I, Q2.Z), (Q2.I, Q2.X, Q2.I, Q2.Y)] = true := by decide
theorem hCheckOrb_5_1 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 [(Q2.I, Q2.X, Q2.X, Q2.Z), (Q2.I, Q2.X, Q2.X, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.X), (Q2.X, Q2.I, Q2.Z, Q2.Z), (Q2.X, Q2.I, Q2.Z, Q2.Y)] = true := by decide
theorem hCheckOrb_5_2 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 [(Q2.X, Q2.I, Q2.Y, Q2.Y), (Q2.X, Q2.X, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.I), (Q2.Z, Q2.Z, Q2.I, Q2.X)] = true := by decide
theorem hCheckOrb_5_3 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 [(Q2.Z, Q2.Z, Q2.Z, Q2.Z), (Q2.Z, Q2.Z, Q2.Z, Q2.Y), (Q2.Z, Q2.Z, Q2.Y, Q2.Y), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.I, Q2.Y)] = true := by decide
theorem hCheckOrb_5_4 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 [(Q2.Z, Q2.Y, Q2.X, Q2.Z), (Q2.Z, Q2.Y, Q2.X, Q2.Y), (Q2.Y, Q2.Z, Q2.I, Q2.I), (Q2.Y, Q2.Z, Q2.I, Q2.X), (Q2.Y, Q2.Z, Q2.Z, Q2.Z)] = true := by decide
theorem hCheckOrb_5_5 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 [(Q2.Y, Q2.Z, Q2.Z, Q2.Y), (Q2.Y, Q2.Z, Q2.Y, Q2.Y), (Q2.Y, Q2.Y, Q2.I, Q2.Z), (Q2.Y, Q2.Y, Q2.I, Q2.Y), (Q2.Y, Q2.Y, Q2.X, Q2.Z)] = true := by decide
theorem hCheckOrb_5_6 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 [(Q2.Y, Q2.Y, Q2.X, Q2.Y)] = true := by decide
theorem hCheckOrb_5 : checkOrbitFast (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.X, Q2.X) 2 e2Reps_5 = true := by
  have hsplit : e2Reps_5 = [(Q2.I, Q2.I, Q2.Z, Q2.Z), (Q2.I, Q2.I, Q2.Z, Q2.Y), (Q2.I, Q2.I, Q2.Y, Q2.Y), (Q2.I, Q2.X, Q2.I, Q2.Z), (Q2.I, Q2.X, Q2.I, Q2.Y)] ++ [(Q2.I, Q2.X, Q2.X, Q2.Z), (Q2.I, Q2.X, Q2.X, Q2.Y), (Q2.X, Q2.I, Q2.I, Q2.X), (Q2.X, Q2.I, Q2.Z, Q2.Z), (Q2.X, Q2.I, Q2.Z, Q2.Y)] ++ [(Q2.X, Q2.I, Q2.Y, Q2.Y), (Q2.X, Q2.X, Q2.X, Q2.Z), (Q2.X, Q2.X, Q2.X, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.I), (Q2.Z, Q2.Z, Q2.I, Q2.X)] ++ [(Q2.Z, Q2.Z, Q2.Z, Q2.Z), (Q2.Z, Q2.Z, Q2.Z, Q2.Y), (Q2.Z, Q2.Z, Q2.Y, Q2.Y), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.I, Q2.Y)] ++ [(Q2.Z, Q2.Y, Q2.X, Q2.Z), (Q2.Z, Q2.Y, Q2.X, Q2.Y), (Q2.Y, Q2.Z, Q2.I, Q2.I), (Q2.Y, Q2.Z, Q2.I, Q2.X), (Q2.Y, Q2.Z, Q2.Z, Q2.Z)] ++ [(Q2.Y, Q2.Z, Q2.Z, Q2.Y), (Q2.Y, Q2.Z, Q2.Y, Q2.Y), (Q2.Y, Q2.Y, Q2.I, Q2.Z), (Q2.Y, Q2.Y, Q2.I, Q2.Y), (Q2.Y, Q2.Y, Q2.X, Q2.Z)] ++ [(Q2.Y, Q2.Y, Q2.X, Q2.Y)] := rfl
  rw [hsplit]
  exact checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (hCheckOrb_5_0) hCheckOrb_5_1) hCheckOrb_5_2) hCheckOrb_5_3) hCheckOrb_5_4) hCheckOrb_5_5) hCheckOrb_5_6
theorem hCheckOrb_6_0 : checkOrbitFast (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.I, Q2.X, Q2.Z, Q2.X) 3 [(Q2.X, Q2.Z, Q2.Z, Q2.Z), (Q2.X, Q2.Z, Q2.Z, Q2.Y), (Q2.X, Q2.Y, Q2.Z, Q2.Z), (Q2.X, Q2.Y, Q2.Z, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.Z)] = true := by decide
theorem hCheckOrb_6_1 : checkOrbitFast (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.I, Q2.X, Q2.Z, Q2.X) 3 [(Q2.Z, Q2.Z, Q2.I, Q2.Y), (Q2.Z, Q2.Z, Q2.X, Q2.X), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.X, Q2.X), (Q2.Y, Q2.Z, Q2.I, Q2.Z)] = true := by decide
theorem hCheckOrb_6_2 : checkOrbitFast (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.I, Q2.X, Q2.Z, Q2.X) 3 [(Q2.Y, Q2.Z, Q2.X, Q2.X)] = true := by decide
theorem hCheckOrb_6 : checkOrbitFast (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.I, Q2.X, Q2.Z, Q2.X) 3 e2Reps_6 = true := by
  have hsplit : e2Reps_6 = [(Q2.X, Q2.Z, Q2.Z, Q2.Z), (Q2.X, Q2.Z, Q2.Z, Q2.Y), (Q2.X, Q2.Y, Q2.Z, Q2.Z), (Q2.X, Q2.Y, Q2.Z, Q2.Y), (Q2.Z, Q2.Z, Q2.I, Q2.Z)] ++ [(Q2.Z, Q2.Z, Q2.I, Q2.Y), (Q2.Z, Q2.Z, Q2.X, Q2.X), (Q2.Z, Q2.Y, Q2.I, Q2.Z), (Q2.Z, Q2.Y, Q2.X, Q2.X), (Q2.Y, Q2.Z, Q2.I, Q2.Z)] ++ [(Q2.Y, Q2.Z, Q2.X, Q2.X)] := rfl
  rw [hsplit]
  exact checkOrbitFast_append _ _ _ _ _ (checkOrbitFast_append _ _ _ _ _ (hCheckOrb_6_0) hCheckOrb_6_1) hCheckOrb_6_2
theorem hCheckOrb_7 : checkOrbitFast (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.Z, Q2.Z, Q2.Z, Q2.I) 3 e2Reps_7 = true := by decide
theorem hCheckOrb_8 : checkOrbitFast (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.Z, Q2.Z, Q2.Z, Q2.X) 3 e2Reps_8 = true := by decide
theorem hCheckOrb_9 : checkOrbitFast (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.Z, Q2.Z, Q2.Y, Q2.I) 3 e2Reps_9 = true := by decide
theorem hCheckOrb_10 : checkOrbitFast (Q2.X, Q2.X, Q2.X, Q2.I) (Q2.Z, Q2.Z, Q2.Y, Q2.X) 3 e2Reps_10 = true := by decide
theorem hWit_0 : checkWitness (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.I) (Q2.I, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.I) 3 3 = true := by decide
theorem hWit_1 : checkWitness (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.I) (Q2.I, Q2.X, Q2.X, Q2.I) (Q2.I, Q2.Z, Q2.I, Q2.X) 3 5 = true := by decide
theorem hWit_2 : checkWitness (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.I, Q2.I) (Q2.I, Q2.X, Q2.X, Q2.X) (Q2.I, Q2.Y, Q2.Z, Q2.Z) 3 7 = true := by decide
theorem hWit_3 : checkWitness (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.X, Q2.X) (Q2.Z, Q2.Z, Q2.I, Q2.I) (Q2.I, Q2.X, Q2.Y, Q2.Z) 3 11 = true := by decide
theorem hWit_4 : checkWitness (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.X, Q2.I, Q2.I) (Q2.X, Q2.Z, Q2.X, Q2.I) (Q2.I, Q2.I, Q2.Z, Q2.X) 5 5 = true := by decide
theorem hWit_5 : checkWitness (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.X, Q2.X, Q2.I) (Q2.X, Q2.Z, Q2.I, Q2.X) (Q2.X, Q2.I, Q2.Z, Q2.Z) 7 5 = true := by decide
theorem hWit_6 : checkWitness (Q2.X, Q2.I, Q2.I, Q2.I) (Q2.Z, Q2.X, Q2.I, Q2.I) (Q2.I, Q2.X, Q2.X, Q2.X) (Q2.X, Q2.Y, Q2.Z, Q2.Z) 7 7 = true := by decide
theorem hWit_7 : checkWitness (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.X, Q2.I) (Q2.I, Q2.X, Q2.X, Q2.X) (Q2.Y, Q2.Y, Q2.Y, Q2.Z) 9 7 = true := by decide
theorem hWit_8 : checkWitness (Q2.X, Q2.X, Q2.I, Q2.I) (Q2.Z, Q2.I, Q2.X, Q2.X) (Q2.Y, Q2.Z, Q2.Z, Q2.I) (Q2.Y, Q2.Y, Q2.I, Q2.Z) 9 9 = true := by decide

def q2ToZ2 : Q2 → ZMod 2 × ZMod 2
  | .I => (0, 0) | .X => (1, 0) | .Z => (0, 1) | .Y => (1, 1)

def z2ToQ2 (p : ZMod 2 × ZMod 2) : Q2 :=
  if p.1 = 0 then (if p.2 = 0 then .I else .Z)
  else (if p.2 = 0 then .X else .Y)

def q4ToV (a : Q4) : V4 := fun j =>
  match j with
  | 0 => q2ToZ2 a.1
  | 1 => q2ToZ2 a.2.1
  | 2 => q2ToZ2 a.2.2.1
  | 3 => q2ToZ2 a.2.2.2

def vToQ4 (v : V4) : Q4 := (z2ToQ2 (v 0), z2ToQ2 (v 1), z2ToQ2 (v 2), z2ToQ2 (v 3))

def sympV (u v : V4) : ZMod 2 :=
  Finset.sum Finset.univ fun j : Fin 4 => (u j).1 * (v j).2 + (u j).2 * (v j).1

noncomputable def wtV (v : V4) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin 4 => v j ≠ 0).card

def isDoilyV (U : Submodule (ZMod 2) V4) : Prop :=
  Module.finrank (ZMod 2) U = 4 ∧ ∀ u ∈ U, (∀ v ∈ U, sympV u v = 0) → u = 0

def bitProdV (u : ZMod 2 × ZMod 2) : ZMod 4 :=
  ((u.1.val * u.2.val : ℕ) : ZMod 4)

def localExpV (u v : ZMod 2 × ZMod 2) : ZMod 4 :=
  bitProdV u + bitProdV v - bitProdV (u + v) + 2 * ((u.2.val * v.1.val : ℕ) : ZMod 4)

def localExpSumV (u v : V4) : ZMod 4 :=
  Finset.sum Finset.univ fun j : Fin 4 => localExpV (u j) (v j)

noncomputable def negRepsV (S : Finset (V4 × V4)) (points : V4 → Prop) : Finset (V4 × V4) :=
  @Finset.filter (V4 × V4)
    (fun p => points p.1 ∧ points p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
      sympV p.1 p.2 = 0 ∧ localExpSumV p.1 p.2 = 2)
    (fun _ => Classical.propDecidable _) S

noncomputable def tripleV (a b : V4) : Finset V4 :=
  @insert V4 (Finset V4) (@Finset.instInsert V4 (Classical.decEq V4)) a
    (@insert V4 (Finset V4) (@Finset.instInsert V4 (Classical.decEq V4)) b {a + b})

noncomputable def negLineCountV (S : Finset (V4 × V4)) (points : V4 → Prop) : ℕ :=
  (@Finset.image (V4 × V4) (Finset V4) (Classical.decEq (Finset V4))
    (fun p => tripleV p.1 p.2) (negRepsV S points)).card

def possiblePairsV : Finset (ℕ × ℕ) :=
  {(3, 3), (3, 5), (3, 7), (3, 11), (5, 5), (5, 7), (7, 7), (7, 9), (9, 9)}

def z4ToZMod4 : Z4 → ZMod 4
  | .z0 => 0 | .z1 => 1 | .z2 => 2 | .z3 => 3

lemma z4ToZMod4_add (a b : Z4) : z4ToZMod4 (z4Add a b) = z4ToZMod4 a + z4ToZMod4 b := by
  cases a <;> cases b <;> decide

lemma z4ToZMod4_eq_two (a : Z4) : z4ToZMod4 a = 2 ↔ a = .z2 := by
  cases a <;> decide

lemma q2LocalExp_eq (a b : Q2) : z4ToZMod4 (q2LocalExp a b) = localExpV (q2ToZ2 a) (q2ToZ2 b) := by
  cases a <;> cases b <;> decide

lemma z4_is_z2_iff (z : Z4) : (match z with | .z2 => true | _ => false) = true ↔ z = .z2 := by
  cases z <;> decide

lemma z4_sum4 (a b c d : Z4) :
    z4ToZMod4 (z4Add (z4Add a b) (z4Add c d)) = z4ToZMod4 a + z4ToZMod4 b + z4ToZMod4 c + z4ToZMod4 d := by
  simp only [z4ToZMod4_add]; abel

lemma q4Neg_eq (a b : Q4) : q4Neg a b = true ↔ localExpSumV (q4ToV a) (q4ToV b) = 2 := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [q4Neg, localExpSumV, Fin.sum_univ_four, q4ToV, ← q2LocalExp_eq, ← z4_sum4, z4ToZMod4_eq_two]
  exact z4_is_z2_iff _


lemma q2ToZ2_z2ToQ2 (p : ZMod 2 × ZMod 2) : q2ToZ2 (z2ToQ2 p) = p := by
  rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

lemma z2ToQ2_q2ToZ2 (q : Q2) : z2ToQ2 (q2ToZ2 q) = q := by
  cases q <;> rfl

lemma q4ToV_vToQ4 (v : V4) : q4ToV (vToQ4 v) = v := by
  funext j; fin_cases j <;> simp [q4ToV, vToQ4, q2ToZ2_z2ToQ2]


lemma vToQ4_q4ToV (a : Q4) : vToQ4 (q4ToV a) = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  simp [vToQ4, q4ToV, z2ToQ2_q2ToZ2]

lemma q4ToV_zero : q4ToV q4Zero = 0 := by
  funext j; fin_cases j <;> rfl

lemma q2ToZ2_add (a b : Q2) : q2ToZ2 (q2Add a b) = q2ToZ2 a + q2ToZ2 b := by
  cases a <;> cases b <;> decide

lemma q4ToV_add (a b : Q4) : q4ToV (q4Add a b) = q4ToV a + q4ToV b := by
  funext j; fin_cases j <;> simp [q4ToV, q4Add, q2ToZ2_add]

lemma q2Symp_eq (a b : Q2) :
    (q2ToZ2 a).1 * (q2ToZ2 b).2 + (q2ToZ2 a).2 * (q2ToZ2 b).1 = if q2Symp a b then 1 else 0 := by
  cases a <;> cases b <;> decide

lemma bool_xor4 (x0 x1 x2 x3 : Bool) :
    ((if x0 then (1 : ZMod 2) else 0) + (if x1 then 1 else 0) +
      (if x2 then 1 else 0) + (if x3 then 1 else 0)) =
      if xor (xor x0 x1) (xor x2 x3) then 1 else 0 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide

lemma q4Symp_eq (a b : Q4) : sympV (q4ToV a) (q4ToV b) = if q4Symp a b then 1 else 0 := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [sympV, Fin.sum_univ_four, q4ToV, q4Symp, q2Symp_eq]
  exact bool_xor4 _ _ _ _

lemma q2Wt_eq (q : Q2) : (if q2ToZ2 q ≠ 0 then 1 else 0) = q2Wt q := by
  cases q <;> decide

lemma q4Wt_eq (a : Q4) : wtV (q4ToV a) = q4Wt a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rw [wtV, Finset.card_filter, Fin.sum_univ_four, q4Wt]
  have h0 : (if q4ToV (a0, a1, a2, a3) 0 ≠ 0 then 1 else 0) = q2Wt a0 := by simp only [q4ToV]; cases a0 <;> simp [q2ToZ2, q2Wt]
  have h1 : (if q4ToV (a0, a1, a2, a3) 1 ≠ 0 then 1 else 0) = q2Wt a1 := by simp only [q4ToV]; cases a1 <;> simp [q2ToZ2, q2Wt]
  have h2 : (if q4ToV (a0, a1, a2, a3) 2 ≠ 0 then 1 else 0) = q2Wt a2 := by simp only [q4ToV]; cases a2 <;> simp [q2ToZ2, q2Wt]
  have h3 : (if q4ToV (a0, a1, a2, a3) 3 ≠ 0 then 1 else 0) = q2Wt a3 := by simp only [q4ToV]; cases a3 <;> simp [q2ToZ2, q2Wt]
  rw [h0, h1, h2, h3]



lemma applyA3_add (k : Nat) (a b : Q2) : applyA3 k (q2Add a b) = q2Add (applyA3 k a) (applyA3 k b) := by
  match k with
  | 0 | 1 | 2 => cases a <;> cases b <;> decide
  | k + 3 => rfl

lemma applyA3_symp (k : Nat) (a b : Q2) : q2Symp (applyA3 k a) (applyA3 k b) = q2Symp a b := by
  match k with
  | 0 | 1 | 2 => cases a <;> cases b <;> decide
  | k + 3 => rfl

lemma applyA3_wt (k : Nat) (a : Q2) : q2Wt (applyA3 k a) = q2Wt a := by
  match k with
  | 0 | 1 | 2 => cases a <;> decide
  | k + 3 => rfl

lemma applyA3_localExp (k : Nat) (a b : Q2) : q2LocalExp (applyA3 k a) (applyA3 k b) = q2LocalExp a b := by
  match k with
  | 0 | 1 | 2 => cases a <;> cases b <;> decide
  | k + 3 => rfl

lemma applyA3_inv_left (k : Nat) (a : Q2) : applyA3 (invA3 k) (applyA3 k a) = a := by
  match k with
  | 0 | 1 | 2 => cases a <;> decide
  | k + 3 => rfl

lemma applyA3_inv_right (k : Nat) (a : Q2) : applyA3 k (applyA3 (invA3 k) a) = a := by
  match k with
  | 0 | 1 | 2 => cases a <;> decide
  | k + 3 => rfl

lemma applySwap_add (sw : Bool) (a b : Q2) : applySwap sw (q2Add a b) = q2Add (applySwap sw a) (applySwap sw b) := by
  cases sw <;> cases a <;> cases b <;> decide

lemma applySwap_symp (sw : Bool) (a b : Q2) : q2Symp (applySwap sw a) (applySwap sw b) = q2Symp a b := by
  cases sw <;> cases a <;> cases b <;> decide

lemma applySwap_wt (sw : Bool) (a : Q2) : q2Wt (applySwap sw a) = q2Wt a := by
  cases sw <;> cases a <;> decide

lemma applySwap_inv (sw : Bool) (a : Q2) : applySwap sw (applySwap sw a) = a := by
  cases sw <;> cases a <;> decide

lemma applySwap_localExp (sw : Bool) (a b : Q2) :
    z4ToZMod4 (q2LocalExp (applySwap sw a) (applySwap sw b)) =
      if sw then -z4ToZMod4 (q2LocalExp a b) else z4ToZMod4 (q2LocalExp a b) := by
  cases sw <;> cases a <;> cases b <;> decide

lemma applyP4_add (pi : Nat) (a b : Q4) : applyP4 pi (q4Add a b) = q4Add (applyP4 pi a) (applyP4 pi b) := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  match pi with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
  | _ + 24 => rfl

lemma applyP4_symp (pi : Nat) (a b : Q4) : q4Symp (applyP4 pi a) (applyP4 pi b) = q4Symp a b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  match pi with
  | 0 => rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    simp only [applyP4, q4Symp]
    cases q2Symp a0 b0 <;> cases q2Symp a1 b1 <;> cases q2Symp a2 b2 <;> cases q2Symp a3 b3 <;> rfl
  | _ + 24 => rfl

lemma applyP4_wt (pi : Nat) (a : Q4) : q4Wt (applyP4 pi a) = q4Wt a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  match pi with
  | 0 => rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    simp only [applyP4, q4Wt]; omega
  | _ + 24 => rfl

lemma applyP4_inv_left (pi : Nat) (a : Q4) : applyP4 (invP4 pi) (applyP4 pi a) = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  match pi with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
  | _ + 24 => rfl

lemma applyP4_inv_right (pi : Nat) (a : Q4) : applyP4 pi (applyP4 (invP4 pi) a) = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  match pi with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
  | _ + 24 => rfl



lemma applyP4_localExpSum (pi : Nat) (a b : Q4) :
    localExpSumV (q4ToV (applyP4 pi a)) (q4ToV (applyP4 pi b)) = localExpSumV (q4ToV a) (q4ToV b) := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  match pi with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
    dsimp only [applyP4]; simp only [localExpSumV, Fin.sum_univ_four, q4ToV]; try abel
  | _ + 24 => rfl

lemma applyG_add (g : G4) (a b : Q4) : applyG g (q4Add a b) = q4Add (applyG g a) (applyG g b) := by
  rcases g with ⟨pi, sw, s0, s1, s2, s3⟩
  dsimp only [applyG]
  rw [applyP4_add]
  simp only [q4Add, applySwap_add, applyA3_add]

lemma applyG_symp (g : G4) (a b : Q4) : q4Symp (applyG g a) (applyG g b) = q4Symp a b := by
  rcases g with ⟨pi, sw, s0, s1, s2, s3⟩
  dsimp only [applyG]
  simp only [q4Symp, applyA3_symp, applySwap_symp]
  exact applyP4_symp pi a b

lemma applyG_wt (g : G4) (a : Q4) : q4Wt (applyG g a) = q4Wt a := by
  rcases g with ⟨pi, sw, s0, s1, s2, s3⟩
  dsimp only [applyG]
  simp only [q4Wt, applyA3_wt, applySwap_wt]
  exact applyP4_wt pi a

lemma applyG_neg (g : G4) (a b : Q4) : q4Neg (applyG g a) (applyG g b) = q4Neg a b := by
  rw [Bool.eq_iff_iff, q4Neg_eq, q4Neg_eq]
  rcases g with ⟨pi, sw, s0, s1, s2, s3⟩
  have h1 : localExpSumV (q4ToV (applyG (pi, sw, s0, s1, s2, s3) a))
      (q4ToV (applyG (pi, sw, s0, s1, s2, s3) b)) =
      if sw then -localExpSumV (q4ToV a) (q4ToV b) else localExpSumV (q4ToV a) (q4ToV b) := by
    rw [← applyP4_localExpSum pi a b]
    dsimp only [applyG]
    simp only [localExpSumV, Fin.sum_univ_four, q4ToV, ← q2LocalExp_eq, applyA3_localExp, applySwap_localExp]
    cases sw
    · rfl
    · simp only [ite_true]; abel
  rw [h1]
  cases sw
  · rfl
  · simp only [ite_true]
    constructor
    · intro h; have := congrArg Neg.neg h; simp at this; rw [this]; decide
    · intro h; rw [h]; decide

lemma applyG_inv_left (g : G4) (a : Q4) : applyGInv g (applyG g a) = a := by
  rcases g with ⟨pi, sw, s0, s1, s2, s3⟩
  dsimp only [applyG, applyGInv]
  simp only [applyA3_inv_left, applySwap_inv]
  exact applyP4_inv_left pi a

lemma applyG_inv_right (g : G4) (a : Q4) : applyG g (applyGInv g a) = a := by
  rcases g with ⟨pi, sw, s0, s1, s2, s3⟩
  dsimp only [applyG, applyGInv]
  rw [applyP4_inv_right]
  simp only [applySwap_inv, applyA3_inv_right]

lemma applyG_zero (g : G4) : applyG g q4Zero = q4Zero := by
  rcases g with ⟨pi, sw, s0, s1, s2, s3⟩
  have hp : applyP4 pi q4Zero = q4Zero := by
    match pi with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => rfl
    | _ + 24 => rfl
  have hs : applySwap sw Q2.I = Q2.I := by cases sw <;> rfl
  have ha : ∀ k, applyA3 k Q2.I = Q2.I := fun k => by match k with | 0 | 1 | 2 => rfl | _ + 3 => rfl
  dsimp only [applyG]
  rw [hp]; simp only [q4Zero, hs, ha]

def gEquiv (g : G4) : V4 ≃ₗ[ZMod 2] V4 where
  toFun v := q4ToV (applyG g (vToQ4 v))
  invFun v := q4ToV (applyGInv g (vToQ4 v))
  left_inv v := by simp [vToQ4_q4ToV, applyG_inv_left, q4ToV_vToQ4]
  right_inv v := by simp [vToQ4_q4ToV, applyG_inv_right, q4ToV_vToQ4]
  map_add' u v := by
    have hadd : vToQ4 (u + v) = q4Add (vToQ4 u) (vToQ4 v) := by
      rw [← vToQ4_q4ToV (q4Add (vToQ4 u) (vToQ4 v)), q4ToV_add, q4ToV_vToQ4, q4ToV_vToQ4]
    rw [hadd, applyG_add, q4ToV_add]
  map_smul' c v := by
    fin_cases c
    · change q4ToV (applyG g (vToQ4 ((0 : ZMod 2) • v))) = (0 : ZMod 2) • q4ToV (applyG g (vToQ4 v))
      simp only [zero_smul]
      have hz : vToQ4 0 = q4Zero := by rw [← q4ToV_zero, vToQ4_q4ToV]
      rw [hz, applyG_zero, q4ToV_zero]
    · change q4ToV (applyG g (vToQ4 ((1 : ZMod 2) • v))) = (1 : ZMod 2) • q4ToV (applyG g (vToQ4 v))
      simp only [one_smul]

lemma gEquiv_symp (g : G4) (u v : V4) : sympV (gEquiv g u) (gEquiv g v) = sympV u v := by
  simp only [gEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [q4Symp_eq, applyG_symp, ← q4Symp_eq, q4ToV_vToQ4, q4ToV_vToQ4]

lemma gEquiv_wt (g : G4) (v : V4) : wtV (gEquiv g v) = wtV v := by
  simp only [gEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [q4Wt_eq, applyG_wt, ← q4Wt_eq, q4ToV_vToQ4]

lemma gEquiv_neg_iff (g : G4) (u v : V4) :
    localExpSumV (gEquiv g u) (gEquiv g v) = 2 ↔ localExpSumV u v = 2 := by
  simp only [gEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← q4Neg_eq, applyG_neg, q4Neg_eq, q4ToV_vToQ4, q4ToV_vToQ4]

lemma mem_tripleV (a b x : V4) : x ∈ tripleV a b ↔ x = a ∨ x = b ∨ x = a + b := by
  unfold tripleV
  simp only [Finset.mem_insert, Finset.mem_singleton]

lemma negLineCountV_map_gEquiv (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) (g : G4) (U : Submodule (ZMod 2) V4) :
    negLineCountV S (fun v => v ∈ U.map (gEquiv g).toLinearMap) = negLineCountV S (fun v => v ∈ U) := by
  classical
  have htr : ∀ u v : V4, (tripleV u v).image (gEquiv g) = tripleV (gEquiv g u) (gEquiv g v) := by
    intro u v
    ext x
    simp only [Finset.mem_image, mem_tripleV]
    constructor
    · rintro ⟨y, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (map_add _ _ _))
    · rintro (rfl | rfl | rfl)
      · exact ⟨u, Or.inl rfl, rfl⟩
      · exact ⟨v, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨u + v, Or.inr (Or.inr rfl), map_add _ _ _⟩
  unfold negLineCountV
  symm
  refine Finset.card_bij (fun T _ => T.image (gEquiv g)) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_image, negRepsV, Finset.mem_filter, hS, true_and] at hT ⊢
    rcases hT with ⟨⟨u, v⟩, ⟨hu, hv, hu0, hv0, huv, hsymp, hneg⟩, rfl⟩
    refine ⟨(gEquiv g u, gEquiv g v), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (htr u v).symm⟩
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩
    · exact fun h => hu0 ((gEquiv g).injective (by simpa using h))
    · exact fun h => hv0 ((gEquiv g).injective (by simpa using h))
    · exact fun h => huv ((gEquiv g).injective h)
    · rw [gEquiv_symp]; exact hsymp
    · exact (gEquiv_neg_iff g u v).mpr hneg
  · intro S1 _ S2 _ h
    ext x
    have hx : gEquiv g x ∈ S1.image (gEquiv g) ↔ gEquiv g x ∈ S2.image (gEquiv g) := by rw [h]
    simpa [Finset.mem_image, (gEquiv g).injective.eq_iff] using hx
  · intro T hT
    simp only [Finset.mem_image, negRepsV, Finset.mem_filter, hS, true_and] at hT
    rcases hT with ⟨⟨u', v'⟩, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, hu0, hv0, huv, hsymp, hneg⟩, rfl⟩
    refine ⟨tripleV u v, ?_, htr u v⟩
    simp only [Finset.mem_image, negRepsV, Finset.mem_filter, hS, true_and]
    refine ⟨(u, v), ⟨hu, hv, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro h; subst h; exact hu0 (map_zero _)
    · intro h; subst h; exact hv0 (map_zero _)
    · intro h; apply huv; exact congrArg (gEquiv g) h
    · rwa [← gEquiv_symp g]
    · exact (gEquiv_neg_iff g u v).mp hneg

lemma sympV_comm (u v : V4) : sympV u v = sympV v u := by
  simp only [sympV]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma sympV_self (u : V4) : sympV u u = 0 := by
  simp only [sympV]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases u j with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> decide

lemma sympV_zero_left (v : V4) : sympV 0 v = 0 := by simp [sympV]
lemma sympV_zero_right (u : V4) : sympV u 0 = 0 := by simp [sympV]

lemma sympV_add_left (u v w : V4) : sympV (u + v) w = sympV u w + sympV v w := by
  simp only [sympV, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

lemma sympV_add_right (u v w : V4) : sympV u (v + w) = sympV u v + sympV u w := by
  rw [sympV_comm, sympV_add_left, sympV_comm v, sympV_comm w]

lemma sympV_smul_left (c : ZMod 2) (u v : V4) : sympV (c • u) v = c * sympV u v := by
  simp only [sympV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma sympV_smul_right (c : ZMod 2) (u v : V4) : sympV u (c • v) = c * sympV u v := by
  rw [sympV_comm, sympV_smul_left, sympV_comm]

lemma sympV_nondeg (u : V4) (h : ∀ v : V4, sympV u v = 0) : u = 0 := by
  funext j
  have h1 := h (fun k => if k = j then (0, 1) else (0, 0))
  have h2 := h (fun k => if k = j then (1, 0) else (0, 0))
  simp only [sympV] at h1 h2
  have s1 : (u j).1 = 0 := by
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have s2 : (u j).2 = 0 := by
    rw [Finset.sum_eq_single j] at h2
    · simpa using h2
    · intro k _ hk; simp [hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact Prod.ext s1 s2

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide
lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

lemma finrank_V4 : Module.finrank (ZMod 2) V4 = 8 := by
  have h1 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, h1]
  rfl

def span4 (e1 f1 e2 f2 : V4) : Submodule (ZMod 2) V4 :=
  Submodule.span (ZMod 2) ({e1, f1, e2, f2} : Set V4)

def polarSub (U : Submodule (ZMod 2) V4) : Submodule (ZMod 2) V4 where
  carrier := {w | ∀ u ∈ U, sympV u w = 0}
  add_mem' {a b} ha hb u hu := by rw [sympV_add_right, ha u hu, hb u hu, add_zero]
  zero_mem' u _ := sympV_zero_right u
  smul_mem' c a ha u hu := by rw [sympV_smul_right, ha u hu, mul_zero]

lemma isSympBasis_props {e1 f1 e2 f2 : Q4} (hb : isSympBasisQ4 e1 f1 e2 f2 = true) :
    sympV (q4ToV e1) (q4ToV f1) = 1 ∧ sympV (q4ToV e2) (q4ToV f2) = 1 ∧
    sympV (q4ToV e1) (q4ToV e2) = 0 ∧ sympV (q4ToV e1) (q4ToV f2) = 0 ∧
    sympV (q4ToV f1) (q4ToV e2) = 0 ∧ sympV (q4ToV f1) (q4ToV f2) = 0 := by
  simp only [isSympBasisQ4, Bool.and_eq_true, Bool.not_eq_true'] at hb
  rcases hb with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  simp [q4Symp_eq, h1, h2, h3, h4, h5, h6]

lemma sympBasis_linIndep {e1 f1 e2 f2 : V4}
    (h1 : sympV e1 f1 = 1) (h2 : sympV e2 f2 = 1)
    (h3 : sympV e1 e2 = 0) (h4 : sympV e1 f2 = 0)
    (h5 : sympV f1 e2 = 0) (h6 : sympV f1 f2 = 0) :
    ∀ a b c d : ZMod 2, a • e1 + b • f1 + c • e2 + d • f2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro a b c d heq
  have ha : a = 0 := by
    have := congrArg (fun v => sympV v f1) heq
    simp only [sympV_add_left, sympV_smul_left, h1, sympV_self, sympV_comm e2 f1, h5,
      sympV_comm f2 f1, h6, sympV_zero_left, mul_one, mul_zero, add_zero, zero_add] at this
    exact this
  have hb : b = 0 := by
    have := congrArg (fun v => sympV e1 v) heq
    simp only [sympV_add_right, sympV_smul_right, h1, sympV_self, h3, h4,
      sympV_zero_right, mul_one, mul_zero, add_zero, zero_add] at this
    exact this
  have hc : c = 0 := by
    have := congrArg (fun v => sympV v f2) heq
    simp only [sympV_add_left, sympV_smul_left, h2, sympV_self, h4, h6,
      sympV_zero_left, mul_one, mul_zero, add_zero, zero_add] at this
    exact this
  have hd : d = 0 := by
    have := congrArg (fun v => sympV e2 v) heq
    simp only [sympV_add_right, sympV_smul_right, h2, sympV_self, sympV_comm e2 e1, h3,
      sympV_comm e2 f1, h5, sympV_zero_right, mul_one, mul_zero, add_zero, zero_add] at this
    exact this
  exact ⟨ha, hb, hc, hd⟩

lemma sympBasis_span_mem {e1 f1 e2 f2 : V4}
    (h1 : sympV e1 f1 = 1) (h2 : sympV e2 f2 = 1)
    (h3 : sympV e1 e2 = 0) (h4 : sympV e1 f2 = 0)
    (h5 : sympV f1 e2 = 0) (h6 : sympV f1 f2 = 0)
    (u : V4) :
    u ∈ span4 e1 f1 e2 f2 ↔ ∃ a b c d : ZMod 2, u = a • e1 + b • f1 + c • e2 + d • f2 := by
  constructor
  · intro hu
    let S : Submodule (ZMod 2) V4 :=
      { carrier := {v | ∃ a b c d : ZMod 2, v = a • e1 + b • f1 + c • e2 + d • f2}
        add_mem' := by
          rintro _ _ ⟨a1, b1, c1, d1, rfl⟩ ⟨a2, b2, c2, d2, rfl⟩
          exact ⟨a1 + a2, b1 + b2, c1 + c2, d1 + d2, by module⟩
        zero_mem' := ⟨0, 0, 0, 0, by simp⟩
        smul_mem' := by
          rintro r _ ⟨a, b, c, d, rfl⟩
          exact ⟨r * a, r * b, r * c, r * d, by module⟩ }
    have hle : span4 e1 f1 e2 f2 ≤ S := by
      rw [span4, Submodule.span_le]
      rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    exact hle hu
  · rintro ⟨a, b, c, d, rfl⟩
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

lemma sympBasis_doily_and_polar {e1 f1 e2 f2 : V4}
    (h1 : sympV e1 f1 = 1) (h2 : sympV e2 f2 = 1)
    (h3 : sympV e1 e2 = 0) (h4 : sympV e1 f2 = 0)
    (h5 : sympV f1 e2 = 0) (h6 : sympV f1 f2 = 0) :
    let U := span4 e1 f1 e2 f2
    let W := polarSub U
    isDoilyV U ∧ isDoilyV W ∧ (∀ u : V4, u ∈ U ↔ ∀ w ∈ W, sympV w u = 0) := by
  intro U W
  have hli := sympBasis_linIndep h1 h2 h3 h4 h5 h6
  have hmem := sympBasis_span_mem h1 h2 h3 h4 h5 h6
  let φ : (Fin 4 → ZMod 2) →ₗ[ZMod 2] U :=
    { toFun := fun t => ⟨t 0 • e1 + t 1 • f1 + t 2 • e2 + t 3 • f2,
        (hmem _).mpr ⟨t 0, t 1, t 2, t 3, rfl⟩⟩
      map_add' := fun t s => by
        apply Subtype.ext; simp only [Submodule.coe_add, Pi.add_apply]; module
      map_smul' := fun c t => by
        apply Subtype.ext; simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply]; module }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro t s hts
      have h0 : (t 0 - s 0) • e1 + (t 1 - s 1) • f1 + (t 2 - s 2) • e2 + (t 3 - s 3) • f2 = 0 := by
        have hval := congrArg Subtype.val hts
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hval
        have := sub_eq_zero.mpr hval
        convert this using 1; module
      rcases hli _ _ _ _ h0 with ⟨ha, hb, hc, hd⟩
      funext i
      fin_cases i
      · exact sub_eq_zero.mp ha
      · exact sub_eq_zero.mp hb
      · exact sub_eq_zero.mp hc
      · exact sub_eq_zero.mp hd
    · rintro ⟨u, hu⟩
      rcases (hmem u).mp hu with ⟨a, b, c, d, rfl⟩
      refine ⟨![a, b, c, d], ?_⟩
      apply Subtype.ext; simp [φ]
  have hfinU : Module.finrank (ZMod 2) U = 4 := by
    have heq := (LinearEquiv.ofBijective φ hφ_bij).finrank_eq
    rw [← heq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self]
    rfl
  have hnondegU : ∀ u ∈ U, (∀ v ∈ U, sympV u v = 0) → u = 0 := by
    intro u hu horth
    rcases (hmem u).mp hu with ⟨a, b, c, d, rfl⟩
    have hf1 := horth f1 (Submodule.subset_span (by simp))
    have he1 := horth e1 (Submodule.subset_span (by simp))
    have hf2 := horth f2 (Submodule.subset_span (by simp))
    have he2 := horth e2 (Submodule.subset_span (by simp))
    have ha : a = 0 := by
      simp only [sympV_add_left, sympV_smul_left, h1, sympV_self, sympV_comm e2 f1, h5,
        sympV_comm f2 f1, h6, mul_one, mul_zero, add_zero, zero_add] at hf1
      exact hf1
    have hb : b = 0 := by
      rw [sympV_comm] at he1
      simp only [sympV_add_right, sympV_smul_right, h1, sympV_self, h3, h4,
        mul_one, mul_zero, add_zero, zero_add] at he1
      exact he1
    have hc : c = 0 := by
      simp only [sympV_add_left, sympV_smul_left, h2, sympV_self, h4, h6,
        mul_one, mul_zero, add_zero, zero_add] at hf2
      exact hf2
    have hd : d = 0 := by
      rw [sympV_comm] at he2
      simp only [sympV_add_right, sympV_smul_right, h2, sympV_self, sympV_comm e2 e1, h3,
        sympV_comm e2 f1, h5, mul_one, mul_zero, add_zero, zero_add] at he2
      exact he2
    simp [ha, hb, hc, hd]
  let proj (v : V4) : V4 :=
    sympV v f1 • e1 + sympV e1 v • f1 + sympV v f2 • e2 + sympV e2 v • f2
  have hproj_mem : ∀ v : V4, proj v ∈ U := fun v => (hmem _).mpr ⟨_, _, _, _, rfl⟩
  have hsub_W : ∀ v : V4, v + proj v ∈ W := by
    intro v u hu
    rcases (hmem u).mp hu with ⟨a, b, c, d, rfl⟩
    have pe1 : sympV e1 (v + proj v) = 0 := by
      simp only [proj, sympV_add_right, sympV_smul_right, sympV_self, h1, h3, h4,
        mul_one, mul_zero, add_zero, zero_add]
      exact zmod2_add_self _
    have pf1 : sympV f1 (v + proj v) = 0 := by
      simp only [proj, sympV_add_right, sympV_smul_right, sympV_self, sympV_comm f1 e1, h1,
        h5, h6, mul_one, mul_zero, add_zero, zero_add]
      rw [sympV_comm f1 v]; exact zmod2_add_self _
    have pe2 : sympV e2 (v + proj v) = 0 := by
      simp only [proj, sympV_add_right, sympV_smul_right, sympV_self, sympV_comm e2 e1, h3,
        sympV_comm e2 f1, h5, h2, mul_one, mul_zero, add_zero, zero_add]
      exact zmod2_add_self _
    have pf2 : sympV f2 (v + proj v) = 0 := by
      simp only [proj, sympV_add_right, sympV_smul_right, sympV_self, sympV_comm f2 e1, h4,
        sympV_comm f2 f1, h6, sympV_comm f2 e2, h2, mul_one, mul_zero, add_zero, zero_add]
      rw [sympV_comm f2 v]; exact zmod2_add_self _
    simp only [sympV_add_left, sympV_smul_left, pe1, pf1, pe2, pf2, mul_zero, add_zero]
  have hinf : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu, hw⟩
    exact hnondegU u hu (fun v hv => by rw [sympV_comm]; exact hw v hv)
  have hsup : U ⊔ W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hadd : v = proj v + (v + proj v) := by
      funext j; apply Prod.ext <;> simp [Pi.add_apply, add_left_comm, zmod2_add_self]
    rw [hadd]
    exact Submodule.add_mem_sup (hproj_mem v) (hsub_W v)
  have hfinW : Module.finrank (ZMod 2) W = 4 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hsup, hinf, finrank_top, finrank_bot, finrank_V4, hfinU] at hsum
    omega
  have hnondegW : ∀ w ∈ W, (∀ w' ∈ W, sympV w w' = 0) → w = 0 := by
    intro w hw horth
    apply sympV_nondeg
    intro v
    have hv : v ∈ U ⊔ W := by rw [hsup]; trivial
    rcases Submodule.mem_sup.mp hv with ⟨u, hu, w', hw', rfl⟩
    rw [sympV_add_right, sympV_comm w u, hw u hu, horth w' hw', add_zero]
  have hpolarW : ∀ u : V4, u ∈ U ↔ ∀ w ∈ W, sympV w u = 0 := by
    intro u
    constructor
    · intro hu w hw; rw [sympV_comm]; exact hw u hu
    · intro horth
      have h0 : u + proj u = 0 := by
        apply hnondegW (u + proj u) (hsub_W u)
        intro w hw
        rw [sympV_add_left, sympV_comm u w, horth w hw, zero_add]
        exact hw (proj u) (hproj_mem u)
      have heq : u = proj u := by
        funext j
        have hj := congrFun h0 j
        apply Prod.ext
        · have h1 := congrArg Prod.fst hj
          simp only [Pi.add_apply, Pi.zero_apply, Prod.fst_add, Prod.fst_zero] at h1
          have := congrArg (· + (proj u j).1) h1
          simpa [add_assoc, zmod2_add_self] using this
        · have h2 := congrArg Prod.snd hj
          simp only [Pi.add_apply, Pi.zero_apply, Prod.snd_add, Prod.snd_zero] at h2
          have := congrArg (· + (proj u j).2) h2
          simpa [add_assoc, zmod2_add_self] using this
      rw [heq]; exact hproj_mem u
  exact ⟨⟨hfinU, hnondegU⟩, ⟨hfinW, hnondegW⟩, hpolarW⟩


lemma doily_exists_sympBasis_minWt {U : Submodule (ZMod 2) V4} (hU : isDoilyV U) :
    ∃ e1 f1 e2 f2 : Q4, isSympBasisQ4 e1 f1 e2 f2 = true ∧
      (∀ u ∈ U, u ≠ 0 → wtV (q4ToV e1) ≤ wtV u) ∧
      U = span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2) := by
  classical
  have hU_ne : U ≠ ⊥ := by
    intro hbot; have := hU.1; rw [hbot, finrank_bot] at this; omega
  have hS_ne : (Finset.univ.filter fun u : V4 => u ∈ U ∧ u ≠ 0).Nonempty := by
    obtain ⟨u0, hu0, hu0_ne⟩ : ∃ u0 ∈ U, u0 ≠ 0 := by
      by_contra h; push_neg at h; apply hU_ne; rw [eq_bot_iff]; exact h
    exact ⟨u0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0, hu0_ne⟩⟩
  obtain ⟨u1, hu1_mem, hu1_min⟩ := Finset.exists_min_image _ wtV hS_ne
  have hu1 : u1 ∈ U := (Finset.mem_filter.mp hu1_mem).2.1
  have hu1_ne : u1 ≠ 0 := (Finset.mem_filter.mp hu1_mem).2.2
  obtain ⟨u2, hu2, h12_ne⟩ : ∃ u2 ∈ U, sympV u1 u2 ≠ 0 := by
    by_contra h; push_neg at h; exact hu1_ne (hU.2 u1 hu1 h)
  have h12 : sympV u1 u2 = 1 := zmod2_eq_one_of_ne_zero h12_ne
  let U' : Submodule (ZMod 2) V4 :=
    { carrier := {u | u ∈ U ∧ sympV u1 u = 0 ∧ sympV u2 u = 0}
      add_mem' := fun {a b} ha hb => ⟨U.add_mem ha.1 hb.1,
        by rw [sympV_add_right, ha.2.1, hb.2.1, add_zero],
        by rw [sympV_add_right, ha.2.2, hb.2.2, add_zero]⟩
      zero_mem' := ⟨U.zero_mem, sympV_zero_right u1, sympV_zero_right u2⟩
      smul_mem' := fun c a ha => ⟨U.smul_mem c ha.1,
        by rw [sympV_smul_right, ha.2.1, mul_zero],
        by rw [sympV_smul_right, ha.2.2, mul_zero]⟩ }
  have hU'_ne : U' ≠ ⊥ := by
    intro hbot
    let ψ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] V4 :=
      { toFun := fun p => p.1 • u1 + p.2 • u2
        map_add' := fun p q => by simp; module
        map_smul' := fun c p => by simp; module }
    have hle : U ≤ LinearMap.range ψ := by
      intro u hu
      let r := u + sympV u u2 • u1 + sympV u1 u • u2
      have hrU : r ∈ U := U.add_mem (U.add_mem hu (U.smul_mem _ hu1)) (U.smul_mem _ hu2)
      have hr1 : sympV u1 r = 0 := by
        simp only [r, sympV_add_right, sympV_smul_right, sympV_self, h12, mul_zero, mul_one, add_zero]
        exact zmod2_add_self _
      have hr2 : sympV u2 r = 0 := by
        simp only [r, sympV_add_right, sympV_smul_right, sympV_self, sympV_comm u2 u1, h12, mul_zero, mul_one, add_zero]
        rw [sympV_comm u2 u]; exact zmod2_add_self _
      have hr0 : r = 0 := by
        have : r ∈ U' := ⟨hrU, hr1, hr2⟩
        rw [hbot] at this; exact this
      refine ⟨(sympV u u2, sympV u1 u), ?_⟩
      funext j; apply Prod.ext
      · have hj := congrArg Prod.fst (congrFun hr0 j)
        simp only [r, Pi.add_apply, Pi.zero_apply, Prod.fst_add, Prod.fst_zero] at hj
        have := congrArg (· + ((sympV u u2 • u1) j).1 + ((sympV u1 u • u2) j).1) hj
        simpa [ψ, add_assoc, add_left_comm, zmod2_add_self] using this.symm
      · have hj := congrArg Prod.snd (congrFun hr0 j)
        simp only [r, Pi.add_apply, Pi.zero_apply, Prod.snd_add, Prod.snd_zero] at hj
        have := congrArg (· + ((sympV u u2 • u1) j).2 + ((sympV u1 u • u2) j).2) hj
        simpa [ψ, add_assoc, add_left_comm, zmod2_add_self] using this.symm
    have hfin1 := Submodule.finrank_mono hle
    have hfin2 : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ 2 := by
      have := LinearMap.finrank_range_le ψ
      rw [Module.finrank_prod, Module.finrank_self] at this
      exact this
    rw [hU.1] at hfin1; omega
  obtain ⟨v3, hv3, hv3_ne⟩ : ∃ v3 ∈ U', v3 ≠ 0 := by
    by_contra h; push_neg at h; apply hU'_ne; rw [eq_bot_iff]; exact h
  obtain ⟨x, hxU, h3x_ne⟩ : ∃ x ∈ U, sympV v3 x ≠ 0 := by
    by_contra h; push_neg at h; exact hv3_ne (hU.2 v3 hv3.1 h)
  let v4 := x + sympV x u2 • u1 + sympV u1 x • u2
  have hv4U : v4 ∈ U := U.add_mem (U.add_mem hxU (U.smul_mem _ hu1)) (U.smul_mem _ hu2)
  have h14 : sympV u1 v4 = 0 := by
    simp only [v4, sympV_add_right, sympV_smul_right, sympV_self, h12, mul_zero, mul_one, add_zero]
    exact zmod2_add_self _
  have h24 : sympV u2 v4 = 0 := by
    simp only [v4, sympV_add_right, sympV_smul_right, sympV_self, sympV_comm u2 u1, h12, mul_zero, mul_one, add_zero]
    rw [sympV_comm u2 x]; exact zmod2_add_self _
  have h34 : sympV v3 v4 = 1 := by
    have : sympV v3 v4 = sympV v3 x := by
      simp only [v4, sympV_add_right, sympV_smul_right, sympV_comm v3 u1, hv3.2.1,
        sympV_comm v3 u2, hv3.2.2, mul_zero, add_zero]
    rw [this]; exact zmod2_eq_one_of_ne_zero h3x_ne
  have hle : span4 u1 u2 v3 v4 ≤ U := by
    rw [span4, Submodule.span_le]
    rintro z (rfl | rfl | rfl | rfl)
    · exact hu1
    · exact hu2
    · exact hv3.1
    · exact hv4U
  have hspan_doily := sympBasis_doily_and_polar h12 h34 hv3.2.1 h14 hv3.2.2 h24
  have heq : span4 u1 u2 v3 v4 = U :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hspan_doily.1.1, hU.1])
  refine ⟨vToQ4 u1, vToQ4 u2, vToQ4 v3, vToQ4 v4, ?_, ?_, ?_⟩
  · have hq : ∀ a b : V4, q4Symp (vToQ4 a) (vToQ4 b) = (sympV a b == 1) := by
      intro a b
      have hs := q4Symp_eq (vToQ4 a) (vToQ4 b)
      rw [q4ToV_vToQ4, q4ToV_vToQ4] at hs
      rw [hs]; cases q4Symp (vToQ4 a) (vToQ4 b) <;> decide
    simp [isSympBasisQ4, hq, h12, h34, hv3.2.1, h14, hv3.2.2, h24]
  · intro u hu hne; rw [q4ToV_vToQ4]
    exact hu1_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hne⟩)
  · rw [q4ToV_vToQ4, q4ToV_vToQ4, q4ToV_vToQ4, q4ToV_vToQ4, heq]


lemma allQ4_complete (x : Q4) : x ∈ allQ4 := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

lemma allQ4_nodup : allQ4.Nodup := by
  have h2 : allQ2.Nodup := by decide
  rw [allQ4, List.nodup_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun c _ => h2.map (fun d1 d2 h => by simpa using h), ?_⟩
      exact h2.imp fun {c1 c2} hne x hx1 hx2 => by
        simp only [List.mem_map] at hx1 hx2
        rcases hx1 with ⟨d1, _, rfl⟩; rcases hx2 with ⟨d2, _, heq⟩
        cases heq; exact hne rfl
    · exact h2.imp fun {b1 b2} hne x hx1 hx2 => by
        simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
        rcases hx1 with ⟨c1, _, d1, _, rfl⟩; rcases hx2 with ⟨c2, _, d2, _, heq⟩
        cases heq; exact hne rfl
  · exact h2.imp fun {a1 a2} hne x hx1 hx2 => by
      simp only [List.mem_flatMap, List.mem_map] at hx1 hx2
      rcases hx1 with ⟨b1, _, c1, _, d1, _, rfl⟩; rcases hx2 with ⟨b2, _, c2, _, d2, _, heq⟩
      cases heq; exact hne rfl

private def bool15 : List (Bool × Bool × Bool × Bool) :=
  [(true,false,false,false), (false,true,false,false), (true,true,false,false),
   (false,false,true,false), (true,false,true,false), (false,true,true,false),
   (true,true,true,false), (false,false,false,true), (true,false,false,true),
   (false,true,false,true), (true,true,false,true), (false,false,true,true),
   (true,false,true,true), (false,true,true,true), (true,true,true,true)]

private lemma bool15_nodup : bool15.Nodup := by decide
private lemma bool15_not_fff : (false, false, false, false) ∉ bool15 := by decide
private lemma bool15_mem (a b c d : Bool) (h : (a, b, c, d) ≠ (false, false, false, false)) :
    (a, b, c, d) ∈ bool15 := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact absurd rfl h | decide

private def combQ4 (e1 f1 e2 f2 : Q4) (a b c d : Bool) : Q4 :=
  q4Add (q4Add (if a then e1 else q4Zero) (if b then f1 else q4Zero))
    (q4Add (if c then e2 else q4Zero) (if d then f2 else q4Zero))

private lemma q4Add_zero_l (x : Q4) : q4Add q4Zero x = x := by
  apply Function.LeftInverse.injective vToQ4_q4ToV; simp [q4ToV_add, q4ToV_zero]

private lemma q4Add_zero_r (x : Q4) : q4Add x q4Zero = x := by
  apply Function.LeftInverse.injective vToQ4_q4ToV; simp [q4ToV_add, q4ToV_zero]

private lemma q4Add_assoc (x y z : Q4) : q4Add (q4Add x y) z = q4Add x (q4Add y z) := by
  apply Function.LeftInverse.injective vToQ4_q4ToV; simp [q4ToV_add, add_assoc]

private lemma spanList_eq (e1 f1 e2 f2 : Q4) :
    [e1, f1, q4Add e1 f1, e2, q4Add e1 e2, q4Add f1 e2, q4Add (q4Add e1 f1) e2,
     f2, q4Add e1 f2, q4Add f1 f2, q4Add (q4Add e1 f1) f2, q4Add e2 f2,
     q4Add (q4Add e1 e2) f2, q4Add (q4Add f1 e2) f2, q4Add (q4Add (q4Add e1 f1) e2) f2] =
    bool15.map (fun p => combQ4 e1 f1 e2 f2 p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp only [bool15, List.map_cons, List.map_nil, combQ4, Bool.false_eq_true,
    ite_true, ite_false, q4Add_zero_l, q4Add_zero_r, q4Add_assoc]

private lemma combQ4_toV (e1 f1 e2 f2 : Q4) (a b c d : Bool) :
    q4ToV (combQ4 e1 f1 e2 f2 a b c d) =
      (if a then (1 : ZMod 2) else 0) • q4ToV e1 + (if b then (1 : ZMod 2) else 0) • q4ToV f1 +
      (if c then (1 : ZMod 2) else 0) • q4ToV e2 + (if d then (1 : ZMod 2) else 0) • q4ToV f2 := by
  have hite : ∀ (t : Bool) (x : Q4),
      q4ToV (if t then x else q4Zero) = (if t then (1 : ZMod 2) else 0) • q4ToV x := by
    intro t x; cases t <;> simp [q4ToV_zero]
  simp only [combQ4, q4ToV_add, hite]; abel

private lemma zmod2_ite_beq (z : ZMod 2) : (if (z == 1) = true then (1 : ZMod 2) else 0) = z := by
  fin_cases z <;> rfl


lemma applyG_sympBasis {g : G4} {e1 f1 e2 f2 : Q4} (hb : isSympBasisQ4 e1 f1 e2 f2 = true) :
    isSympBasisQ4 (applyG g e1) (applyG g f1) (applyG g e2) (applyG g f2) = true := by
  simp only [isSympBasisQ4, applyG_symp] at hb ⊢; exact hb


lemma negLineCountV_applyG_basis (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) (g : G4) (e1 f1 e2 f2 : Q4) :
    negLineCountV S (fun v => v ∈ span4 (q4ToV (applyG g e1)) (q4ToV (applyG g f1)) (q4ToV (applyG g e2)) (q4ToV (applyG g f2))) =
      negLineCountV S (fun v => v ∈ span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)) ∧
    negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV (applyG g e1)) (q4ToV (applyG g f1)) (q4ToV (applyG g e2)) (q4ToV (applyG g f2)))) =
      negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2))) := by
  have hmap : span4 (q4ToV (applyG g e1)) (q4ToV (applyG g f1)) (q4ToV (applyG g e2)) (q4ToV (applyG g f2)) =
      (span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)).map (gEquiv g).toLinearMap := by
    simp only [span4, Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
      LinearEquiv.coe_coe, gEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, vToQ4_q4ToV]
  have hpol : polarSub ((span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)).map (gEquiv g).toLinearMap) =
      (polarSub (span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2))).map (gEquiv g).toLinearMap := by
    ext w
    simp only [polarSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hw
      refine ⟨(gEquiv g).symm w, fun u hu => ?_, (gEquiv g).apply_symm_apply w⟩
      have := hw (gEquiv g u) ⟨u, hu, rfl⟩
      rw [← gEquiv_symp g u ((gEquiv g).symm w), (gEquiv g).apply_symm_apply]
      exact this
    · rintro ⟨w0, hw0, rfl⟩ u ⟨u0, hu0, rfl⟩
      rw [gEquiv_symp]; exact hw0 u0 hu0
  rw [hmap, hpol]
  exact ⟨negLineCountV_map_gEquiv S hS g _, negLineCountV_map_gEquiv S hS g _⟩
lemma V4_add_self_cancel (a b : V4) : a + (a + b) = b := by
  funext j; apply Prod.ext <;>
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, ← add_assoc, zmod2_add_self, zero_add]

lemma swap_f1_span4 (e1 f1 e2 f2 : Q4) :
    span4 (q4ToV e1) (q4ToV (q4Add e1 f1)) (q4ToV e2) (q4ToV f2) =
      span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2) := by
  rw [span4, span4, q4ToV_add]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro x (rfl | rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rintro x (rfl | rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · have h1 : q4ToV e1 ∈ Submodule.span (ZMod 2) ({q4ToV e1, q4ToV e1 + q4ToV f1, q4ToV e2, q4ToV f2} : Set V4) :=
        Submodule.subset_span (by simp)
      have h2 : q4ToV e1 + q4ToV f1 ∈ Submodule.span (ZMod 2) ({q4ToV e1, q4ToV e1 + q4ToV f1, q4ToV e2, q4ToV f2} : Set V4) :=
        Submodule.subset_span (by simp)
      simpa [V4_add_self_cancel] using Submodule.add_mem _ h1 h2
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)

lemma swap_f2_span4 (e1 f1 e2 f2 : Q4) :
    span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV (q4Add e2 f2)) =
      span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2) := by
  rw [span4, span4, q4ToV_add]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro x (rfl | rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  · rintro x (rfl | rfl | rfl | rfl)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · have h1 : q4ToV e2 ∈ Submodule.span (ZMod 2) ({q4ToV e1, q4ToV f1, q4ToV e2, q4ToV e2 + q4ToV f2} : Set V4) :=
        Submodule.subset_span (by simp)
      have h2 : q4ToV e2 + q4ToV f2 ∈ Submodule.span (ZMod 2) ({q4ToV e1, q4ToV f1, q4ToV e2, q4ToV e2 + q4ToV f2} : Set V4) :=
        Submodule.subset_span (by simp)
      simpa [V4_add_self_cancel] using Submodule.add_mem _ h1 h2

lemma q4Symp_add_right (a b c : Q4) : q4Symp a (q4Add b c) = xor (q4Symp a b) (q4Symp a c) := by
  have h := sympV_add_right (q4ToV a) (q4ToV b) (q4ToV c)
  rw [← q4ToV_add, q4Symp_eq, q4Symp_eq, q4Symp_eq] at h
  cases h1 : q4Symp a (q4Add b c) <;> cases h2 : q4Symp a b <;> cases h3 : q4Symp a c <;>
    rw [h1, h2, h3] at h <;> first | rfl | exact absurd h (by decide)

lemma q4Symp_self (a : Q4) : q4Symp a a = false := by
  have h := sympV_self (q4ToV a)
  rw [q4Symp_eq] at h
  cases h1 : q4Symp a a
  · rfl
  · rw [h1] at h; exact absurd h (by decide)

lemma q4Symp_comm (a b : Q4) : q4Symp a b = q4Symp b a := by
  have h := sympV_comm (q4ToV a) (q4ToV b)
  rw [q4Symp_eq, q4Symp_eq] at h
  cases h1 : q4Symp a b <;> cases h2 : q4Symp b a <;>
    rw [h1, h2] at h <;> first | rfl | exact absurd h (by decide)

lemma swap_f1_basis {e1 f1 e2 f2 : Q4} (hb : isSympBasisQ4 e1 f1 e2 f2 = true) :
    isSympBasisQ4 e1 (q4Add e1 f1) e2 f2 = true := by
  simp only [isSympBasisQ4, Bool.and_eq_true, Bool.not_eq_true'] at hb ⊢
  rcases hb with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  have h7 : q4Symp (q4Add e1 f1) e2 = false := by
    rw [q4Symp_comm, q4Symp_add_right, q4Symp_comm e2 e1, q4Symp_comm e2 f1, h3, h5]; rfl
  have h8 : q4Symp (q4Add e1 f1) f2 = false := by
    rw [q4Symp_comm, q4Symp_add_right, q4Symp_comm f2 e1, q4Symp_comm f2 f1, h4, h6]; rfl
  have h9 : q4Symp e1 (q4Add e1 f1) = true := by
    rw [q4Symp_add_right, q4Symp_self, h1]; rfl
  exact ⟨⟨⟨⟨⟨h9, h2⟩, h3⟩, h4⟩, h7⟩, h8⟩

lemma swap_f2_basis {e1 f1 e2 f2 : Q4} (hb : isSympBasisQ4 e1 f1 e2 f2 = true) :
    isSympBasisQ4 e1 f1 e2 (q4Add e2 f2) = true := by
  simp only [isSympBasisQ4, Bool.and_eq_true, Bool.not_eq_true'] at hb ⊢
  rcases hb with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
  simp [q4Symp_add_right, q4Symp_self, h1, h2, h3, h4, h5, h6]

lemma q4Add_inv (a b : Q4) : q4Add a (q4Add a b) = b := by
  apply Function.LeftInverse.injective vToQ4_q4ToV
  simp only [q4ToV_add, V4_add_self_cancel]

lemma q2Code_lt (q : Q2) : q2Code q < 4 := by cases q <;> decide
lemma q2Code_inj {a b : Q2} (h : q2Code a = q2Code b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

lemma q4Code_inj {a b : Q4} (h : q4Code a = q4Code b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [q4Code] at h
  have := q2Code_lt a0; have := q2Code_lt a1; have := q2Code_lt a2; have := q2Code_lt a3
  have := q2Code_lt b0; have := q2Code_lt b1; have := q2Code_lt b2; have := q2Code_lt b3
  have h0 : q2Code a0 = q2Code b0 := by omega
  have h1 : q2Code a1 = q2Code b1 := by omega
  have h2 : q2Code a2 = q2Code b2 := by omega
  have h3 : q2Code a3 = q2Code b3 := by omega
  rw [q2Code_inj h0, q2Code_inj h1, q2Code_inj h2, q2Code_inj h3]

lemma q4Symp_ne_zero {a b : Q4} (h : q4Symp a b = true) : a ≠ q4Zero ∧ b ≠ q4Zero := by
  constructor
  · intro ha; subst ha; simp [q4Symp, q4Zero, q2Symp] at h
  · intro hb; rw [q4Symp_comm] at h; subst hb; simp [q4Symp, q4Zero, q2Symp] at h



lemma localExpV_coord_swap (a b : ZMod 2 × ZMod 2) : localExpV b a = -localExpV a b := by
  rcases a with ⟨x, z⟩; rcases b with ⟨y, t⟩
  fin_cases x <;> fin_cases z <;> fin_cases y <;> fin_cases t <;> decide

lemma localExpV_coord_add (a b : ZMod 2 × ZMod 2) : localExpV a (a + b) = -localExpV a b := by
  rcases a with ⟨x, z⟩; rcases b with ⟨y, t⟩
  fin_cases x <;> fin_cases z <;> fin_cases y <;> fin_cases t <;> decide

lemma localExpV_swap (u v : V4) : localExpSumV v u = -localExpSumV u v := by
  unfold localExpSumV
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => localExpV_coord_swap (u j) (v j)

lemma localExpV_add_right (u v : V4) : localExpSumV u (u + v) = -localExpSumV u v := by
  unfold localExpSumV
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => localExpV_coord_add (u j) (v j)

lemma neg_two_zmod4 : (-(2 : ZMod 4)) = 2 := by decide

lemma negRepsV_symm {S : Finset (V4 × V4)} (hS : ∀ p, p ∈ S) {U : Submodule (ZMod 2) V4} {a b : V4}
    (h : (a, b) ∈ negRepsV S (fun v => v ∈ U)) : (b, a) ∈ negRepsV S (fun v => v ∈ U) := by
  simp only [negRepsV, Finset.mem_filter, hS, true_and] at h ⊢
  rcases h with ⟨ha, hb, ha0, hb0, hab, hsymp, hneg⟩
  refine ⟨hb, ha, hb0, ha0, hab.symm, by rw [sympV_comm]; exact hsymp, ?_⟩
  rw [localExpV_swap, hneg, neg_two_zmod4]

lemma negRepsV_add_right {S : Finset (V4 × V4)} (hS : ∀ p, p ∈ S) {U : Submodule (ZMod 2) V4} {a b : V4}
    (h : (a, b) ∈ negRepsV S (fun v => v ∈ U)) : (a, a + b) ∈ negRepsV S (fun v => v ∈ U) := by
  simp only [negRepsV, Finset.mem_filter, hS, true_and] at h ⊢
  rcases h with ⟨ha, hb, ha0, hb0, hab, hsymp, hneg⟩
  have hab0 : a + b ≠ 0 := by
    intro h0; apply hab
    have := congrArg (a + ·) h0
    rw [V4_add_self_cancel, add_zero] at this; exact this.symm
  have ha_ne_ab : a ≠ a + b := by
    intro h0; apply hb0
    have := congrArg (a + ·) h0
    rw [V4_add_self_cancel, show a + a = 0 from by funext j; apply Prod.ext <;> exact zmod2_add_self _] at this
    exact this.symm
  refine ⟨ha, U.add_mem ha hb, ha0, hab0, ha_ne_ab, ?_, ?_⟩
  · rw [sympV_add_right, sympV_self, hsymp, add_zero]
  · rw [localExpV_add_right, hneg, neg_two_zmod4]

lemma six_mul_negLineCountV (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) (U : Submodule (ZMod 2) V4) :
    6 * negLineCountV S (fun v => v ∈ U) = (negRepsV S (fun v => v ∈ U)).card := by
  classical
  let R := negRepsV S (fun v => v ∈ U)
  let f : V4 × V4 → Finset V4 := fun p => tripleV p.1 p.2
  have himg : negLineCountV S (fun v => v ∈ U) = (R.image f).card := by
    unfold negLineCountV
    congr 1
    ext S; simp only [Finset.mem_image, f, R]
  rw [himg]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := R.image f) (fun x hx => Finset.mem_image_of_mem f hx)]
  have hfib : ∀ T ∈ R.image f, (R.filter fun p => f p = T).card = 6 := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨⟨a, b⟩, hab_R, rfl⟩
    have hab_props : (a ∈ U ∧ b ∈ U ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ sympV a b = 0 ∧ localExpSumV a b = 2) := by
      simp only [R, negRepsV, Finset.mem_filter] at hab_R; exact hab_R.2
    have ha0 : a ≠ 0 := hab_props.2.2.1
    have hb0 : b ≠ 0 := hab_props.2.2.2.1
    have hab : a ≠ b := hab_props.2.2.2.2.1
    have hab_ne_a : a + b ≠ a := by
      intro h; apply hb0
      have := congrArg (a + ·) h
      rw [V4_add_self_cancel, show a + a = 0 from by funext j; apply Prod.ext <;> exact zmod2_add_self _] at this
      exact this
    have hab_ne_b : a + b ≠ b := by
      intro h; apply ha0
      have := congrArg (· + b) h
      rw [add_assoc, show b + b = 0 from by funext j; apply Prod.ext <;> exact zmod2_add_self _, add_zero] at this
      exact this
    have hba_R : (b, a) ∈ R := negRepsV_symm hS hab_R
    have haab_R : (a, a + b) ∈ R := negRepsV_add_right hS hab_R
    have haba_R : (a + b, a) ∈ R := negRepsV_symm hS haab_R
    have hbab_R : (b, a + b) ∈ R := by
      have := negRepsV_add_right hS hba_R; rwa [add_comm b a] at this
    have habb_R : (a + b, b) ∈ R := negRepsV_symm hS hbab_R
    have hset : (R.filter fun p => f p = f (a, b)) =
        {(a, b), (b, a), (a, a + b), (a + b, a), (b, a + b), (a + b, b)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hxy_R, hfxy⟩
        have hxy_ne : x ≠ y := by
          simp only [R, negRepsV, Finset.mem_filter] at hxy_R
          exact hxy_R.2.2.2.2.2.1
        have hx_mem : x ∈ tripleV a b := by dsimp only [f] at hfxy; rw [← hfxy]; exact (mem_tripleV x y x).mpr (Or.inl rfl)
        have hy_mem : y ∈ tripleV a b := by dsimp only [f] at hfxy; rw [← hfxy]; exact (mem_tripleV x y y).mpr (Or.inr (Or.inl rfl))
        rw [mem_tripleV] at hx_mem hy_mem
        rcases hx_mem with rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl <;>
          first | exact absurd rfl hxy_ne | simp
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨hab_R, rfl⟩
        · exact ⟨hba_R, by ext z; simp only [f, mem_tripleV, add_comm]; tauto⟩
        · exact ⟨haab_R, by ext z; simp only [f, mem_tripleV, V4_add_self_cancel]; tauto⟩
        · exact ⟨haba_R, by
            have h1 : ∀ u v : V4, (u + v) + u = v := fun u v => by rw [add_comm (u + v) u, V4_add_self_cancel]
            dsimp only [f]; ext z; rw [mem_tripleV, mem_tripleV, h1]
            exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
                   fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩⟩
        · exact ⟨hbab_R, by
            have h1 : ∀ u v : V4, v + (u + v) = u := fun u v => by rw [add_comm u v, V4_add_self_cancel]
            dsimp only [f]; ext z; rw [mem_tripleV, mem_tripleV, h1]
            exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h,
                   fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h)⟩⟩
        · exact ⟨habb_R, by
            have h1 : ∀ u v : V4, (u + v) + v = u := fun u v => by rw [add_assoc, show v + v = 0 from by funext j; apply Prod.ext <;> exact zmod2_add_self _, add_zero]
            dsimp only [f]; ext z; rw [mem_tripleV, mem_tripleV, h1]
            exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h,
                   fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h⟩⟩
    rw [hset]
    rw [Finset.card_insert_of_notMem (by simp [hab, hab.symm, hab_ne_a, hab_ne_a.symm, hab_ne_b, hab_ne_b.symm])]
    rw [Finset.card_insert_of_notMem (by simp [hab, hab.symm, hab_ne_a, hab_ne_a.symm, hab_ne_b, hab_ne_b.symm])]
    rw [Finset.card_insert_of_notMem (by simp [hab, hab.symm, hab_ne_a, hab_ne_a.symm, hab_ne_b, hab_ne_b.symm])]
    rw [Finset.card_insert_of_notMem (by simp [hab, hab.symm, hab_ne_a, hab_ne_a.symm, hab_ne_b, hab_ne_b.symm])]
    rw [Finset.card_insert_of_notMem (by simp [hab, hab.symm, hab_ne_a, hab_ne_a.symm, hab_ne_b, hab_ne_b.symm])]
    simp
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

lemma countNegWith_eq (x : Q4) (xs : List Q4) (hnd : xs.Nodup) :
    countNegWith x xs = (xs.toFinset.filter fun y => !q4Symp x y && q4Neg x y).card := by
  induction xs with
  | nil => simp [countNegWith]
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    simp only [countNegWith, List.toFinset_cons, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem]
      · rw [ih hnd.2]; omega
      · simp [hnd.1]
    · rw [ih hnd.2]; omega

lemma q4Neg_symm_of_comm {a b : Q4} (hs : q4Symp a b = false) : q4Neg b a = q4Neg a b := by
  rw [Bool.eq_iff_iff, q4Neg_eq, q4Neg_eq, localExpV_swap]
  constructor
  · intro h; have := congrArg Neg.neg h; simp only [neg_neg] at this; rw [this, neg_two_zmod4]
  · intro h; rw [h, neg_two_zmod4]

lemma two_mul_countNegPairs (L : List Q4) (hnd : L.Nodup) :
    2 * countNegPairs L =
      ((L.toFinset ×ˢ L.toFinset).filter fun p => p.1 ≠ p.2 ∧ q4Symp p.1 p.2 = false ∧ q4Neg p.1 p.2 = true).card := by
  induction L with
  | nil => simp [countNegPairs]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [countNegPairs, mul_add, ih hnd.2]
    set S := xs.toFinset
    have hxS : x ∉ S := by simpa [S] using hnd.1
    set A := (S.filter fun y => !q4Symp x y && q4Neg x y)
    have hA : countNegWith x xs = A.card := countNegWith_eq x xs hnd.2
    let P : Q4 × Q4 → Prop := fun p => p.1 ≠ p.2 ∧ q4Symp p.1 p.2 = false ∧ q4Neg p.1 p.2 = true
    have hpart : ((insert x S ×ˢ insert x S).filter P) =
        ((S ×ˢ S).filter P) ∪ (A.image fun y => (x, y)) ∪ (A.image fun y => (y, x)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, A, P, Bool.and_eq_true, Bool.not_eq_true', Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | hu, rfl | hv⟩, hne, hs, hn⟩
        · exact absurd rfl hne
        · left; right; exact ⟨v, ⟨hv, hs, hn⟩, rfl, rfl⟩
        · right; refine ⟨u, ⟨hu, ?_, ?_⟩, rfl, rfl⟩
          · rw [q4Symp_comm]; exact hs
          · rw [q4Neg_symm_of_comm hs]; exact hn
        · left; left; exact ⟨⟨hu, hv⟩, hne, hs, hn⟩
      · rintro ((⟨⟨hu, hv⟩, hne, hs, hn⟩ | ⟨y, ⟨hy, hs, hn⟩, rfl, rfl⟩) | ⟨y, ⟨hy, hs, hn⟩, rfl, rfl⟩)
        · exact ⟨⟨Or.inr hu, Or.inr hv⟩, hne, hs, hn⟩
        · exact ⟨⟨Or.inl rfl, Or.inr hy⟩, fun h => hxS (h ▸ hy), hs, hn⟩
        · refine ⟨⟨Or.inr hy, Or.inl rfl⟩, fun h => hxS (h ▸ hy), ?_, ?_⟩
          · rw [q4Symp_comm]; exact hs
          · rw [q4Neg_symm_of_comm hs]; exact hn
    rw [List.toFinset_cons, hpart]
    have hd1 : Disjoint ((S ×ˢ S).filter P) (A.image fun y => (x, y)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨y, _, rfl⟩
      exact hxS (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1
    have hd2 : Disjoint (((S ×ˢ S).filter P) ∪ (A.image fun y => (x, y))) (A.image fun y => (y, x)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp2 with ⟨y, hyA, rfl⟩
      rcases Finset.mem_union.mp hp1 with h1 | h2
      · exact hxS (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
      · rcases Finset.mem_image.mp h2 with ⟨z, _, hz⟩
        have hxy : x = y := congrArg Prod.fst hz
        exact hxS (hxy ▸ (Finset.mem_filter.mp hyA).1)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hc1 : (A.image fun y => (x, y)).card = A.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
    have hc2 : (A.image fun y => (y, x)).card = A.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    rw [hc1, hc2, hA]; dsimp only [P] at *; omega

lemma three_mul_negLineCountV_of_list (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) (U : Submodule (ZMod 2) V4) (L : List Q4)
    (hnd : L.Nodup) (hiff : ∀ x : Q4, x ∈ L ↔ x ≠ q4Zero ∧ q4ToV x ∈ U) :
    3 * negLineCountV S (fun v => v ∈ U) = countNegPairs L := by
  have h6 := six_mul_negLineCountV S hS U
  have h2 := two_mul_countNegPairs L hnd
  have hbij : (negRepsV S (fun v => v ∈ U)).card =
      ((L.toFinset ×ˢ L.toFinset).filter fun p => p.1 ≠ p.2 ∧ q4Symp p.1 p.2 = false ∧ q4Neg p.1 p.2 = true).card := by
    symm
    refine Finset.card_bij (fun p _ => (q4ToV p.1, q4ToV p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, hiff] at hp
      simp only [negRepsV, Finset.mem_filter, hS, true_and]
      refine ⟨hp.1.1.2, hp.1.2.2, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; apply hp.1.1.1; rw [← vToQ4_q4ToV a, h, ← q4ToV_zero, vToQ4_q4ToV]
      · intro h; apply hp.1.2.1; rw [← vToQ4_q4ToV b, h, ← q4ToV_zero, vToQ4_q4ToV]
      · intro h; apply hp.2.1; rw [← vToQ4_q4ToV a, h, vToQ4_q4ToV]
      · rw [q4Symp_eq, hp.2.2.1]; rfl
      · exact (q4Neg_eq a b).mp hp.2.2.2
    · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
      have h1 : q4ToV a1 = q4ToV a2 := congrArg Prod.fst h
      have h2' : q4ToV b1 = q4ToV b2 := congrArg Prod.snd h
      exact Prod.ext (by rw [← vToQ4_q4ToV a1, h1, vToQ4_q4ToV]) (by rw [← vToQ4_q4ToV b1, h2', vToQ4_q4ToV])
    · rintro ⟨u, v⟩ hp
      simp only [negRepsV, Finset.mem_filter, hS, true_and] at hp
      refine ⟨(vToQ4 u, vToQ4 v), ?_, Prod.ext (q4ToV_vToQ4 u) (q4ToV_vToQ4 v)⟩
      simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, hiff, q4ToV_vToQ4]
      refine ⟨⟨⟨fun h => hp.2.2.1 (by rw [← q4ToV_vToQ4 u, h, q4ToV_zero]), hp.1⟩,
               ⟨fun h => hp.2.2.2.1 (by rw [← q4ToV_vToQ4 v, h, q4ToV_zero]), hp.2.1⟩⟩,
              fun h => hp.2.2.2.2.1 (by rw [← q4ToV_vToQ4 u, h, q4ToV_vToQ4]), ?_, ?_⟩
      · have hs := q4Symp_eq (vToQ4 u) (vToQ4 v)
        rw [q4ToV_vToQ4, q4ToV_vToQ4, hp.2.2.2.2.2.1] at hs
        cases hq : q4Symp (vToQ4 u) (vToQ4 v) <;> simp [hq] at hs; rfl
      · exact (q4Neg_eq _ _).mpr (by rw [q4ToV_vToQ4, q4ToV_vToQ4]; exact hp.2.2.2.2.2.2)
  omega

lemma three_mul_negLineCountV_span4 (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) {e1 f1 e2 f2 : Q4} (hb : isSympBasisQ4 e1 f1 e2 f2 = true) :
    3 * negLineCountV S (fun v => v ∈ span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)) =
      countNegPairs (spanList e1 f1 e2 f2) := by
  rcases isSympBasis_props hb with ⟨h1, h2, h3, h4, h5, h6⟩
  have hli := sympBasis_linIndep h1 h2 h3 h4 h5 h6
  have hinj : Function.Injective (fun t : Bool × Bool × Bool × Bool => combQ4 e1 f1 e2 f2 t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    intro ⟨a1, b1, c1, d1⟩ ⟨a2, b2, c2, d2⟩ heq
    have hv := congrArg q4ToV heq
    simp only [combQ4_toV] at hv
    have h0 := hli
      ((if a1 then 1 else 0) - (if a2 then 1 else 0))
      ((if b1 then 1 else 0) - (if b2 then 1 else 0))
      ((if c1 then 1 else 0) - (if c2 then 1 else 0))
      ((if d1 then 1 else 0) - (if d2 then 1 else 0))
      (by
        simp only [sub_smul]
        have hre : (if a1 then (1 : ZMod 2) else 0) • q4ToV e1 - (if a2 then (1 : ZMod 2) else 0) • q4ToV e1 +
          ((if b1 then (1 : ZMod 2) else 0) • q4ToV f1 - (if b2 then (1 : ZMod 2) else 0) • q4ToV f1) +
          ((if c1 then (1 : ZMod 2) else 0) • q4ToV e2 - (if c2 then (1 : ZMod 2) else 0) • q4ToV e2) +
          ((if d1 then (1 : ZMod 2) else 0) • q4ToV f2 - (if d2 then (1 : ZMod 2) else 0) • q4ToV f2) =
          ((if a1 then (1 : ZMod 2) else 0) • q4ToV e1 + (if b1 then (1 : ZMod 2) else 0) • q4ToV f1 +
            (if c1 then (1 : ZMod 2) else 0) • q4ToV e2 + (if d1 then (1 : ZMod 2) else 0) • q4ToV f2) -
          ((if a2 then (1 : ZMod 2) else 0) • q4ToV e1 + (if b2 then (1 : ZMod 2) else 0) • q4ToV f1 +
            (if c2 then (1 : ZMod 2) else 0) • q4ToV e2 + (if d2 then (1 : ZMod 2) else 0) • q4ToV f2) := by abel
        rw [hre, hv, sub_self])
    have ha : a1 = a2 := by cases a1 <;> cases a2 <;> simp at h0 ⊢
    have hb' : b1 = b2 := by cases b1 <;> cases b2 <;> simp at h0 ⊢
    have hc : c1 = c2 := by cases c1 <;> cases c2 <;> simp at h0 ⊢
    have hd : d1 = d2 := by cases d1 <;> cases d2 <;> simp at h0 ⊢
    simp [ha, hb', hc, hd]
  have hsp_eq : spanList e1 f1 e2 f2 = bool15.map (fun t => combQ4 e1 f1 e2 f2 t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    dsimp only [spanList]; exact spanList_eq e1 f1 e2 f2
  apply three_mul_negLineCountV_of_list S hS
  · rw [hsp_eq]; exact bool15_nodup.map hinj
  · intro x
    rw [hsp_eq, List.mem_map]
    constructor
    · rintro ⟨⟨a, b, c, d⟩, hmem, rfl⟩
      refine ⟨?_, ?_⟩
      · intro h0
        have hfff : combQ4 e1 f1 e2 f2 false false false false = q4Zero := rfl
        have := hinj (a₁ := (a, b, c, d)) (a₂ := (false, false, false, false)) (h0.trans hfff.symm)
        exact bool15_not_fff (this ▸ hmem)
      · rw [combQ4_toV]
        exact (sympBasis_span_mem h1 h2 h3 h4 h5 h6 _).mpr ⟨_, _, _, _, rfl⟩
    · rintro ⟨hx0, hxU⟩
      rcases (sympBasis_span_mem h1 h2 h3 h4 h5 h6 _).mp hxU with ⟨ca, cb, cc, cd, hcv⟩
      refine ⟨(ca == 1, cb == 1, cc == 1, cd == 1), ?_, ?_⟩
      · apply bool15_mem
        intro hfff
        have h0 : q4ToV x = 0 := by
          rw [hcv]
          have hz : ∀ c : ZMod 2, (c == 1) = false → c = 0 := by decide
          have h1' : ca = 0 := hz ca (congrArg Prod.fst hfff)
          have h2' : cb = 0 := hz cb (congrArg (fun p => p.2.1) hfff)
          have h3' : cc = 0 := hz cc (congrArg (fun p => p.2.2.1) hfff)
          have h4' : cd = 0 := hz cd (congrArg (fun p => p.2.2.2) hfff)
          simp [h1', h2', h3', h4']
        exact hx0 (by rw [← vToQ4_q4ToV x, h0, ← q4ToV_zero, vToQ4_q4ToV])
      · rw [← vToQ4_q4ToV x, ← vToQ4_q4ToV (combQ4 _ _ _ _ _ _ _ _)]
        congr 1; rw [combQ4_toV, hcv, zmod2_ite_beq, zmod2_ite_beq, zmod2_ite_beq, zmod2_ite_beq]

lemma three_mul_negLineCountV_polar (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) {e1 f1 e2 f2 : Q4} (hb : isSympBasisQ4 e1 f1 e2 f2 = true) :
    3 * negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2))) =
      countNegPairs (allQ4.filter fun x =>
        x != q4Zero && !q4Symp e1 x && !q4Symp f1 x && !q4Symp e2 x && !q4Symp f2 x) := by
  apply three_mul_negLineCountV_of_list S hS
  · exact allQ4_nodup.filter _
  · intro x
    simp only [List.mem_filter, allQ4_complete, true_and, Bool.and_eq_true, bne_iff_ne,
      Bool.not_eq_true', polarSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq]
    have hs : ∀ a : Q4, q4Symp a x = false ↔ sympV (q4ToV a) (q4ToV x) = 0 := fun a => by
      rw [q4Symp_eq]; cases q4Symp a x <;> decide
    rw [hs e1, hs f1, hs e2, hs f2]
    rcases isSympBasis_props hb with ⟨h1, h2, h3, h4, h5, h6⟩
    constructor
    · rintro ⟨⟨⟨⟨hx0, he1⟩, hf1⟩, he2⟩, hf2⟩
      refine ⟨hx0, fun u hu => ?_⟩
      rcases (sympBasis_span_mem h1 h2 h3 h4 h5 h6 u).mp hu with ⟨a, b, c, d, rfl⟩
      simp only [sympV_add_left, sympV_smul_left, he1, hf1, he2, hf2, mul_zero, add_zero]
    · rintro ⟨hx0, hpol⟩
      refine ⟨⟨⟨⟨hx0, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact hpol _ (Submodule.subset_span (by simp))
      · exact hpol _ (Submodule.subset_span (by simp))
      · exact hpol _ (Submodule.subset_span (by simp))
      · exact hpol _ (Submodule.subset_span (by simp))

lemma inPair3_sound {a b : ℕ} (h : inPair3 (3 * a) (3 * b) = true) :
    (min a b, max a b) ∈ possiblePairsV := by
  have ha : a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 ∨ a = 11 := by
    unfold inPair3 at h; split at h <;> first | omega | contradiction
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · simp only [inPair3, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · have hb : b = 3 := by omega
      subst hb; decide
    · have hb : b = 5 := by omega
      subst hb; decide
    · have hb : b = 7 := by omega
      subst hb; decide
    · have hb : b = 11 := by omega
      subst hb; decide
  · simp only [inPair3, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · have hb : b = 3 := by omega
      subst hb; decide
    · have hb : b = 5 := by omega
      subst hb; decide
    · have hb : b = 7 := by omega
      subst hb; decide
  · simp only [inPair3, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((h | h) | h) | h
    · have hb : b = 3 := by omega
      subst hb; decide
    · have hb : b = 5 := by omega
      subst hb; decide
    · have hb : b = 7 := by omega
      subst hb; decide
    · have hb : b = 9 := by omega
      subst hb; decide
  · simp only [inPair3, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · have hb : b = 7 := by omega
      subst hb; decide
    · have hb : b = 9 := by omega
      subst hb; decide
  · simp only [inPair3, beq_iff_eq] at h
    have hb : b = 3 := by omega
    subst hb; decide

lemma minWt_applyG {g : G4} {e1 f1 e2 f2 : Q4}
    (hmin : ∀ u ∈ span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2), u ≠ 0 → wtV (q4ToV e1) ≤ wtV u) :
    ∀ u ∈ span4 (q4ToV (applyG g e1)) (q4ToV (applyG g f1)) (q4ToV (applyG g e2)) (q4ToV (applyG g f2)),
      u ≠ 0 → wtV (q4ToV (applyG g e1)) ≤ wtV u := by
  have hmap : span4 (q4ToV (applyG g e1)) (q4ToV (applyG g f1)) (q4ToV (applyG g e2)) (q4ToV (applyG g f2)) =
      (span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)).map (gEquiv g).toLinearMap := by
    simp only [span4, Submodule.map_span, Set.image_insert_eq, Set.image_singleton,
      LinearEquiv.coe_coe, gEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, vToQ4_q4ToV]
  rw [hmap]
  rintro _ ⟨u, hu, rfl⟩ hne
  have hu0 : u ≠ 0 := fun h => hne (by simp [h])
  simp only [LinearEquiv.coe_coe, gEquiv_wt]; rw [q4Wt_eq, applyG_wt, ← q4Wt_eq]
  exact hmin u hu hu0

lemma minWt_q4Wt_mem {e1 f1 e2 f2 x : Q4}
    (hmin : ∀ u ∈ span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2), u ≠ 0 → wtV (q4ToV e1) ≤ wtV u)
    (hxU : q4ToV x ∈ span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)) (hx0 : x ≠ q4Zero) :
    q4Wt e1 ≤ q4Wt x := by
  rw [← q4Wt_eq, ← q4Wt_eq]
  exact hmin (q4ToV x) hxU (fun h => hx0 (by rw [← vToQ4_q4ToV x, h, ← q4ToV_zero, vToQ4_q4ToV]))

lemma list_filter3 (L : List Q4) (p1 p2 p3 : Q4 → Bool) :
    ((L.filter p1).filter p2).filter p3 = L.filter (fun x => p1 x && p2 x && p3 x) := by
  rw [List.filter_filter, List.filter_filter]
  congr 1; funext x
  cases p1 x <;> cases p2 x <;> cases p3 x <;> rfl

lemma from_checkOrbit (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) {v1 v2 : Q4} {w : Nat} {e2s : List Q4}
    (hw : q4Wt v1 = w) (hchk : checkOrbitFast v1 v2 w e2s = true)
    {e2 f2 : Q4} (he2 : e2 ∈ e2s) (hb : isSympBasisQ4 v1 v2 e2 f2 = true)
    (hmin : ∀ u ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2), u ≠ 0 → wtV (q4ToV v1) ≤ wtV u) :
    inPair3 (3 * negLineCountV S (fun v => v ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2)))
      (3 * negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2)))) = true := by
  have hrun : ∀ f2' : Q4, isSympBasisQ4 v1 v2 e2 f2' = true →
      q4Code f2' < q4Code (q4Add e2 f2') →
      (∀ u ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2'), u ≠ 0 → wtV (q4ToV v1) ≤ wtV u) →
      inPair3 (3 * negLineCountV S (fun v => v ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2')))
        (3 * negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2')))) = true := by
    intro f2' hb' hlt hmin'
    simp only [checkOrbitFast, List.all_eq_true] at hchk
    have hb_props := hb'
    simp only [isSympBasisQ4, Bool.and_eq_true, Bool.not_eq_true'] at hb_props
    have hf2_mem : f2' ∈ allQ4.filter fun x => x != q4Zero && !q4Symp v1 x && !q4Symp v2 x := by
      simp only [List.mem_filter, allQ4_complete, true_and, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      exact ⟨⟨(q4Symp_ne_zero hb_props.1.1.1.1.2).2, hb_props.1.1.2⟩, hb_props.2⟩
    have hstep := hchk e2 he2 f2' hf2_mem
    have hcond : (q4Symp e2 f2' && decide (q4Code f2' < q4Code (q4Add e2 f2'))) = true := by
      simp [hb_props.1.1.1.1.2, hlt]
    simp only [hcond, ite_true] at hstep
    have hsp_wt : (spanList v1 v2 e2 f2').all (fun x => decide (w ≤ q4Wt x)) = true := by
      rw [List.all_eq_true]
      intro x hx
      rw [decide_eq_true_eq, ← hw]
      rcases isSympBasis_props hb' with ⟨h1, h2, h3, h4, h5, h6⟩
      have hli := sympBasis_linIndep h1 h2 h3 h4 h5 h6
      dsimp only [spanList] at hx; rw [spanList_eq, List.mem_map] at hx
      rcases hx with ⟨⟨a, b, c, d⟩, hmem, rfl⟩
      apply minWt_q4Wt_mem hmin'
      · rw [combQ4_toV]; exact (sympBasis_span_mem h1 h2 h3 h4 h5 h6 _).mpr ⟨_, _, _, _, rfl⟩
      · intro h0
        have hv : q4ToV (combQ4 v1 v2 e2 f2' a b c d) = 0 := by rw [h0, q4ToV_zero]
        rw [combQ4_toV] at hv
        have h0' := hli (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) (if d then 1 else 0) hv
        have ha : a = false := by cases a <;> simp at h0' ⊢
        have hb'' : b = false := by cases b <;> simp at h0' ⊢
        have hc : c = false := by cases c <;> simp at h0' ⊢
        have hd : d = false := by cases d <;> simp at h0' ⊢
        exact bool15_not_fff (by simpa [ha, hb'', hc, hd] using hmem)
    rw [if_pos (List.all_eq_true.mp hsp_wt)] at hstep
    rw [three_mul_negLineCountV_span4 S hS hb', three_mul_negLineCountV_polar S hS hb']
    have hpol_eq : ((allQ4.filter fun x => x != q4Zero && !q4Symp v1 x && !q4Symp v2 x).filter fun x => !q4Symp e2 x).filter (fun x => !q4Symp f2' x) =
        allQ4.filter (fun x => x != q4Zero && !q4Symp v1 x && !q4Symp v2 x && !q4Symp e2 x && !q4Symp f2' x) :=
      list_filter3 allQ4 _ _ _
    rw [← hpol_eq]; exact hstep
  have hne : q4Code f2 ≠ q4Code (q4Add e2 f2) := by
    intro h
    have h1 := q4Code_inj h
    have h2 : q4Add e2 (q4Add e2 f2) = q4Add e2 f2 := congrArg (q4Add e2) h1.symm
    rw [q4Add_inv] at h2
    have h3 : q4Symp e2 f2 = true := by simp only [isSympBasisQ4, Bool.and_eq_true] at hb; exact hb.1.1.1.1.2
    have he2_ne : e2 ≠ q4Zero := (q4Symp_ne_zero h3).1
    have h4 : q4Add f2 f2 = q4Add f2 (q4Add e2 f2) := congrArg (q4Add f2) h2
    have hff : q4Add f2 f2 = q4Zero := by
      rw [← vToQ4_q4ToV (q4Add f2 f2), q4ToV_add, show q4ToV f2 + q4ToV f2 = 0 from by
        funext j; apply Prod.ext <;> exact zmod2_add_self _, ← q4ToV_zero, vToQ4_q4ToV]
    have hf2e : q4Add f2 (q4Add e2 f2) = e2 := by
      rw [← vToQ4_q4ToV (q4Add f2 (q4Add e2 f2)), q4ToV_add, q4ToV_add, add_comm (q4ToV e2), V4_add_self_cancel, vToQ4_q4ToV]
    rw [hff, hf2e] at h4; exact he2_ne h4.symm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hrun f2 hb hlt hmin
  · rw [← swap_f2_span4 v1 v2 e2 f2]
    have hmin' : ∀ u ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV (q4Add e2 f2)), u ≠ 0 → wtV (q4ToV v1) ≤ wtV u := by
      rw [swap_f2_span4]; exact hmin
    exact hrun (q4Add e2 f2) (swap_f2_basis hb) (by rwa [q4Add_inv]) hmin'

lemma from_e2Table (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) {v1 v2 : Q4} {w : Nat} {reps : List Q4} {tbl : List (Q4 × G4)}
    (hw : q4Wt v1 = w) (htbl : checkE2Table v1 v2 w reps tbl = true)
    (hchk : checkOrbitFast v1 v2 w reps = true)
    {e2 f2 : Q4} (hb : isSympBasisQ4 v1 v2 e2 f2 = true)
    (hmin : ∀ u ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2), u ≠ 0 → wtV (q4ToV v1) ≤ wtV u) :
    inPair3 (3 * negLineCountV S (fun v => v ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2)))
      (3 * negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2)))) = true := by
  simp only [checkE2Table, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at htbl
  rcases htbl with ⟨hmap, hall⟩
  have hb_props := hb
  simp only [isSympBasisQ4, Bool.and_eq_true, Bool.not_eq_true'] at hb_props
  have hmem_sp : ∀ x : Q4, x ∈ spanList v1 v2 e2 f2 → q4Wt v1 ≤ q4Wt x := by
    intro x hx
    rcases isSympBasis_props hb with ⟨h1, h2, h3, h4, h5, h6⟩
    have hli := sympBasis_linIndep h1 h2 h3 h4 h5 h6
    dsimp only [spanList] at hx; rw [spanList_eq, List.mem_map] at hx
    rcases hx with ⟨⟨a, b, c, d⟩, hmem, rfl⟩
    apply minWt_q4Wt_mem hmin
    · rw [combQ4_toV]; exact (sympBasis_span_mem h1 h2 h3 h4 h5 h6 _).mpr ⟨_, _, _, _, rfl⟩
    · intro h0
      have hv : q4ToV (combQ4 v1 v2 e2 f2 a b c d) = 0 := by rw [h0, q4ToV_zero]
      rw [combQ4_toV] at hv
      have h0' := hli (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) (if d then 1 else 0) hv
      have ha : a = false := by cases a <;> simp at h0' ⊢
      have hb'' : b = false := by cases b <;> simp at h0' ⊢
      have hc : c = false := by cases c <;> simp at h0' ⊢
      have hd : d = false := by cases d <;> simp at h0' ⊢
      exact bool15_not_fff (by simpa [ha, hb'', hc, hd] using hmem)
  have he2_mem : e2 ∈ tbl.map Prod.fst := by
    rw [hmap]
    simp only [List.mem_filter, allQ4_complete, true_and, Bool.and_eq_true, bne_iff_ne,
      Bool.not_eq_true', decide_eq_true_eq, ← hw]
    refine ⟨⟨⟨⟨⟨⟨(q4Symp_ne_zero hb_props.1.1.1.1.2).1, hb_props.1.1.1.2⟩, hb_props.1.2⟩,
      hmem_sp e2 (by simp [spanList])⟩,
      hmem_sp (q4Add v1 e2) (by simp [spanList])⟩,
      hmem_sp (q4Add v2 e2) (by simp [spanList])⟩,
      hmem_sp (q4Add (q4Add v1 v2) e2) (by simp [spanList])⟩
  rcases List.mem_map.mp he2_mem with ⟨⟨x, g⟩, hmem_tbl, rfl⟩
  have hg := hall (x, g) hmem_tbl
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hg
  rcases hg with ⟨⟨hg1, hg2 | hg2⟩, hge2⟩
  · have hsig := negLineCountV_applyG_basis S hS g v1 v2 x f2
    rw [← hsig.1, ← hsig.2]
    have hb' := applyG_sympBasis (g := g) hb
    have hmin' := minWt_applyG (g := g) hmin
    rw [hg1, hg2] at hb' hmin' ⊢
    exact from_checkOrbit S hS hw hchk hge2 hb' hmin'
  · have hsig := negLineCountV_applyG_basis S hS g v1 v2 x f2
    rw [← hsig.1, ← hsig.2]
    have hb' := applyG_sympBasis (g := g) hb
    have hmin' := minWt_applyG (g := g) hmin
    rw [hg1, hg2] at hb' hmin' ⊢
    rw [← swap_f1_span4 v1 (q4Add v1 v2) (applyG g x) (applyG g f2), q4Add_inv]
    have hb'' := swap_f1_basis hb'; rw [q4Add_inv] at hb''
    have hmin'' : ∀ u ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV (applyG g x)) (q4ToV (applyG g f2)),
        u ≠ 0 → wtV (q4ToV v1) ≤ wtV u := by
      have hs := swap_f1_span4 v1 (q4Add v1 v2) (applyG g x) (applyG g f2)
      rw [q4Add_inv] at hs; rw [hs]; exact hmin'
    exact from_checkOrbit S hS hw hchk hge2 hb'' hmin''

lemma from_v2Table (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) {v1 : Q4} {w : Nat} {reps : List Q4} {tbl : List (Q4 × G4)}
    (hw : q4Wt v1 = w) (htbl : checkV2Table v1 w reps tbl = true)
    (hreps : ∀ v2 ∈ reps, ∀ e2 f2 : Q4, isSympBasisQ4 v1 v2 e2 f2 = true →
      (∀ u ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2), u ≠ 0 → wtV (q4ToV v1) ≤ wtV u) →
      inPair3 (3 * negLineCountV S (fun v => v ∈ span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2)))
        (3 * negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV v1) (q4ToV v2) (q4ToV e2) (q4ToV f2)))) = true)
    {f1 e2 f2 : Q4} (hb : isSympBasisQ4 v1 f1 e2 f2 = true)
    (hmin : ∀ u ∈ span4 (q4ToV v1) (q4ToV f1) (q4ToV e2) (q4ToV f2), u ≠ 0 → wtV (q4ToV v1) ≤ wtV u) :
    inPair3 (3 * negLineCountV S (fun v => v ∈ span4 (q4ToV v1) (q4ToV f1) (q4ToV e2) (q4ToV f2)))
      (3 * negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV v1) (q4ToV f1) (q4ToV e2) (q4ToV f2)))) = true := by
  simp only [checkV2Table, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at htbl
  rcases htbl with ⟨hmap, hall⟩
  have hb_props := hb
  simp only [isSympBasisQ4, Bool.and_eq_true] at hb_props
  have hf1_ne : f1 ≠ q4Zero := (q4Symp_ne_zero hb_props.1.1.1.1.1).2
  have hv1f1_ne : q4Add v1 f1 ≠ q4Zero := by
    intro h0
    have h1 := congrArg (q4Symp v1) h0
    rw [q4Symp_add_right, q4Symp_self, Bool.false_xor] at h1
    have hs0 : q4Symp v1 q4Zero = false := by
      rw [Bool.eq_false_iff]; intro ht; exact (q4Symp_ne_zero ht).2 rfl
    rw [hs0] at h1; rw [h1] at hb_props; exact Bool.false_ne_true hb_props.1.1.1.1.1
  have hf1_mem : f1 ∈ tbl.map Prod.fst := by
    rw [hmap]
    simp only [List.mem_filter, allQ4_complete, true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ← hw]
    refine ⟨⟨⟨hf1_ne, hb_props.1.1.1.1.1⟩, ?_⟩, ?_⟩
    · exact minWt_q4Wt_mem hmin (Submodule.subset_span (by simp)) hf1_ne
    · refine minWt_q4Wt_mem hmin ?_ hv1f1_ne
      rw [q4ToV_add]; exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  rcases List.mem_map.mp hf1_mem with ⟨⟨x, g⟩, hmem_tbl, rfl⟩
  have hg := hall (x, g) hmem_tbl
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hg
  rcases hg with ⟨hg1, hgx | hgx⟩
  · have hsig := negLineCountV_applyG_basis S hS g v1 x e2 f2
    rw [← hsig.1, ← hsig.2]
    have hb' := applyG_sympBasis (g := g) hb
    have hmin' := minWt_applyG (g := g) hmin
    rw [hg1] at hb' hmin' ⊢
    exact hreps (applyG g x) hgx (applyG g e2) (applyG g f2) hb' hmin'
  · have hsig := negLineCountV_applyG_basis S hS g v1 x e2 f2
    rw [← hsig.1, ← hsig.2]
    have hb' := applyG_sympBasis (g := g) hb
    have hmin' := minWt_applyG (g := g) hmin
    rw [hg1] at hb' hmin' ⊢
    rw [← swap_f1_span4 v1 (applyG g x) (applyG g e2) (applyG g f2)]
    have hmin'' : ∀ u ∈ span4 (q4ToV v1) (q4ToV (q4Add v1 (applyG g x))) (q4ToV (applyG g e2)) (q4ToV (applyG g f2)),
        u ≠ 0 → wtV (q4ToV v1) ≤ wtV u := by
      rw [swap_f1_span4]; exact hmin'
    exact hreps (q4Add v1 (applyG g x)) hgx (applyG g e2) (applyG g f2) (swap_f1_basis hb') hmin''

lemma all_sympBasis_inPair3 (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) {e1 f1 e2 f2 : Q4} (hb : isSympBasisQ4 e1 f1 e2 f2 = true)
    (hmin : ∀ u ∈ span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2), u ≠ 0 → wtV (q4ToV e1) ≤ wtV u) :
    inPair3 (3 * negLineCountV S (fun v => v ∈ span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)))
      (3 * negLineCountV S (fun v => v ∈ polarSub (span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)))) = true := by
  have he1_ne : e1 ≠ q4Zero := by
    simp only [isSympBasisQ4, Bool.and_eq_true] at hb
    exact (q4Symp_ne_zero hb.1.1.1.1.1).1
  let g := normV1 e1
  have hsig := negLineCountV_applyG_basis S hS g e1 f1 e2 f2
  rw [← hsig.1, ← hsig.2]
  have hb' := applyG_sympBasis (g := g) hb
  have hmin' := minWt_applyG (g := g) hmin
  have hv1 : applyG g e1 ∈ v1Reps := by
    rcases e1 with ⟨a, b, c, d⟩
    exact List.contains_iff_mem.mp (hNormV1 a b c d he1_ne)
  simp only [v1Reps, List.mem_cons, List.not_mem_nil, or_false] at hv1
  rcases hv1 with h | h | h | h <;> rw [h] at hb' hmin' ⊢
  · refine from_v2Table S hS rfl hCheckV2_0 ?_ hb' hmin'
    intro v2 hv2 e2' f2' hb2 hmin2
    simp only [v2Reps_0, List.mem_cons, List.not_mem_nil, or_false] at hv2
    rcases hv2 with rfl | rfl | rfl | rfl
    · exact from_e2Table S hS rfl hCheckE2_0 hCheckOrb_0 hb2 hmin2
    · exact from_e2Table S hS rfl hCheckE2_1 hCheckOrb_1 hb2 hmin2
    · exact from_e2Table S hS rfl hCheckE2_2 hCheckOrb_2 hb2 hmin2
    · exact from_e2Table S hS rfl hCheckE2_3 hCheckOrb_3 hb2 hmin2
  · refine from_v2Table S hS rfl hCheckV2_1 ?_ hb' hmin'
    intro v2 hv2 e2' f2' hb2 hmin2
    simp only [v2Reps_1, List.mem_cons, List.not_mem_nil, or_false] at hv2
    rcases hv2 with rfl | rfl
    · exact from_e2Table S hS rfl hCheckE2_4 hCheckOrb_4 hb2 hmin2
    · exact from_e2Table S hS rfl hCheckE2_5 hCheckOrb_5 hb2 hmin2
  · refine from_v2Table S hS rfl hCheckV2_2 ?_ hb' hmin'
    intro v2 hv2 e2' f2' hb2 hmin2
    simp only [v2Reps_2, List.mem_cons, List.not_mem_nil, or_false] at hv2
    rcases hv2 with rfl | rfl | rfl | rfl | rfl
    · exact from_e2Table S hS rfl hCheckE2_6 hCheckOrb_6 hb2 hmin2
    · exact from_e2Table S hS rfl hCheckE2_7 hCheckOrb_7 hb2 hmin2
    · exact from_e2Table S hS rfl hCheckE2_8 hCheckOrb_8 hb2 hmin2
    · exact from_e2Table S hS rfl hCheckE2_9 hCheckOrb_9 hb2 hmin2
    · exact from_e2Table S hS rfl hCheckE2_10 hCheckOrb_10 hb2 hmin2
  · exfalso
    have hb_props := hb'
    simp only [isSympBasisQ4, Bool.and_eq_true] at hb_props
    have hf1_ne : applyG g f1 ≠ q4Zero := (q4Symp_ne_zero hb_props.1.1.1.1.1).2
    have hvf_ne : q4Add (Q2.X, Q2.X, Q2.X, Q2.X) (applyG g f1) ≠ q4Zero := by
      intro h0
      have h1 := congrArg (q4Symp (Q2.X, Q2.X, Q2.X, Q2.X)) h0
      rw [q4Symp_add_right, q4Symp_self, Bool.false_xor] at h1
      have hs0 : q4Symp (Q2.X, Q2.X, Q2.X, Q2.X) q4Zero = false := by decide
      rw [hs0] at h1; rw [h1] at hb_props; exact Bool.false_ne_true hb_props.1.1.1.1.1
    have hmem : applyG g f1 ∈ allQ4.filter (fun x => x != q4Zero && q4Symp (Q2.X, Q2.X, Q2.X, Q2.X) x &&
        decide (4 ≤ q4Wt x) && decide (4 ≤ q4Wt (q4Add (Q2.X, Q2.X, Q2.X, Q2.X) x))) := by
      simp only [List.mem_filter, allQ4_complete, true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      refine ⟨⟨⟨hf1_ne, hb_props.1.1.1.1.1⟩, ?_⟩, ?_⟩
      · exact minWt_q4Wt_mem hmin' (Submodule.subset_span (by simp)) hf1_ne
      · refine minWt_q4Wt_mem hmin' ?_ hvf_ne
        rw [q4ToV_add]; exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    rw [hWt4None] at hmem; exact List.not_mem_nil hmem

lemma polarSub_iff_inPolar (U : Submodule (ZMod 2) V4) :
    (fun v => v ∈ polarSub U) = (fun v => ∀ u ∈ U, sympV v u = 0) := by
  funext v; apply propext
  simp only [polarSub, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · intro h u hu; rw [sympV_comm]; exact h u hu
  · intro h u hu; rw [sympV_comm]; exact h u hu

lemma from_witness (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) {e1 f1 e2 f2 : Q4} {c1 c2 m n : ℕ}
    (hw : checkWitness e1 f1 e2 f2 c1 c2 = true) (hmin : min c1 c2 = m) (hmax : max c1 c2 = n) :
    ∃ U : Submodule (ZMod 2) V4,
      isDoilyV U ∧
        min (negLineCountV S fun v => v ∈ U) (negLineCountV S fun v => ∀ u ∈ U, sympV v u = 0) = m ∧
        max (negLineCountV S fun v => v ∈ U) (negLineCountV S fun v => ∀ u ∈ U, sympV v u = 0) = n := by
  simp only [checkWitness, Bool.and_eq_true, beq_iff_eq] at hw
  rcases hw with ⟨⟨hb, hc1⟩, hc2⟩
  rcases isSympBasis_props hb with ⟨h1, h2, h3, h4, h5, h6⟩
  have hdp := sympBasis_doily_and_polar h1 h2 h3 h4 h5 h6
  let U := span4 (q4ToV e1) (q4ToV f1) (q4ToV e2) (q4ToV f2)
  have h1' : negLineCountV S (fun v => v ∈ U) = c1 := by
    dsimp only [U]; have := three_mul_negLineCountV_span4 S hS hb; rw [hc1] at this; omega
  have h2' : negLineCountV S (fun v => ∀ u ∈ U, sympV v u = 0) = c2 := by
    rw [← polarSub_iff_inPolar]; dsimp only [U]
    have := three_mul_negLineCountV_polar S hS hb; rw [hc2] at this; omega
  exact ⟨U, hdp.1, by rw [h1', h2', hmin], by rw [h1', h2', hmax]⟩

lemma negLineCountV_bridge (inst : Fintype (V4 × V4)) (P : V4 → Prop)
    (d1 : DecidablePred (fun p : V4 × V4 => P p.1 ∧ P p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
      (∑ j : Fin 4, ((p.1 j).1 * (p.2 j).2 + (p.1 j).2 * (p.2 j).1)) = 0 ∧
      (∑ j : Fin 4, ((((p.1 j).1.val * (p.1 j).2.val : ℕ) : ZMod 4) +
        (((p.2 j).1.val * (p.2 j).2.val : ℕ) : ZMod 4) -
        ((((p.1 j + p.2 j).1.val * (p.1 j + p.2 j).2.val : ℕ) : ZMod 4)) +
        2 * (((p.1 j).2.val * (p.2 j).1.val : ℕ) : ZMod 4))) = 2))
    (d2 : DecidableEq (Finset V4)) (d3 : DecidableEq V4) :
    (@Finset.image (V4 × V4) (Finset V4) d2
      (fun p => @insert V4 (Finset V4) (@Finset.instInsert V4 d3) p.1 (@insert V4 (Finset V4) (@Finset.instInsert V4 d3) p.2 {p.1 + p.2}))
      (@Finset.filter (V4 × V4) _ d1 (@Finset.univ (V4 × V4) inst))).card =
    negLineCountV (@Finset.univ (V4 × V4) inst) P := by
  unfold negLineCountV negRepsV tripleV sympV localExpSumV
  have hd1 : d1 = fun _ => Classical.propDecidable _ := Subsingleton.elim _ _
  have hd2 : d2 = Classical.decEq (Finset V4) := Subsingleton.elim _ _
  have hd3 : d3 = Classical.decEq V4 := Subsingleton.elim _ _
  subst hd1; subst hd2; subst hd3; rfl

lemma main_iff (S : Finset (V4 × V4)) (hS : ∀ p, p ∈ S) (m n : ℕ) :
    (∃ U : Submodule (ZMod 2) V4,
      isDoilyV U ∧
        min (negLineCountV S fun v => v ∈ U) (negLineCountV S fun v => ∀ u ∈ U, sympV v u = 0) = m ∧
        max (negLineCountV S fun v => v ∈ U) (negLineCountV S fun v => ∀ u ∈ U, sympV v u = 0) = n) ↔
      (m, n) ∈ possiblePairsV := by
  constructor
  · rintro ⟨U, hU, rfl, rfl⟩
    obtain ⟨e1, f1, e2, f2, hb, hmin, rfl⟩ := doily_exists_sympBasis_minWt hU
    rw [← polarSub_iff_inPolar]
    exact inPair3_sound (all_sympBasis_inPair3 S hS hb hmin)
  · intro h
    simp only [possiblePairsV, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                  ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact from_witness S hS hWit_0 rfl rfl
    · exact from_witness S hS hWit_1 rfl rfl
    · exact from_witness S hS hWit_2 rfl rfl
    · exact from_witness S hS hWit_3 rfl rfl
    · exact from_witness S hS hWit_4 rfl rfl
    · exact from_witness S hS hWit_5 rfl rfl
    · exact from_witness S hS hWit_6 rfl rfl
    · exact from_witness S hS hWit_7 rfl rfl
    · exact from_witness S hS hWit_8 rfl rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro m n
  refine Iff.trans ?_ (main_iff _ (fun p => Finset.mem_univ p) m n)
  refine exists_congr fun U => and_congr_right fun _ => ?_
  rw [negLineCountV_bridge _ (fun v => v ∈ U), negLineCountV_bridge _ (fun v => ∀ u ∈ U, (∑ j : Fin 4, ((v j).1 * (u j).2 + (v j).2 * (u j).1)) = 0)]
  rfl
