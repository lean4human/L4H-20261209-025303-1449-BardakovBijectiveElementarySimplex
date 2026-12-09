import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fin.Basic

/-- Edges of the simplex, written with their smaller endpoint first. -/
abbrev BardakovSimplex.Edge (d : ℕ) := {e : Fin (d + 1) × Fin (d + 1) // e.1 < e.2}

/-- The edge in slot `i` at vertex `v`, ordering the other endpoints increasingly. -/
def BardakovSimplex.incident {d : ℕ} (v : Fin (d + 1)) (i : Fin d) :
    BardakovSimplex.Edge d :=
  if h : i.val < v.val then
    ⟨(i.castSucc, v), h⟩
  else
    ⟨(v, i.succ), by
      change v.val < i.val + 1
      omega⟩

/-- Act on the edges incident to one vertex and leave the other edges fixed. -/
def BardakovSimplex.act {d : ℕ} {X : Type*}
    (R : (Fin d → X) → Fin d → X) (v : Fin (d + 1))
    (x : BardakovSimplex.Edge d → X) (e : BardakovSimplex.Edge d) : X :=
  let a := e.val.1
  let b := e.val.2
  if v = a then
    R (fun i => x (BardakovSimplex.incident v i)) ⟨b.val - 1, by
      have hab := e.property
      change a.val < b.val at hab
      omega⟩
  else if v = b then
    R (fun i => x (BardakovSimplex.incident v i)) ⟨a.val, by
      have hab := e.property
      change a.val < b.val at hab
      omega⟩
  else
    x e

/-- The two compositions of all vertex actions in opposite orders agree. -/
def BardakovSimplex.IsSolution {d : ℕ} {X : Type*}
    (R : (Fin d → X) → Fin d → X) : Prop :=
  ∀ x : BardakovSimplex.Edge d → X,
    (List.finRange (d + 1)).foldl (fun y v => BardakovSimplex.act R v y) x =
      (List.finRange (d + 1)).foldr (BardakovSimplex.act R) x

/-- An elementary map fixes all slots outside a single designated slot. -/
def BardakovSimplex.IsElementary {n : ℕ} {G : Type*}
    (R : (Fin n → G) → Fin n → G) : Prop :=
  ∃ k : Fin n, ∀ x i, i ≠ k → R x i = x i

/-- A trivial map in Question 10.1 permutes the slots. -/
def BardakovSimplex.IsCoordinatePermutation {n : ℕ} {G : Type*}
    (R : (Fin n → G) → Fin n → G) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ x i, R x i = x (σ i)

/-- The existence criterion for the elementary case of Question 10.1. -/
def wishpool_target_prop : Prop :=
  ∀ (G : Type*) [Group G] (n : ℕ), 2 < n →
    ((∃ R : (Fin n → G) → Fin n → G,
        Function.Bijective R ∧ BardakovSimplex.IsSolution R ∧ BardakovSimplex.IsElementary R ∧
          ¬ BardakovSimplex.IsCoordinatePermutation R) ↔
      ∃ a : G, a ≠ 1)
