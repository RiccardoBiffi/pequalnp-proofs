import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3844

def point (n : Nat) (i : Fin 6) : Bool := n.testBit i.val

def relation : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def inHull (k : Nat) (R : Finset (Fin 6 → Bool)) (x : Fin 6 → Bool) : Prop :=
  ∃ c : (Fin 6 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧
    ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 6 → Bool)) : Finset (Fin 6 → Bool) :=
  @Finset.filter (Fin 6 → Bool) (fun x => inHull k R x)
    (fun x => Classical.propDecidable (inHull k R x)) Finset.univ

def weights (p : Fin 6 → Bool) : ZMod 3 :=
  if p = point 0 then 2 else if p = point 1 ∨ p = point 2 then 1 else 0

lemma point_three_in_hull : inHull 3 relation (point 3) := by
  refine ⟨weights, ?_, ?_⟩ <;> decide +kernel

lemma point_three_outside : point 3 ∉ relation := by decide +kernel

lemma different : hull 3 relation ≠ relation := by
  classical
  intro same
  have hx : point 3 ∈ hull 3 relation :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, point_three_in_hull⟩
  rw [same] at hx
  exact point_three_outside hx

end PEqualNP.Outside.L_lib_3844

theorem PEqualNP.Outside.L_lib_3844 :
    ¬ (
      let rel : Finset (Fin 6 → Bool) :=
        Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 20, 22, 23, 40, 41, 43, 53, 54, 55, 57, 58, 59, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
      let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
      let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
        ∃ c : (Fin 6 → Bool) → ZMod k,
          (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
      let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
        @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
          Finset.univ
      hull 3 rel = rel) := by
  exact PEqualNP.Outside.L_lib_3844.different
