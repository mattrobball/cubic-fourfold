module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.object

public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms.HilbertGraph

universe u

/-- A quotient object whose equivariant map factors through `m` lifts to the restricted quotient,
compatibly by an equivariant isomorphism of torsors. -/
@[blueprint "quotient_clopen_restriction_lift_object"]
theorem quotientClopenRestrictionLiftObject {S : Scheme.{u}} (G P PB T : Over S)
    [GrpObj G] [ModObj G P] [ModObj G PB] (m : PB ⟶ P) [Mono m] [IsModHom G m]
    (q : QuotientStackObj G P T) (l : q.E ⟶ PB) (hl : l ≫ m = q.eps) :
    ∃ q' : QuotientStackObj G PB T, ∃ u : q'.E ≅ q.E,
      letI := q'.act
      letI := q.act
      (u.hom ≫ q.π = q'.π ∧ q'.eps ≫ m = u.hom ≫ q.eps ∧ IsModHom G u.hom) := by
  letI := q.act
  let q' : QuotientStackObj G PB T :=
    { E := q.E
      π := q.π
      act := q.act
      isTorsor := q.isTorsor
      eps := l
      isEquivariant := by
        refine ⟨?_⟩
        apply (cancel_mono m).1
        have hmMod : IsModHom G m := inferInstance
        calc
          (γ[G, q.E] ≫ l) ≫ m = γ[G, q.E] ≫ q.eps := by
            rw [Category.assoc, hl]
          _ = (G ◁ q.eps) ≫ γ[G, P] := q.isEquivariant.smul_hom
          _ = (G ◁ (l ≫ m)) ≫ γ[G, P] := by rw [hl]
          _ = (G ◁ l) ≫ (G ◁ m) ≫ γ[G, P] := by
            rw [← whiskerLeft_comp_assoc]
          _ = (G ◁ l) ≫ (γ[G, PB] ≫ m) := by
            exact congrArg (fun f => (G ◁ l) ≫ f) hmMod.smul_hom.symm
          _ = ((G ◁ l) ≫ γ[G, PB]) ≫ m := (Category.assoc _ _ _).symm }
  refine ⟨q', Iso.refl q.E, ?_⟩
  letI := q'.act
  letI := q.act
  refine ⟨?_, ?_, ?_⟩
  · simp [q']
  · simpa [q'] using hl
  · change IsModHom G (𝟙 q.E)
    constructor
    simp

end HodgeAtoms.HilbertGraph
