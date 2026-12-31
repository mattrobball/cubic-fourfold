module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Hironaka.Scheme.BlowUp.Glue.Global

/-!
# Reachability by smooth blowups

`BlowupReach X Y`: the smooth projective complex variety `Y` is reached from `X` by a finite
chain of smooth projective complex varieties, each step an isomorphism over `ℂ` or a blowup (or
inverse blowup) along a closed subscheme smooth over `ℂ` and different from the whole variety.
This is the interface the rational-fourfold induction consumes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Reachability by smooth blowups: the reflexive-transitive closure of the step relation
"`X ≅ Y` over `ℂ`, or `Y ≅ Bl_Z X` over `ℂ`, or `X ≅ Bl_Z Y` over `ℂ`", where `Z` is a closed
subscheme smooth over `ℂ` with `Z ≠ ⊥` (it is not the whole variety; it may be empty or
disconnected). -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_reach"]
def BlowupReach : SmoothProjectiveComplexVariety → SmoothProjectiveComplexVariety → Prop :=
  Relation.ReflTransGen fun X Y =>
    Nonempty (X.over ≅ Y.over) ∨
    (∃ Z : X.over.left.IdealSheafData, Z ≠ ⊥ ∧ Smooth (Z.subschemeι ≫ X.over.hom) ∧
        Nonempty (Over.mk (Z.blowUpπ ≫ X.over.hom) ≅ Y.over)) ∨
    (∃ Z : Y.over.left.IdealSheafData, Z ≠ ⊥ ∧ Smooth (Z.subschemeι ≫ Y.over.hom) ∧
        Nonempty (Over.mk (Z.blowUpπ ≫ Y.over.hom) ≅ X.over))

end HodgeAtoms
