module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.sheaf_of_local_lifts

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The sheaf of local lifts of an over-base morphism to a scheme across a nilpotent
closed immersion of algebraic spaces, on the site of scheme charts. -/
@[blueprint "algebraic_space_local_lift_sheaf"]
def algebraicSpaceLocalLiftSheaf
    {B : AlgSpace.{u}} {X₀ X₁ : Over B} {Y : Scheme.{u}}
    (p : AlgSpace.ofScheme.obj Y ⟶ B) (f : X₀ ⟶ Over.mk p) (j : X₀ ⟶ X₁)
    (hj : MorphismProperty.presheaf
      (fun _ _ a => IsClosedImmersion a ∧ IsNilpotent (Scheme.Hom.ker a)) j.left.hom) :
    Sheaf (schemeObjectSite (ofAlgSpace X₀.left).toSchPseudofunctor) (Type (u + 1)) :=
  ⟨_, (isSheaf_iff_isSheaf_of_type _ _).2 (HodgeAtoms.sheaf_of_local_lifts p f j hj).1⟩

end HodgeAtoms.Stack
