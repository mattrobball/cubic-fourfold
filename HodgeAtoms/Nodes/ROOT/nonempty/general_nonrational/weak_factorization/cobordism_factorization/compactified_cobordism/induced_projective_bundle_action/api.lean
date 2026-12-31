module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- The rank-one-torus specialisation `inducedProjectiveBundleAction` is the general
projective-bundle action morphism `inducedProjectiveBundleActionGeneral`. -/
theorem inducedProjectiveBundleAction_eq_inducedProjectiveBundleActionGeneral
    {R : Type} [CommRing R]
    {X : Scheme} (p : X ⟶ S[R])
    [ModObj G[R] (Over.mk p)] (E : X.Modules)
    (L : HodgeAtoms.CoherentLinearizationGeneral (G := G[R]) p E) :
    inducedProjectiveBundleAction p E L =
      inducedProjectiveBundleActionGeneral p E L := rfl

end HodgeAtoms
