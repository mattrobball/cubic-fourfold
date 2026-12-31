module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleStructureSection

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The section attached to a retraction `r` of `δ` is the ringed-topos section of the
composite of the inverse composition comparison, the two-cell comparison and the identity
comparison. -/
theorem dmEtaleStructureSection_eq
    {W D : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (hD : IsDeligneMumford D)
    (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
    (r : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (w : δ ≫ r ≅ 𝟙 W.toSchPseudofunctor) :
    dmEtaleStructureSection hW hD δ r w =
      (structureSheafSectionOfRingedRetraction (inducedEtaleRingedToposMorphism r hW hD)
        (inducedEtaleRingedToposMorphism δ hD hW)
        ((ringedToposIsoSymm (etaleRingedToposCompositionIso r δ hW hD hW)).trans
          ((etaleRingedToposTwoCellIso hW hW w).trans (etaleRingedToposIdentityIso W hW)))).1 := by
  rfl

end HodgeAtoms.Stack
