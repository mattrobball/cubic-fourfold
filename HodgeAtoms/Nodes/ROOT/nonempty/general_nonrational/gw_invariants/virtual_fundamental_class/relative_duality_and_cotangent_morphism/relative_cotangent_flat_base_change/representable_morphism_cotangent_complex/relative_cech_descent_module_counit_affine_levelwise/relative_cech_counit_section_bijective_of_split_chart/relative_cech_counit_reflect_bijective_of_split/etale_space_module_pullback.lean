module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Pullback of modules along a morphism `q : A ⟶ B` of algebraic spaces, between the
small étale sites of `B` and `A`, along the induced étale ringed-topos morphism of the
stack morphism underlying `q`. -/
@[blueprint "etale_space_module_pullback"]
noncomputable def spaceModulePullback {A B : AlgSpace.{u}} (q : A ⟶ B) :
    SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)) ⥤
      SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)) :=
  Sheaf.modulePullback.{u + 1}
    (structureSheafCommRing (ofAlgSpace B).toSchPseudofunctor)
    (structureSheafCommRing (ofAlgSpace A).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (CategoryTheory.Pseudofunctor.ofPresheafMap q.hom)
      (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A))

end HodgeAtoms.Stack
