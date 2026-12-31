module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

section construction

variable {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- The pullback `f^*L` of a module sheaf along a morphism of Deligne-Mumford stacks: the module
pullback of the induced étale ringed-topos morphism, with the structure sheaves compared. -/
@[blueprint "HodgeAtoms.Stack.rationalSectionPullbackTarget"]
abbrev rationalSectionPullbackTarget :
    SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor) :=
  (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj
    ((CategoryTheory.Sheaf.modulePullback
      (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism φ hY hX)).obj
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L))








end construction

end HodgeAtoms.Stack
