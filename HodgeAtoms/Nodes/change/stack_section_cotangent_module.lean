module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

namespace HodgeAtoms.Stack

/-- Pull back the relative differential sheaf of `p` along `σ` on the small étale sites. -/
@[blueprint "stack_section_cotangent_module"]
def stackSectionCotangentModule {S C : StackInGroupoids.{u}}
    (hS : IsDeligneMumford S) (hC : IsDeligneMumford C)
    (p : StackInGroupoids.Hom C S) (σ : StackInGroupoids.Hom S C) :
    SheafOfModules (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)) :=
  let pEt := inducedEtaleRingedToposMorphism p hS hC
  let σEt := inducedEtaleRingedToposMorphism σ hC hS
  (Sheaf.modulePullback _ _ σEt).obj (sheafDifferentialPair pEt.structureMap).1

end HodgeAtoms.Stack
