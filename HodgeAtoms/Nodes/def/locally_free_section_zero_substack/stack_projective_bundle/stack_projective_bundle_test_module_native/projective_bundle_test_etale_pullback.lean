module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

/-!
The ordinary small étale pullback of a module to a test scheme.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- Ordinary small étale module pullback to a test scheme, with the scalars transported
to the commutative lift of the structure sheaf. -/
def projectiveBundleTestEtalePullback {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) :
    SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) :=
  (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism x hY
    (private_decl% (schemeStack_isDeligneMumford T)))).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F)

end HodgeAtoms.Stack
