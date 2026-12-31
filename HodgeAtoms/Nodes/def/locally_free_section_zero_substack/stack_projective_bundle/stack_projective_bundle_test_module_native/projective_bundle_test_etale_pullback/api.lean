module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

/-!
Characterizing API for the two definitions of `projective_bundle_test_etale_pullback`, whose
bodies are not exposed: the ordinary étale pullback is the module pullback along the induced
étale ringed-topos morphism of the scalar-transported module, and the large test module is the
Zariski restriction, along the identity chart, of its scalar-transported étale pullback. Both
are stated as isomorphisms (not as equalities), so users transport structure along them.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))

/-- The ordinary small étale pullback to a test scheme is the module pullback, along the induced
étale ringed-topos morphism, of `F` with scalars transported by the structure-sheaf comparison. -/
def projectiveBundleTestEtalePullbackIso {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y) :
    projectiveBundleTestEtalePullback hY F x ≅
      (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism x hY
        (private_decl% (schemeStack_isDeligneMumford T)))).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj F) :=
  Iso.refl _

end HodgeAtoms.Stack
