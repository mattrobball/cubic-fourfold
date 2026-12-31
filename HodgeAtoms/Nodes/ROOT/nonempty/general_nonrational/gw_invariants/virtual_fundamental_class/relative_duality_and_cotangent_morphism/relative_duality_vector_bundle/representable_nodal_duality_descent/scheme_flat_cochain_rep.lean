module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- Represent a native derived object by a K-flat complex with flat terms. -/
@[blueprint "scheme_flat_cochain_rep"]
theorem exists_schemeFlatCochain_rep (T : Scheme.{0}) (W : DerivedCategory.{1} T.Modules) :
    ∃ K : (SchemeFlatCochain.sourceData T.sheaf).flatKFlat.FullSubcategory,
      Nonempty (DerivedCategory.Q.obj K.obj ≅ W) := by
  let L := SchemeFlatCochain.localizationData T.sheaf
  letI := L.isLocalization
  letI := Localization.essSurj L.functor L.weakEquivalences
  exact ⟨L.functor.objPreimage W, ⟨((DerivedCategory.quotientCompQhIso T.Modules).app
    (L.functor.objPreimage W).obj).symm ≪≫ L.functor.objObjPreimageIso W⟩⟩

end HodgeAtoms
