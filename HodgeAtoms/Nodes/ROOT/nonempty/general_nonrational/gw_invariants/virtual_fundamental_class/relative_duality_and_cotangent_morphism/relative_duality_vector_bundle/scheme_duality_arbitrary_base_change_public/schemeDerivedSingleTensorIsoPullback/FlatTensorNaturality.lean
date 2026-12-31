module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso.api

public section

open CategoryTheory AlgebraicGeometry
open MonoidalCategory

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

set_option synthInstance.maxSize 512 in
/-- Naturality of the localization tensorator restricted to flat-term K-flat
complexes, phrased for the scheme-level flat tensor comparison. -/
theorem schemeDerivedFlatTensorIso_naturality (X : Scheme.{0})
    {K M K' M' : CochainComplex X.Modules ℤ}
    (f : K ⟶ K') (g : M ⟶ M')
    (hK : K.IsKFlat ∧ ∀ i, _root_.Flat X.sheaf (K.X i))
    (hM : M.IsKFlat ∧ ∀ i, _root_.Flat X.sheaf (M.X i))
    (hK' : K'.IsKFlat ∧ ∀ i, _root_.Flat X.sheaf (K'.X i))
    (hM' : M'.IsKFlat ∧ ∀ i, _root_.Flat X.sheaf (M'.X i)) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    (DerivedCategory.Q.map f ⊗ₘ DerivedCategory.Q.map g) ≫
        (schemeDerivedFlatTensorIso X K' M' hK' hM').hom =
      (schemeDerivedFlatTensorIso X K M hK hM).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom f g) := by
  exact ringedSiteDerivedFlatTensorIso_naturality X.sheaf f g hK hM hK' hM'

end HodgeAtoms
