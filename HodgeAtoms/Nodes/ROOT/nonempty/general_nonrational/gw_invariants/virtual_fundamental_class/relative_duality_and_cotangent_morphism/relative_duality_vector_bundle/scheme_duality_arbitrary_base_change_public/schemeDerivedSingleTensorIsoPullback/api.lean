module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedSingleTensorIso

public section

open CategoryTheory AlgebraicGeometry
open MonoidalCategory

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

set_option synthInstance.maxSize 512 in
/-- The defining factorization of the single-complex tensor comparison into the
flat localization's tensorator and the cochain-level single-row comparison. -/
theorem schemeDerivedSingleTensorIso_hom_eq (X : Scheme.{0}) (M N : X.Modules) (n : ℤ)
    (hM : _root_.Flat X.sheaf M) (hN : _root_.Flat X.sheaf N) :
    letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
    (schemeDerivedSingleTensorIso X M N n hM hN).hom =
      (schemeDerivedFlatTensorIso X
          ((CochainComplex.singleFunctor X.Modules 0).obj M)
          ((CochainComplex.singleFunctor X.Modules n).obj N)
          (schemeSingleIsFlatKFlat X M 0 hM)
          (schemeSingleIsFlatKFlat X N n hN)).hom ≫
        DerivedCategory.Q.map
          ((((curriedTensor X.Modules).mapBifunctorSingleRowZeroNatIso M).app
              ((CochainComplex.singleFunctor X.Modules n).obj N)) ≪≫
            ((HomologicalComplex.singleMapHomologicalComplex (tensorLeft M)
              (ComplexShape.up ℤ) n).app N)).hom := by
  unfold schemeDerivedSingleTensorIso
  rfl

end HodgeAtoms
