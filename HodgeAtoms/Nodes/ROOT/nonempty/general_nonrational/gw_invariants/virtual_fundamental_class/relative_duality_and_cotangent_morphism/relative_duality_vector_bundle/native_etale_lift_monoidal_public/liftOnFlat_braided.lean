module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly
public import TauCeti.Algebra.Homology.Monoidal.Braiding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiDerivedLift_tensorator_braided

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.NativeZariskiLiftAssembly

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory
attribute [local instance] TauCeti.SheafOfModules.symmetricCategory

set_option synthInstance.maxSize 512

/-- The flat-term K-flat cochain lift `liftOnFlat T` is braided for the Koszul symmetric
structures on cochain complexes. -/
@[instance_reducible]
def liftOnFlat_braided (T : Scheme.{0}) :
    let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
    let Mz := SheafOfModules.{1} (ringCatSheaf R)
    letI : MonoidalCategory (CochainComplex T.Modules ℤ) :=
      (SchemeFlatCochain.sourceData T.sheaf).monoidal
    letI : SymmetricCategory (CochainComplex T.Modules ℤ) :=
      TauCeti.koszulSymmetricCategory T.Modules
    letI : MonoidalCategory (CochainComplex Mz ℤ) :=
      (SchemeFlatCochain.sourceData R).monoidal
    letI : SymmetricCategory (CochainComplex Mz ℤ) :=
      TauCeti.koszulSymmetricCategory Mz
    letI : (FlatKFlat T).IsMonoidal := flat_kflat_monoidal_closure T.sheaf
    letI : (FlatKFlatZ T).IsMonoidal := flat_kflat_monoidal_closure R
    (liftOnFlat T).Braided :=
  let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
  let Mz := SheafOfModules.{1} (ringCatSheaf R)
  letI : MonoidalCategory (CochainComplex T.Modules ℤ) :=
    (SchemeFlatCochain.sourceData T.sheaf).monoidal
  letI : SymmetricCategory (CochainComplex T.Modules ℤ) :=
    TauCeti.koszulSymmetricCategory T.Modules
  letI : MonoidalCategory (CochainComplex Mz ℤ) :=
    (SchemeFlatCochain.sourceData R).monoidal
  letI : SymmetricCategory (CochainComplex Mz ℤ) :=
    TauCeti.koszulSymmetricCategory Mz
  letI : (FlatKFlat T).IsMonoidal := flat_kflat_monoidal_closure T.sheaf
  letI : (FlatKFlatZ T).IsMonoidal := flat_kflat_monoidal_closure R
  { toMonoidal := liftOnFlat_monoidal T
    braided := fun U V => by
      apply InducedCategory.hom_ext
      simp only [ObjectProperty.FullSubcategory.comp_hom, liftOnFlat_monoidal_μ_hom]
      exact nativeZariskiDerivedLift_tensorator_braided T U.obj V.obj
        (liftTensorator T U.obj V.obj) (liftTensorator T V.obj U.obj)
        (liftTensorator_summand T U.obj V.obj) (liftTensorator_summand T V.obj U.obj) }

end HodgeAtoms.NativeZariskiLiftAssembly
