module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftAssembly

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open MonoidalCategory HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.NativeZariskiLiftAssembly

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory

set_option synthInstance.maxSize 512

/-- The underlying cochain map of the tensorator of `liftOnFlat T` is `liftTensorator T`. -/
theorem liftOnFlat_monoidal_μ_hom (T : Scheme.{0})
    (U V : (FlatKFlat T).FullSubcategory) :
    letI : MonoidalCategory (CochainComplex T.Modules ℤ) :=
      (SchemeFlatCochain.sourceData T.sheaf).monoidal
    letI : (FlatKFlat T).IsMonoidal := flat_kflat_monoidal_closure T.sheaf
    letI : MonoidalCategory
        (CochainComplex (SheafOfModules.{1}
          (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) ℤ) :=
      (SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{0, 1} T).1).monoidal
    letI : (FlatKFlatZ T).IsMonoidal :=
      flat_kflat_monoidal_closure (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
    (Functor.LaxMonoidal.μ (liftOnFlat T) U V).hom = liftTensorator T U.obj V.obj := by
  letI : MonoidalCategory (CochainComplex T.Modules ℤ) :=
    (SchemeFlatCochain.sourceData T.sheaf).monoidal
  letI : (FlatKFlat T).IsMonoidal := flat_kflat_monoidal_closure T.sheaf
  letI : MonoidalCategory
      (CochainComplex (SheafOfModules.{1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)) ℤ) :=
    (SchemeFlatCochain.sourceData (zariskiLiftedCommRingSheaf.{0, 1} T).1).monoidal
  letI : (FlatKFlatZ T).IsMonoidal :=
    flat_kflat_monoidal_closure (zariskiLiftedCommRingSheaf.{0, 1} T).1
  letI : (liftComplex T).Monoidal := liftComplex_monoidal T
  letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
  have h1 : (Functor.LaxMonoidal.μ (liftOnFlat T) U V).hom =
      Functor.LaxMonoidal.μ ((FlatKFlat T).ι ⋙ liftComplex T) U V := rfl
  rw [h1, Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, CategoryTheory.Functor.map_id,
    Category.comp_id]
  rfl

/-- Unfolding `descendedMonoidal T` to `Localization.Monoidal.functorMonoidalOfComp`. -/
theorem descendedMonoidal_eq_functorMonoidalOfComp (T : Scheme.{0}) :
    letI := zariskiHasDerivedCategory T
    let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory (SheafOfModules.{1} (ringCatSheaf R))) :=
      derived_monoidal_structure R
    letI : MonoidalCategory (CochainComplex T.Modules ℤ) :=
      (SchemeFlatCochain.sourceData T.sheaf).monoidal
    letI : (FlatKFlat T).IsMonoidal := flat_kflat_monoidal_closure T.sheaf
    letI : MonoidalCategory
        (CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) :=
      (SchemeFlatCochain.sourceData R).monoidal
    letI : (FlatKFlatZ T).IsMonoidal := flat_kflat_monoidal_closure R
    letI : (sourceQ T).Monoidal := sourceQ_monoidal T
    letI : (targetQ T).Monoidal := targetQ_monoidal T
    letI : (liftOnFlat T).Monoidal := liftOnFlat_monoidal T
    descendedMonoidal T = Localization.Monoidal.functorMonoidalOfComp (sourceQ T) (sourceW T)
      (nativeZariskiDerivedLift T) (liftOnFlat T ⋙ targetQ T) := by
  rfl

end HodgeAtoms.NativeZariskiLiftAssembly
