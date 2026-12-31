module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeEtaleCompositeMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeEtaleCompositeMonoidal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiPresheafLiftTensor

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- The defining conjunction of the canonical monoidal predicate. -/
theorem isCanonicalNativeZariskiLiftMonoidal_iff (T : Scheme.{0})
    (m : NativeZariskiLiftMonoidal T) :
    IsCanonicalNativeZariskiLiftMonoidal T m ↔
      (IsCanonicalNativeZariskiLiftUnit T m ∧ IsCanonicalNativeZariskiLiftTensor T m) := by
  unfold IsCanonicalNativeZariskiLiftMonoidal
  exact Iff.rfl

/-- The canonical tensor predicate expanded into its defining formula. -/
theorem isCanonicalNativeZariskiLiftTensor_iff.{u} (T : Scheme.{u})
    (m : NativeZariskiLiftMonoidal T) :
    IsCanonicalNativeZariskiLiftTensor T m ↔
      (letI := zariskiHasDerivedCategory T
       let R := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
       let Mz := SheafOfModules.{u + 1} (ringCatSheaf R)
       let F := nativeZariskiModuleLift T
       let hExact := nativeZariskiModuleLift_exact T
       letI := hExact.1
       letI := hExact.2.1
       letI := hExact.2.2
       let P : CochainComplex T.Modules ℤ ⥤ CochainComplex Mz ℤ :=
         F.mapHomologicalComplex (ComplexShape.up ℤ)
       letI : MonoidalPreadditive T.Modules := TauCeti.SheafOfModules.monoidalPreadditive T.sheaf
       letI : MonoidalPreadditive Mz := TauCeti.SheafOfModules.monoidalPreadditive R
       letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
       letI : MonoidalCategory (DerivedCategory Mz) := derived_monoidal_structure R
       letI : (nativeZariskiDerivedLift T).Monoidal := m
       let isFlatT (K : CochainComplex T.Modules ℤ) : Prop :=
         K.IsKFlat ∧ ∀ i, _root_.Flat.{u} T.sheaf (K.X i)
       let isFlatZ (K : CochainComplex Mz ℤ) : Prop :=
         K.IsKFlat ∧ ∀ i, _root_.Flat.{u + 1} R (K.X i)
       ∃ hFlat : ∀ K, isFlatT K → isFlatZ (P.obj K),
         (∀ (K M : CochainComplex T.Modules ℤ) (hK : isFlatT K) (hM : isFlatT M),
           ∃ μKM : HomologicalComplex.tensorObj (P.obj K) (P.obj M) ⟶
               P.obj (HomologicalComplex.tensorObj K M),
             (∀ (p q n : ℤ) (hpq : p + q = n),
               HomologicalComplex.ιTensorObj (P.obj K) (P.obj M) p q n hpq ≫ μKM.f n =
                 nativeZariskiModuleLiftTensor T (K.X p) (M.X q) ≫
                   F.map (HomologicalComplex.ιTensorObj K M p q n hpq)) ∧
             Functor.LaxMonoidal.μ (nativeZariskiDerivedLift T)
                 (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj M) ≫
               (nativeZariskiDerivedLift T).map (schemeDerivedFlatTensorIso T K M hK hM).hom ≫
               F.mapDerivedCategoryFactors.hom.app (HomologicalComplex.tensorObj K M) =
             (F.mapDerivedCategoryFactors.hom.app K ⊗ₘ F.mapDerivedCategoryFactors.hom.app M) ≫
               (ringedSiteDerivedFlatTensorIso.{u + 1, u + 1} R (P.obj K) (P.obj M)
                 (hFlat K hK) (hFlat M hM)).hom ≫
               DerivedCategory.Q.map μKM) ∧
         (∃ ε₀ : HomologicalComplex.tensorUnit Mz (ComplexShape.up ℤ) ⟶
             P.obj (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)),
           ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ Mz)).inv ≫ ε₀.f 0 =
             (TauCeti.SheafOfModules.sheafificationUnitIso R).inv ≫
               F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T.Modules)).inv) ∧
           Functor.LaxMonoidal.ε (nativeZariskiDerivedLift T) ≫
               (nativeZariskiDerivedLift T).map (schemeDerivedTensorUnitIso T).hom ≫
               F.mapDerivedCategoryFactors.hom.app
                 (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)) =
             (DerivedCategory.quotientCompQhIso Mz).hom.app
                 (HomologicalComplex.tensorUnit Mz (ComplexShape.up ℤ)) ≫
               DerivedCategory.Q.map ε₀)) := by
  unfold IsCanonicalNativeZariskiLiftTensor
  exact Iff.rfl

/-- The canonical unit predicate expanded into its defining formula. -/
theorem isCanonicalNativeZariskiLiftUnit_iff (T : Scheme.{0})
    (m : NativeZariskiLiftMonoidal T) :
    IsCanonicalNativeZariskiLiftUnit T m ↔
      (letI := zariskiHasDerivedCategory T
       letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
       letI : MonoidalCategory (DerivedCategory.{1}
           (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T))) :=
         derived_monoidal_structure (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
       letI : (nativeZariskiDerivedLift T ⋙
           ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).Monoidal :=
         nativeEtaleCompositeMonoidal T m
       let etUnitIso :
           𝟙_ (DerivedCategory.{1}
             (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T))) ≅
             (DerivedCategory.singleFunctor
               (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T)) 0).obj
               (SheafOfModules.unit (ringCatSheaf
                 (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) :=
         (DerivedCategory.quotientCompQhIso
           (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T))).app
           (HomologicalComplex.tensorUnit
             (HodgeAtoms.Stack.DifferentialStackModules (schemeStack T))
             (ComplexShape.up ℤ))
       (nativeZariskiDerivedLift T ⋙
           ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).map
           (schemeDerivedTensorUnitIso T).inv ≫
         Functor.OplaxMonoidal.η _ ≫ etUnitIso.hom =
       nativeEtaleStructureSheaf T) := by
  unfold IsCanonicalNativeZariskiLiftUnit
  exact Iff.rfl

end HodgeAtoms
