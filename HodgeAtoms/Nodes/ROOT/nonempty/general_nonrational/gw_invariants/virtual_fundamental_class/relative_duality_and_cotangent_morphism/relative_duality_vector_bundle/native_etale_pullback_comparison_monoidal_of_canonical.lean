module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.native_zariski_pullback_tensor_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.nativeEtalePullbackComparisonIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_monoidal
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.scheme_flat_cochain_rep

public noncomputable section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
local notation "ringCatSheaf" => TauCeti.SheafOfModules.ringCatSheaf
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
set_option quotPrecheck false in
local notation "LZ[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _ (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
attribute [local instance] schemeDerivedMonoidal
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)

/-- Canonical monoidal structures on the native Zariski derived lifts of `C` and `T` make
the native-to-étale derived pullback comparison monoidal whenever native derived pullback
is strong. -/
@[blueprint "native_etale_pullback_comparison_monoidal_of_canonical"]
theorem nativeEtalePullbackComparison_isMonoidal_of_canonical
    {C T : Scheme.{0}} (g : C ⟶ T)
    (mC : NativeZariskiLiftMonoidal C) (mT : NativeZariskiLiftMonoidal T)
    (hC : IsCanonicalNativeZariskiLiftMonoidal C mC)
    (hT : IsCanonicalNativeZariskiLiftMonoidal T mT)
    (hs : schemeDerivedPullbackIsStrong g) :
    letI := nativeEtaleCompositeMonoidal C mC
    letI := nativeEtaleCompositeMonoidal T mT
    let Z := LZ[g]
    let E := E[schemeStackMap g,DM[T],DM[C]]
    letI : (L(E)).Braided := pullback_symmetric_monoidal _ _ E
    letI : Z.OplaxMonoidal := schemeDerivedPullbackOplax g
    letI : IsIso (Functor.OplaxMonoidal.η Z) := hs.2
    letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ Z A B) := hs.1
    letI : Z.Monoidal := Functor.Monoidal.ofOplaxMonoidal Z
    NatTrans.IsMonoidal (nativeEtaleDerivedPullbackComparison g) := by
  classical
  let Z := LZ[g]
  let E := E[schemeStackMap g,DM[T],DM[C]]
  letI : (L(E)).Braided := pullback_symmetric_monoidal _ _ E
  letI : Z.OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : IsIso (Functor.OplaxMonoidal.η Z) := hs.2
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ Z A B) := hs.1
  letI : Z.Monoidal := Functor.Monoidal.ofOplaxMonoidal Z
  letI := nativeEtaleCompositeMonoidal C mC
  letI := nativeEtaleCompositeMonoidal T mT
  letI : (L(etaleZariskiRingedToposMorphism T)).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (etaleZariskiRingedToposMorphism T)).toMonoidal.toLaxMonoidal
  letI : (L(etaleZariskiRingedToposMorphism C)).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (etaleZariskiRingedToposMorphism C)).toMonoidal.toLaxMonoidal
  letI : (L(zariskiLiftedRingedToposMorphism.{0,1} g)).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _
      (zariskiLiftedRingedToposMorphism.{0,1} g)).toMonoidal.toLaxMonoidal
  letI : (L(E)).LaxMonoidal := (inferInstance : (L(E)).Braided).toMonoidal.toLaxMonoidal
  letI : Z.LaxMonoidal := (inferInstance : Z.Monoidal).toLaxMonoidal
  letI : MonoidalCategory
      (DerivedCategory (SheafOfModules (ringCatSheaf (zariskiLiftedCommRingSheaf T).fst))) :=
    derived_monoidal_structure _
  letI : MonoidalCategory
      (DerivedCategory (SheafOfModules (ringCatSheaf (zariskiLiftedCommRingSheaf C).fst))) :=
    derived_monoidal_structure _
  letI : (L(etaleZariskiRingedToposMorphism T) ⋙ L(E)).LaxMonoidal := Functor.LaxMonoidal.comp _ _
  letI : (L(zariskiLiftedRingedToposMorphism.{0,1} g) ⋙
      L(etaleZariskiRingedToposMorphism C)).LaxMonoidal := Functor.LaxMonoidal.comp _ _
  letI : (nativeZariskiDerivedLift T ⋙
      (L(etaleZariskiRingedToposMorphism T) ⋙ L(E))).LaxMonoidal := Functor.LaxMonoidal.comp _ _
  letI : ((nativeZariskiDerivedLift T ⋙
      L(etaleZariskiRingedToposMorphism T)) ⋙ L(E)).LaxMonoidal := Functor.LaxMonoidal.comp _ _
  letI : (nativeZariskiDerivedLift T ⋙
      (L(zariskiLiftedRingedToposMorphism.{0,1} g) ⋙
        L(etaleZariskiRingedToposMorphism C))).LaxMonoidal := Functor.LaxMonoidal.comp _ _
  letI : ((nativeZariskiDerivedLift T ⋙
      L(zariskiLiftedRingedToposMorphism.{0,1} g)) ⋙
      L(etaleZariskiRingedToposMorphism C)).LaxMonoidal := Functor.LaxMonoidal.comp _ _
  letI : (nativeZariskiDerivedLift T ⋙
      L(zariskiLiftedRingedToposMorphism.{0,1} g)).LaxMonoidal := Functor.LaxMonoidal.comp _ _
  have hχ : NatTrans.IsMonoidal (schemeEtaleZariskiDerivedPullbackComparison g).hom :=
    schemeEtaleZariskiDerivedPullback_monoidal g
  letI := hχ
  have hθ : NatTrans.IsMonoidal (nativeZariskiDerivedPullbackComparison g) := by
    let θ := nativeZariskiDerivedPullbackComparison g
    haveI : IsIso (θ.app (𝟙_ (DerivedCategory T.Modules))) := by
      apply (θ.isIso_app_iff_of_iso (schemeDerivedTensorUnitIso T)).mpr
      exact nativeZariskiDerivedPullbackComparison_single_isIso_of_flat g
        (SheafOfModules.unit T.ringCatSheaf) ⟨inferInstance, inferInstance⟩ 0
    apply NatTrans.IsMonoidal.of_tensor θ
    intro X Y
    obtain ⟨K, ⟨eX⟩⟩ := exists_schemeFlatCochain_rep T X
    obtain ⟨M, ⟨eY⟩⟩ := exists_schemeFlatCochain_rep T Y
    exact Stacks.CategoryTheory.NatTrans.IsMonoidal.tensor_of_iso θ eX eY
      (nativeZariskiDerivedPullbackComparison_tensor_flat g mC mT hC hT hs K M)
  letI := hθ
  letI hα₁ : NatTrans.IsMonoidal (Functor.associator (nativeZariskiDerivedLift T)
      (L(etaleZariskiRingedToposMorphism T)) (L(E))).hom := inferInstance
  letI hWL : NatTrans.IsMonoidal (Functor.whiskerLeft (nativeZariskiDerivedLift T)
      (schemeEtaleZariskiDerivedPullbackComparison g).inv) := inferInstance
  letI hα₂ : NatTrans.IsMonoidal (Functor.associator (nativeZariskiDerivedLift T)
      (L(zariskiLiftedRingedToposMorphism.{0,1} g))
      (L(etaleZariskiRingedToposMorphism C))).inv := inferInstance
  letI hWR : NatTrans.IsMonoidal (Functor.whiskerRight
      (nativeZariskiDerivedPullbackComparison g)
      (L(etaleZariskiRingedToposMorphism C))) := inferInstance
  letI hα₃ : NatTrans.IsMonoidal (Functor.associator Z
      (nativeZariskiDerivedLift C)
      (L(etaleZariskiRingedToposMorphism C))).hom := inferInstance
  letI h12 : NatTrans.IsMonoidal ((Functor.associator (nativeZariskiDerivedLift T)
      (L(etaleZariskiRingedToposMorphism T)) (L(E))).hom ≫
        Functor.whiskerLeft (nativeZariskiDerivedLift T)
          (schemeEtaleZariskiDerivedPullbackComparison g).inv) :=
    inferInstance
  letI h123 : NatTrans.IsMonoidal ((Functor.associator (nativeZariskiDerivedLift T)
      (L(etaleZariskiRingedToposMorphism T)) (L(E))).hom ≫
        Functor.whiskerLeft (nativeZariskiDerivedLift T)
          (schemeEtaleZariskiDerivedPullbackComparison g).inv ≫
        (Functor.associator (nativeZariskiDerivedLift T)
          (L(zariskiLiftedRingedToposMorphism.{0,1} g))
          (L(etaleZariskiRingedToposMorphism C))).inv) :=
    inferInstance
  letI h1234 : NatTrans.IsMonoidal ((Functor.associator (nativeZariskiDerivedLift T)
      (L(etaleZariskiRingedToposMorphism T)) (L(E))).hom ≫
        Functor.whiskerLeft (nativeZariskiDerivedLift T)
          (schemeEtaleZariskiDerivedPullbackComparison g).inv ≫
        (Functor.associator (nativeZariskiDerivedLift T)
          (L(zariskiLiftedRingedToposMorphism.{0,1} g))
          (L(etaleZariskiRingedToposMorphism C))).inv ≫
        Functor.whiskerRight (nativeZariskiDerivedPullbackComparison g)
          (L(etaleZariskiRingedToposMorphism C))) :=
    inferInstance
  have hchain : NatTrans.IsMonoidal ((Functor.associator (nativeZariskiDerivedLift T)
      (L(etaleZariskiRingedToposMorphism T)) (L(E))).hom ≫
        Functor.whiskerLeft (nativeZariskiDerivedLift T)
          (schemeEtaleZariskiDerivedPullbackComparison g).inv ≫
        (Functor.associator (nativeZariskiDerivedLift T)
          (L(zariskiLiftedRingedToposMorphism.{0,1} g))
          (L(etaleZariskiRingedToposMorphism C))).inv ≫
        Functor.whiskerRight (nativeZariskiDerivedPullbackComparison g)
          (L(etaleZariskiRingedToposMorphism C)) ≫
        (Functor.associator Z (nativeZariskiDerivedLift C)
          (L(etaleZariskiRingedToposMorphism C))).hom) :=
    inferInstance
  have eq : nativeEtaleDerivedPullbackComparison g =
    (Functor.associator (nativeZariskiDerivedLift T)
      (L(etaleZariskiRingedToposMorphism T)) (L(E))).hom ≫
        Functor.whiskerLeft (nativeZariskiDerivedLift T)
          (schemeEtaleZariskiDerivedPullbackComparison g).inv ≫
        (Functor.associator (nativeZariskiDerivedLift T)
          (L(zariskiLiftedRingedToposMorphism.{0,1} g))
          (L(etaleZariskiRingedToposMorphism C))).inv ≫
        Functor.whiskerRight (nativeZariskiDerivedPullbackComparison g)
          (L(etaleZariskiRingedToposMorphism C)) ≫
        (Functor.associator Z (nativeZariskiDerivedLift C)
          (L(etaleZariskiRingedToposMorphism C))).hom := by
    ext X
    simp only [nativeEtaleDerivedPullbackComparison_app, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp]
    symm
    refine (Category.id_comp _).trans ?_
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  rw [eq]
  exact hchain

end HodgeAtoms
