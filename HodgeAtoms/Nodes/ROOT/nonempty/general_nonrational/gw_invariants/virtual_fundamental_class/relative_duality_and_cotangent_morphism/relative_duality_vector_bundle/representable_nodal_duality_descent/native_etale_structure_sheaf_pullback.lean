module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal.api
public import HodgeAtoms.Nodes.def.SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.derived_pullback_unit_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.sourceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.localizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.ringedSiteLocalizationMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_derived_pullback_oplax_monoidal_public.schemeDerivedPullbackOplaxMonoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure.flat_kflat_monoidal_closure

public noncomputable section

open CategoryTheory
open AlgebraicGeometry
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski
open HodgeAtoms.Stack
open MonoidalCategory
open MonoidalClosed
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open scoped HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u
universe w

set_option backward.isDefEq.respectTransparency false
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] schemeDerivedMonoidal schemeDerivedClosed

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
set_option quotPrecheck false in
local notation "Db[" X "]" => DerivedCategory.{1} (Mod[X])
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (Oet[X]))
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
set_option quotPrecheck false in
local notation "LZ[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _ (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- The oplax unit of scheme derived pullback, transported back along the canonical
tensor-unit identifications, is the canonical pullback comparison of the structure sheaf. -/
theorem schemeDerivedPullbackOplax_η_eq_derivedPullbackStructureSheafIso
    {T' T : Scheme.{0}} (g : T' ⟶ T) :
    letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
    letI : MonoidalCategory (DerivedCategory T'.Modules) := schemeDerivedMonoidal T'
    letI : (LZ[g]).OplaxMonoidal := schemeDerivedPullbackOplax g
    (LZ[g]).map (schemeDerivedTensorUnitIso T).inv ≫
      Functor.OplaxMonoidal.η LZ[g] ≫ (schemeDerivedTensorUnitIso T').hom =
    (Scheme.Modules.derivedPullbackStructureSheafIso g).hom := by
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory T'.Modules) := schemeDerivedMonoidal T'
  classical
  let AY := SheafOfModules.{0} (ringCatSheaf T.sheaf)
  let AX := SheafOfModules.{0} (ringCatSheaf T'.sheaf)
  letI : HasDerivedCategory.{1, 0, 1} AY := HasDerivedCategory.standard AY
  letI : HasDerivedCategory.{1, 0, 1} AX := HasDerivedCategory.standard AX
  let F : AY ⥤ AX := Scheme.Modules.pullback g
  let P : CochainComplex AY ℤ ⥤ CochainComplex AX ℤ :=
    (Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)
  let W := HomologicalComplex.quasiIso AY (ComplexShape.up ℤ)
  letI : (P ⋙ DerivedCategory.Q).HasLeftDerivedFunctor W :=
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback g).choose
  let Ld := (P ⋙ DerivedCategory.Q).totalLeftDerived DerivedCategory.Q W
  let a := (P ⋙ DerivedCategory.Q).totalLeftDerivedCounit DerivedCategory.Q W
  letI : MonoidalCategory (DerivedCategory AY) := derived_monoidal_structure T.sheaf
  letI : MonoidalCategory (DerivedCategory AX) := derived_monoidal_structure T'.sheaf
  letI : MonoidalCategory (CochainComplex AY ℤ) := (SchemeFlatCochain.sourceData T.sheaf).monoidal
  letI : MonoidalCategory (CochainComplex AX ℤ) := (SchemeFlatCochain.sourceData T'.sheaf).monoidal
  let CY := (SchemeFlatCochain.sourceData T.sheaf).flatKFlat
  let CX := (SchemeFlatCochain.sourceData T'.sheaf).flatKFlat
  letI : CY.IsMonoidal := flat_kflat_monoidal_closure T.sheaf
  letI : CX.IsMonoidal := flat_kflat_monoidal_closure T'.sheaf
  let QY : CY.FullSubcategory ⥤ DerivedCategory AY := (SchemeFlatCochain.localizationData T.sheaf).functor
  let QX : CX.FullSubcategory ⥤ DerivedCategory AX := (SchemeFlatCochain.localizationData T'.sheaf).functor
  letI : QY.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal T.sheaf
  letI : QX.Monoidal := SchemeFlatCochain.ringedSiteLocalizationMonoidal T'.sheaf
  letI : Ld.OplaxMonoidal := (schemeDerivedPullbackOplaxMonoidal g).choose
  obtain ⟨h, g0, hδ, hη, hc, hcompat, hunit⟩ :=
    (schemeDerivedPullbackOplaxMonoidal g).choose_spec
  let G : CY.FullSubcategory ⥤ CX.FullSubcategory := CX.lift (CY.ι ⋙ P) h
  letI : G.OplaxMonoidal := g0
  letI : F.OplaxMonoidal := Scheme.Modules.pullbackOplaxMonoidal g
  dsimp only at hunit
  have hεQY : Functor.LaxMonoidal.ε QY = 𝟙 _ := rfl
  have hεQX : Functor.LaxMonoidal.ε QX = 𝟙 _ := rfl
  have hηQY : Functor.OplaxMonoidal.η QY = 𝟙 _ := by
    have hspec := Functor.Monoidal.ε_η QY
    rw [hεQY, Category.id_comp] at hspec
    exact hspec
  have hηQX : Functor.OplaxMonoidal.η QX = 𝟙 _ := by
    have hspec := Functor.Monoidal.ε_η QX
    rw [hεQX, Category.id_comp] at hspec
    exact hspec
  let K0 : CochainComplex AY ℤ :=
    (CochainComplex.singleFunctor T.Modules 0).obj (SheafOfModules.unit T.ringCatSheaf)
  have h3 : Functor.OplaxMonoidal.η Ld =
      (Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app
          (𝟙_ CY.FullSubcategory).obj) ≫
        a.app (𝟙_ CY.FullSubcategory).obj ≫
        (DerivedCategory.quotientCompQhIso AX).inv.app
          (P.obj (𝟙_ CY.FullSubcategory).obj)) ≫
      QX.map (Functor.OplaxMonoidal.η G) := by
    have h1 := Functor.OplaxMonoidal.comp_η QY Ld
    have h2 := Functor.OplaxMonoidal.comp_η G QX
    rw [h1, h2, hηQY, hηQX] at hunit
    simpa [Category.id_comp, Category.comp_id] using hunit
  have hnat : (DerivedCategory.quotientCompQhIso AX).inv.app
        (P.obj (𝟙_ CY.FullSubcategory).obj) ≫
      QX.map (Functor.OplaxMonoidal.η G) =
      DerivedCategory.Q.map (Functor.OplaxMonoidal.η G).hom ≫
        (DerivedCategory.quotientCompQhIso AX).inv.app
          (𝟙_ CX.FullSubcategory).obj := by
    have hn := (DerivedCategory.quotientCompQhIso AX).inv.naturality
      (Functor.OplaxMonoidal.η G).hom
    have hmap : QX.map (Functor.OplaxMonoidal.η G) =
        (HomotopyCategory.quotient AX (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).map
          (Functor.OplaxMonoidal.η G).hom := rfl
    rw [hmap]
    exact hn.symm
  have hA : Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app
      (𝟙_ CY.FullSubcategory).obj) = Ld.map (schemeDerivedTensorUnitIso T).hom := rfl
  have hB : a.app (𝟙_ CY.FullSubcategory).obj = a.app K0 := rfl
  have hC : (DerivedCategory.quotientCompQhIso AX).inv.app
      (𝟙_ CX.FullSubcategory).obj = (schemeDerivedTensorUnitIso T').inv := rfl
  have hStep4 : Functor.OplaxMonoidal.η Ld =
      Ld.map (schemeDerivedTensorUnitIso T).hom ≫
        a.app K0 ≫
        DerivedCategory.Q.map (Functor.OplaxMonoidal.η G).hom ≫
        (schemeDerivedTensorUnitIso T').inv := by
    calc
      Functor.OplaxMonoidal.η Ld
          = (Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app
                (𝟙_ CY.FullSubcategory).obj) ≫
              a.app (𝟙_ CY.FullSubcategory).obj ≫
              (DerivedCategory.quotientCompQhIso AX).inv.app
                (P.obj (𝟙_ CY.FullSubcategory).obj)) ≫
              QX.map (Functor.OplaxMonoidal.η G) := h3
      _ = Ld.map ((DerivedCategory.quotientCompQhIso AY).hom.app
                (𝟙_ CY.FullSubcategory).obj) ≫
              a.app (𝟙_ CY.FullSubcategory).obj ≫
              ((DerivedCategory.quotientCompQhIso AX).inv.app
                (P.obj (𝟙_ CY.FullSubcategory).obj) ≫
                QX.map (Functor.OplaxMonoidal.η G)) := by
            rw [Category.assoc, Category.assoc]
      _ = Ld.map (schemeDerivedTensorUnitIso T).hom ≫
              a.app K0 ≫
              (DerivedCategory.Q.map (Functor.OplaxMonoidal.η G).hom ≫
                (schemeDerivedTensorUnitIso T').inv) := by
            rw [hnat, hA, hB, hC]
  have hStep5 : (Functor.OplaxMonoidal.η G).hom =
      ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback g)
          (ComplexShape.up ℤ) 0).app (𝟙_ T.Modules)).hom ≫
        (CochainComplex.singleFunctor T'.Modules 0).map
          (Scheme.Modules.pullbackObjUnitIso g).hom := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [HomologicalComplex.comp_f]
      rw [← cancel_mono
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T'.Modules)).hom]
      have hη2 : (Functor.OplaxMonoidal.η G).hom.f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T'.Modules)).hom =
          (Scheme.Modules.pullback g).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T.Modules)).hom ≫
            Functor.OplaxMonoidal.η (Scheme.Modules.pullback g) := by
        simpa only [CX, CY, P, G, F, Scheme.Modules, Scheme.ringCatSheaf] using hη
      have hA : (((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback g)
          (ComplexShape.up ℤ) 0).app (𝟙_ T.Modules)).hom.f 0) =
          (Scheme.Modules.pullback g).map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T.Modules)).hom ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              ((Scheme.Modules.pullback g).obj (𝟙_ T.Modules))).inv := by
        exact HomologicalComplex.singleMapHomologicalComplex_hom_app_self
          (Scheme.Modules.pullback g) (ComplexShape.up ℤ) 0 (𝟙_ T.Modules)
      have hB : (((CochainComplex.singleFunctor T'.Modules 0).map
            (Scheme.Modules.pullbackObjUnitIso g).hom).f 0) =
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
              ((Scheme.Modules.pullback g).obj (𝟙_ T.Modules))).hom ≫
            (Scheme.Modules.pullbackObjUnitIso g).hom ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ T'.Modules)).inv := by
        exact HomologicalComplex.single_map_f_self (ComplexShape.up ℤ) 0
          (Scheme.Modules.pullbackObjUnitIso g).hom
      rw [hη2]
      rw [Scheme.Modules.pullback_η g]
      rw [hA, hB]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
        (𝟙_ T'.Modules) i hi).eq_of_tgt _ _
  have hmain : Ld.map (schemeDerivedTensorUnitIso T).inv ≫
      Functor.OplaxMonoidal.η Ld ≫ (schemeDerivedTensorUnitIso T').hom =
      (Scheme.Modules.derivedPullbackStructureSheafIso g).hom := by
    rw [hStep4]
    rw [show DerivedCategory.Q.map (Functor.OplaxMonoidal.η G).hom =
        DerivedCategory.Q.map
          (((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback g)
            (ComplexShape.up ℤ) 0).app (𝟙_ T.Modules)).hom ≫
          (CochainComplex.singleFunctor T'.Modules 0).map
            (Scheme.Modules.pullbackObjUnitIso g).hom) from by rw [hStep5]]
    rw [Functor.map_comp]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [Iso.inv_hom_id, Category.comp_id]
    rw [← Functor.map_comp]
    rw [Scheme.Modules.derivedPullbackStructureSheafIso_hom g]
    rfl
  exact hmain

/-- Pullback of the native-to-étale structure sheaf comparison along a morphism of schemes,
written with the compatibility hypothesis unfolded (`NativeEtalePullbackMonoidalCompatibility`). -/
theorem nativeEtaleStructureSheaf_pullback
    {T' T : Scheme.{0}} (g : T' ⟶ T)
    (liftMonoidal : ∀ Z : Scheme.{0}, NativeZariskiLiftMonoidal Z)
    (hCanon : ∀ Z : Scheme.{0}, IsCanonicalNativeZariskiLiftMonoidal Z (liftMonoidal Z))
    (hPullMon :
      letI : J[T'].Monoidal := nativeEtaleCompositeMonoidal T' (liftMonoidal T')
      letI : J[T].Monoidal := nativeEtaleCompositeMonoidal T (liftMonoidal T)
      letI : (L(E[schemeStackMap g, DM[T], DM[T']])).Braided :=
        pullback_symmetric_monoidal _ _ (E[schemeStackMap g, DM[T], DM[T']])
      ∃ hs : schemeDerivedPullbackIsStrong g,
        letI : LZ[g].OplaxMonoidal := schemeDerivedPullbackOplax g
        letI : IsIso (Functor.OplaxMonoidal.η LZ[g]) := hs.2
        letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ LZ[g] A B) := hs.1
        letI : LZ[g].Monoidal := Functor.Monoidal.ofOplaxMonoidal LZ[g]
        NatTrans.IsMonoidal (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g)) :
    (K[schemeStackMap g, DM[T], DM[T']]).map (nativeEtaleStructureSheaf T) ≫
      etaleStructureSheafPullback (schemeStackMap g) (DM[T]) (DM[T']) =
    (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).app
        (Scheme.Modules.derivedStructureSheaf T) ≫
      (J[T']).map (Scheme.Modules.derivedPullbackStructureSheafIso g).hom ≫
      nativeEtaleStructureSheaf T' := by
  letI : MonoidalCategory (DerivedCategory T.Modules) := schemeDerivedMonoidal T
  letI : MonoidalCategory (DerivedCategory T'.Modules) := schemeDerivedMonoidal T'
  letI : MonoidalCategory Db[schemeStack T] :=
    derived_monoidal_structure (Ring[schemeStack T])
  letI : MonoidalCategory Db[schemeStack T'] :=
    derived_monoidal_structure (Ring[schemeStack T'])
  letI : J[T'].Monoidal := nativeEtaleCompositeMonoidal T' (liftMonoidal T')
  letI : J[T].Monoidal := nativeEtaleCompositeMonoidal T (liftMonoidal T)
  letI : (L(E[schemeStackMap g, DM[T], DM[T']])).Braided :=
    pullback_symmetric_monoidal _ _ (E[schemeStackMap g, DM[T], DM[T']])
  obtain ⟨hs, hMon⟩ := hPullMon
  letI : LZ[g].OplaxMonoidal := schemeDerivedPullbackOplax g
  letI : IsIso (Functor.OplaxMonoidal.η LZ[g]) := hs.2
  letI : ∀ A B, IsIso (Functor.OplaxMonoidal.δ LZ[g] A B) := hs.1
  letI : LZ[g].Monoidal := Functor.Monoidal.ofOplaxMonoidal LZ[g]
  let K0 : CochainComplex T.Modules ℤ :=
    (CochainComplex.singleFunctor T.Modules 0).obj (SheafOfModules.unit T.ringCatSheaf)
  let θT := schemeDerivedTensorUnitIso T
  let θT' := schemeDerivedTensorUnitIso T'
  let θST : 𝟙_ Db[schemeStack T] ≅ Unit[schemeStack T] :=
    (DerivedCategory.quotientCompQhIso (Mod[schemeStack T])).app
      (HomologicalComplex.tensorUnit (Mod[schemeStack T]) (ComplexShape.up ℤ))
  let θST' : 𝟙_ Db[schemeStack T'] ≅ Unit[schemeStack T'] :=
    (DerivedCategory.quotientCompQhIso (Mod[schemeStack T'])).app
      (HomologicalComplex.tensorUnit (Mod[schemeStack T']) (ComplexShape.up ℤ))
  have hCanT := (isCanonicalNativeZariskiLiftMonoidal_iff T (liftMonoidal T)).mp (hCanon T)
  have hCanT' := (isCanonicalNativeZariskiLiftMonoidal_iff T' (liftMonoidal T')).mp (hCanon T')
  have hUnitT := (isCanonicalNativeZariskiLiftUnit_iff T (liftMonoidal T)).mp hCanT.1
  have hUnitT' := (isCanonicalNativeZariskiLiftUnit_iff T' (liftMonoidal T')).mp hCanT'.1
  have hF : Functor.LaxMonoidal.ε J[T] ≫
      J[T].map θT.hom ≫ nativeEtaleStructureSheaf T = θST.hom := by
    change Functor.LaxMonoidal.ε J[T] ≫ J[T].map θT.hom ≫
      nativeEtaleStructureSheaf T = θST.hom
    rw [← hUnitT, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact Functor.Monoidal.ε_η_assoc J[T] θST.hom
  have hF' : Functor.LaxMonoidal.ε J[T'] ≫
      J[T'].map θT'.hom ≫ nativeEtaleStructureSheaf T' = θST'.hom := by
    rw [← hUnitT', ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact Functor.Monoidal.ε_η_assoc J[T'] θST'.hom
  have hG : Functor.LaxMonoidal.ε K[schemeStackMap g, DM[T], DM[T']] ≫
      K[schemeStackMap g, DM[T], DM[T']].map θST.hom ≫
        etaleStructureSheafPullback (schemeStackMap g) (DM[T]) (DM[T']) =
      θST'.hom := by
    rw [etaleStructureSheafPullback_def]
    exact totalPullback_unit_singleComparison (E[schemeStackMap g, DM[T], DM[T']])
  have hLZ : Functor.LaxMonoidal.ε LZ[g] ≫
      LZ[g].map θT.hom ≫
        (Scheme.Modules.derivedPullbackStructureSheafIso g).hom = θT'.hom := by
    have hA1 := schemeDerivedPullbackOplax_η_eq_derivedPullbackStructureSheafIso g
    rw [← hA1, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact Functor.Monoidal.ε_η_assoc LZ[g] θT'.hom
  have hH : Functor.LaxMonoidal.ε (LZ[g] ⋙ J[T']) ≫
      (LZ[g] ⋙ J[T']).map θT.hom ≫
        (J[T'].map (Scheme.Modules.derivedPullbackStructureSheafIso g).hom ≫
          nativeEtaleStructureSheaf T') = θST'.hom := by
    rw [Functor.LaxMonoidal.comp_ε]
    have hleft : (LZ[g] ⋙ J[T']).map θT.hom =
        J[T'].map (LZ[g].map θT.hom) := rfl
    simp only [Category.assoc]
    rw [hleft, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc,
      hLZ, hF']
  symm
  rw [← cancel_epi ((K[schemeStackMap g, DM[T], DM[T']]).map ((J[T]).map θT.hom)),
    ← cancel_epi ((K[schemeStackMap g, DM[T], DM[T']]).map (Functor.LaxMonoidal.ε J[T])),
    ← cancel_epi (Functor.LaxMonoidal.ε K[schemeStackMap g, DM[T], DM[T']])]
  trans θST'.hom
  · have h1 : Functor.LaxMonoidal.ε K[schemeStackMap g, DM[T], DM[T']] ≫
        K[schemeStackMap g, DM[T], DM[T']].map (Functor.LaxMonoidal.ε J[T]) ≫
          (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).app
            (𝟙_ (DerivedCategory T.Modules)) =
        Functor.LaxMonoidal.ε (LZ[g] ⋙ J[T']) := by
      calc
        Functor.LaxMonoidal.ε K[schemeStackMap g, DM[T], DM[T']] ≫
            K[schemeStackMap g, DM[T], DM[T']].map
              (Functor.LaxMonoidal.ε J[T]) ≫
                (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).app
                  (𝟙_ (DerivedCategory T.Modules))
            = (Functor.LaxMonoidal.ε K[schemeStackMap g, DM[T], DM[T']] ≫
                K[schemeStackMap g, DM[T], DM[T']].map
                  (Functor.LaxMonoidal.ε J[T])) ≫
                (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).app
                  (𝟙_ (DerivedCategory T.Modules)) := (Category.assoc _ _ _).symm
        _ = Functor.LaxMonoidal.ε (J[T] ⋙ K[schemeStackMap g, DM[T], DM[T']]) ≫
                (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).app
                  (𝟙_ (DerivedCategory T.Modules)) := by
              exact congrArg (fun t : _ ⟶ _ => t ≫
                (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).app
                  (𝟙_ (DerivedCategory T.Modules)))
                (Functor.LaxMonoidal.comp_ε (F := J[T])
                  (G := K[schemeStackMap g, DM[T], DM[T']])).symm
        _ = Functor.LaxMonoidal.ε (LZ[g] ⋙ J[T']) :=
              NatTrans.IsMonoidal.unit (τ :=
                SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g)
    have h2 : K[schemeStackMap g, DM[T], DM[T']].map ((J[T]).map θT.hom) ≫
        (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).app
          (Scheme.Modules.derivedStructureSheaf T) =
        (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).app
          (𝟙_ (DerivedCategory T.Modules)) ≫
          (LZ[g] ⋙ J[T']).map θT.hom :=
      (SchemeEtaleZariski.nativeEtaleDerivedPullbackComparison g).naturality θT.hom
    have hJmap : (J[T]).map θT.hom =
        (ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism T)).map
          ((nativeZariskiDerivedLift T).map θT.hom) := rfl
    rw [hJmap]
    rw [reassoc_of% h2, reassoc_of% h1]
    simpa only [Functor.comp_map] using hH
  · rw [← (K[schemeStackMap g, DM[T], DM[T']]).map_comp_assoc
        ((J[T]).map θT.hom) (nativeEtaleStructureSheaf T),
      ← (K[schemeStackMap g, DM[T], DM[T']]).map_comp_assoc, hF, hG]

end HodgeAtoms
