module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_homotopy_intermediate_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_chart_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_paste_premate

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

namespace RelativeDmCotangentPresentationMap

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (CategoryTheory.yoneda.map k)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Compatible augmented Čech homotopy gives equality of the pre-mate
polynomial-resolution comparisons: given two presentation maps over the same square
whose source and base maps lift jointly to the fibre products of the atlases of the
source presentation, compatibly with the chart map (through a chart map of the fibre
products) and with the augmentation cells over the source and target stacks, the two
composites on the total Čech sites -- square isomorphism, augmentation counit,
polynomial-resolution cotangent base change -- are equal. Descent to the small étale
sites is a further step (relative_dm_cotangent_descended_map_eq_of_premate_eq). -/
@[blueprint "relative_dm_cotangent_homotopy_invariance"]
theorem cotangentMap_homotopy_invariance
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
    (R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
      A B g h e)
    (ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
    (ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
      SchemeMap R1.sourceMap)
    (hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
      SchemeMap R2.sourceMap)
    (hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
      SchemeMap R1.baseMap)
    (hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
      SchemeMap R2.baseMap)
    (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
      (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
    (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ SchemeMap A.chartMap)
    (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
      TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap)
    (hcAcompat :
      (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso cA
          (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
          (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
            A.base.map).inv =
        (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
          (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
            (SchemeMap A.chartMap) A.base.map).hom ≫
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.chartComm).hom ≫
              (Bicategory.associator
                (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map) A.source.map f).inv ≫
                (Bicategory.whiskerRightIso
                  (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map) f).hom ≫
                  (Bicategory.associator
                    (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map) A.source.map
                    f).hom ≫
                    (Bicategory.whiskerLeftIso
                      (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                      A.chartComm).inv ≫
                      (Bicategory.associator
                        (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
                        (SchemeMap A.chartMap) A.base.map).inv ≫
                        (Bicategory.whiskerRightIso hcA2 A.base.map).inv)
    (hchart : SchemeMap B.chartMap ≫ ℓS ≅ ℓX ≫ cA)
    (hAugX :
      (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map)
        A.source.map).hom ≫
        (Bicategory.whiskerLeftIso ℓX
          (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
          (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
            A.source.map).inv =
        (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
          R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)
    (hAugS :
      (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map)
        A.base.map).hom ≫
        (Bicategory.whiskerLeftIso ℓS
          (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
          (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
            A.base.map).inv =
        (eqToIso (congrArg (· ≫ A.base.map) hℓS1)).hom ≫ R1.baseComm.hom ≫
          R2.baseComm.inv ≫ (eqToIso (congrArg (· ≫ A.base.map) hℓS2)).inv)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))] :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let RA := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.2)))
    let RB := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idX' B.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hIdX' B.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hIdX' B.source n).1.2)))
    letI := derivedSheafLocallySmall RA
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} RA) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RA) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} RA)))
    letI := derivedSheafLocallySmall RB
    letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} RB) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RB) (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} RB)))
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let p1 := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g cellX A.source B.source R1.sourceMap R1.sourceComm
    let q1 := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base B.base R1.baseMap R1.baseComm
    let p2 := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g cellX A.source B.source R2.sourceMap R2.sourceComm
    let q2 := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base B.base R2.baseMap R2.baseComm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
      hIdS' hIdX' f' f' cellF' B.base B.source B.chartMap B.chartComm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' B.source hX'
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let H1 := R1.totalSquares hX hX' hS hS'
    let H2 := R2.totalSquares hX hX' hS hS'
    let e1 := H1.2.choose_spec.choose_spec.choose
    let δ1 := H1.1.choose_spec.choose
    let e2 := H2.2.choose_spec.choose_spec.choose
    let δ2 := H2.1.choose_spec.choose
    let Aadj := (derivedPullbackDirectImageAdjunction.{u + 1}
      (structureSheafCommRing X.toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.2))) ε).derivedAdj
    let L := (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{u + 1} (Ringed d))
    let K := ringedToposCotangentComplex.{u + 1} (Ringed d)
    (ringedToposDerivedPullbackSquareIso.{u + 1} ε ε' η (Ringed p1) e1).hom.app L ≫
        (ringedToposTotalLeftPullback (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.2))) (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idX' B.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hIdX' B.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hIdX' B.source n).1.2))) (Ringed p1)).map (Aadj.counit.app K) ≫
          ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q1)
            (Ringed p1) δ1 =
      (ringedToposDerivedPullbackSquareIso.{u + 1} ε ε' η (Ringed p2) e2).hom.app L ≫
        (ringedToposTotalLeftPullback (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idX A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.2))) (SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idX' B.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hIdX' B.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack idX' hIdX' B.source n).1.2))) (Ringed p2)).map (Aadj.counit.app K) ≫
          ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q2)
            (Ringed p2) δ2 := by
  -- Reuse the two sheaves in the statement and pass their localizations
  -- explicitly, keeping instance search out of the pre-mate comparison.
  rename_i derX derX'
  intro idX idX' idS idS' hIdX hIdX' hIdS hIdS' RA RB
  let smallA := derivedSheafLocallySmall RA
  let derA : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} RA) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RA) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} RA)))
  let smallB := derivedSheafLocallySmall RB
  let derB : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} RB) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} RB) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{u + 1} RB)))
  obtain ⟨_, _, addη, derη, addComp, derComp, addId, derId, _⟩ :=
    intermediateData_exists hX hX' hS hS' R1 R2 ℓX ℓS
      hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS
  let pasteM :=
    homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS
      hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS
  let pasteSheaf := pasteBm (X := X) (f := f) (A := A) pasteM.Am pasteM.eAm
  let smallM := derivedSheafLocallySmall (ringCatSheaf pasteSheaf)
  let derM : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf pasteSheaf)) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} (ringCatSheaf pasteSheaf))
        (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _
        (HasDerivedCategory.standard (SheafOfModules.{u + 1} (ringCatSheaf pasteSheaf))))
  -- Only the local definitions differ between this goal and the comparison.
  with_reducible
    exact @homotopyCotangentPreMateEq X S X' S' hX hX' hS hS' f f' A B g h e
      R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS
      derX derX' derA derB derM addη derη addComp derComp addId derId

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
