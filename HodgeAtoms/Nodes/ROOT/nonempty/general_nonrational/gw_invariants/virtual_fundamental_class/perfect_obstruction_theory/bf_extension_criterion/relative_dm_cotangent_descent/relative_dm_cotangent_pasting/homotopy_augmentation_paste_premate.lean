module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_chart_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.derived_pullback_square_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.cotangent_premate_eq_pullback_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste.ringedToposCotangentCounitBaseChange_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.PseudonaturalityClosure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_augmentation_psi

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe v₁ v₂ u₁ u₂ w u

namespace RelativeDmCotangentPresentationMap

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option hygiene false in
set_option quotPrecheck false in
local notation "RA" =>
  SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
      (𝟙 X.toSchPseudofunctor) A.source.map)
    (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source n).1.2))

set_option hygiene false in
set_option quotPrecheck false in
local notation "RB" =>
  SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
      (𝟙 X'.toSchPseudofunctor) B.source.map)
    (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') B.source n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') B.source n).1.2))

set_option hygiene false in
set_option quotPrecheck false in
local notation "TA" =>
  SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
      (𝟙 S.toSchPseudofunctor) A.base.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) A.base n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) A.base n).1.2))

set_option hygiene false in
set_option quotPrecheck false in
local notation "TB" =>
  SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
      (𝟙 S'.toSchPseudofunctor) B.base.map)
    (fun n => (relativeCechAlgebraicSpaceModels hS' (𝟙 S'.toSchPseudofunctor)
      (stackIdentity_isRepresentable S') B.base n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hS' (𝟙 S'.toSchPseudofunctor)
      (stackIdentity_isRepresentable S') B.base n).1.2))

set_option hygiene false in
set_option quotPrecheck false in
local notation "R0" => structureSheafCommRing X.toSchPseudofunctor

set_option hygiene false in
set_option quotPrecheck false in
local notation "R0'" => structureSheafCommRing X'.toSchPseudofunctor

set_option hygiene false in
set_option quotPrecheck false in
local notation "eta" => inducedEtaleRingedToposMorphism g hX hX'

set_option hygiene false in
set_option quotPrecheck false in
local notation "idR" => RingedToposMorphism.id R0

set_option hygiene false in
set_option quotPrecheck false in
local notation "eps" =>
  relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source hX

set_option hygiene false in
set_option quotPrecheck false in
local notation "eps'" =>
  relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X') B.source hX'

set_option hygiene false in
set_option quotPrecheck false in
local notation "pn1" =>
  relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
    A.source B.source R1.sourceMap R1.sourceComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "pn2" =>
  relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm)
    A.source B.source R2.sourceMap R2.sourceComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "qn1" =>
  relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h h
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm)
    A.base B.base R1.baseMap R1.baseComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "qn2" =>
  relativeCechSquareSourceMap hS hS' (𝟙 S.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable S') h h
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm)
    A.base B.base R2.baseMap R2.baseComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "dn" =>
  relativeCechSquareSourceMap hS hX.isAlgebraicStack (𝟙 S.toSchPseudofunctor)
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S)
    (stackIdentity_isRepresentable X) f f
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
    A.base A.source A.chartMap A.chartComm

set_option hygiene false in
set_option quotPrecheck false in
local notation "dn'" =>
  relativeCechSquareSourceMap hS' hX'.isAlgebraicStack (𝟙 S'.toSchPseudofunctor)
    (𝟙 X'.toSchPseudofunctor) (stackIdentity_isRepresentable S')
    (stackIdentity_isRepresentable X') f' f'
    ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm)
    B.base B.source B.chartMap B.chartComm

-- Declare the notations outside the expensive variable context, like the
-- other abbreviations for maps above. They are used only after the choices.
set_option hygiene false in
set_option quotPrecheck false in
local notation "pasteM" =>
  homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS
    hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS

set_option hygiene false in
set_option quotPrecheck false in
local notation "pasteI" =>
  homotopyPasteIso hX hX' hS hS' R1 R2 ℓX ℓS
    hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS

set_option hygiene false in
set_option quotPrecheck false in
local notation "pasteChoice" =>
  homotopyAugmentationChartPaste hX hX' hS hS' R1 R2 ℓX ℓS
    hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS


variable {X S X' S' : StackInGroupoids.{u}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}

variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
variable (R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
  A B g h e)

-- The lift and its coherence equations are needed only from this point on.
-- In particular the morphism and cell structures above do not depend on them.
variable (ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
    (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
variable (ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
    (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
variable (hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map =
    SchemeMap R1.sourceMap)
  (hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
    SchemeMap R2.sourceMap)
  (hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map =
    SchemeMap R1.baseMap)
  (hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
    SchemeMap R2.baseMap)
variable (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
    (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
  (hcA1 : cA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≅
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫ SchemeMap A.chartMap)
  (hcA2 : cA ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map ≅
    TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map ≫ SchemeMap A.chartMap)
  (hcAcompat :
    (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
      A.base.map).hom ≫
      (Bicategory.whiskerLeftIso cA
        (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
        (Bicategory.associator cA (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
          A.base.map).inv =
      (Bicategory.whiskerRightIso hcA1 A.base.map).hom ≫
        (Bicategory.associator (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
          (SchemeMap A.chartMap) A.base.map).hom ≫
          (Bicategory.whiskerLeftIso
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map) A.chartComm).hom ≫
            (Bicategory.associator
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map) A.source.map f).inv ≫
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
    (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map)
      A.source.map).hom ≫
      (Bicategory.whiskerLeftIso ℓX
        (TauCeti.Stack.twoFiberProduct.iso A.source.map A.source.map)).hom ≫
        (Bicategory.associator ℓX (TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map)
          A.source.map).inv =
      (eqToIso (congrArg (· ≫ A.source.map) hℓX1)).hom ≫ R1.sourceComm.hom ≫
        R2.sourceComm.inv ≫ (eqToIso (congrArg (· ≫ A.source.map) hℓX2)).inv)
  (hAugS :
    (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map)
      A.base.map).hom ≫
      (Bicategory.whiskerLeftIso ℓS
        (TauCeti.Stack.twoFiberProduct.iso A.base.map A.base.map)).hom ≫
        (Bicategory.associator ℓS (TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map)
          A.base.map).inv =
      (eqToIso (congrArg (· ≫ A.base.map) hℓS1)).hom ≫ R1.baseComm.hom ≫
        R2.baseComm.inv ≫ (eqToIso (congrArg (· ≫ A.base.map) hℓS2)).inv)

private theorem modulePullback_additive_of_ringed
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) : (modulePullback R S φ).Additive := by
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward.{w} (F := 𝟭 D) (J := K) (K := K) α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let ψ : RingedToposMorphism R ((ringedInverseImage φ.geometric).obj R) :=
    ⟨φ.geometric, 𝟙 _⟩
  have : (moduleInverseImage φ.geometric R).IsLeftAdjoint :=
    (moduleInverseImageDirectImageAdjunction ψ).isLeftAdjoint
  have hInv : (moduleInverseImage φ.geometric R).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _
      (inferInstance : Limits.PreservesFiniteColimits (moduleInverseImage φ.geometric R))
  have hPull : (SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive :=
    preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
  letI := hInv
  letI := hPull
  change ((moduleInverseImage φ.geometric R) ⋙
    SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) α).Additive
  infer_instance

local instance homotopyAugmentationModuleDirectImageAdditive :
    (moduleDirectImage (eps)).Additive :=
  _root_.Child1 (eps)

include hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX
  hAugS in
/-- At the cotangent complex of the chart, the augmentation counit pulled back
along the first projection and followed by that projection's cotangent base-change
map equals the descended projection comparison followed by the same composite for
the second projection. -/
@[blueprint "homotopy_projection_counit_base_change"]
theorem homotopyProjectionCounitBaseChange
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R0))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf RA))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (pasteBm (X := X) (f := f) (A := A) (pasteM).Am (pasteM).eAm)))] :
    (ringedToposTotalLeftPullback RA
        (pasteBm (X := X) (f := f) (A := A) (pasteM).Am (pasteM).eAm) (pasteM).π₁).map
        ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      ringedToposCotangentBaseChange.{u + 1} (Ringed dn)
        (pasteM).Fm (pasteM).κ₁ (pasteM).π₁ (pasteI).dπ₁ =
    ((ringedToposDerivedPullbackSquareIso.{u + 1} (eps) (pasteM).εm
        idR (pasteM).π₁ (pasteI).eπ₁).symm ≪≫
        ringedToposDerivedPullbackSquareIso.{u + 1} (eps) (pasteM).εm
          idR (pasteM).π₂ (pasteI).eπ₂).hom.app
        ((unboundedTotalDirectImage (eps)).obj
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      (ringedToposTotalLeftPullback RA
          (pasteBm (X := X) (f := f) (A := A) (pasteM).Am (pasteM).eAm) (pasteM).π₂).map
        ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      ringedToposCotangentBaseChange.{u + 1} (Ringed dn)
        (pasteM).Fm (pasteM).κ₂ (pasteM).π₂ (pasteI).dπ₂ :=
  ringedToposCotangentCounitBaseChange_ofPsiEq (eps) (pasteM).εm (Ringed dn)
    (pasteM).Fm (pasteM).π₁ (pasteM).π₂ (pasteM).κ₁ (pasteM).κ₂ (pasteI).eπ₁
    (pasteI).eπ₂ (pasteI).dπ₁ (pasteI).dπ₂
    (homotopyPastePsiEq hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat
      hchart hAugX hAugS)

include hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX
  hAugS in
/-- The two pre-mate composites on the total Čech sites agree for the sealed
fibre-product factorization of an augmented Čech homotopy. -/
@[blueprint "homotopy_cotangent_premate_eq"]
theorem homotopyCotangentPreMateEq
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R0))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R0'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf RA))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf RB))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (pasteBm (X := X) (f := f) (A := A) (pasteM).Am (pasteM).eAm)))]
    [(modulePullback R0 R0' (eta)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R0 R0' (eta)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R0 R0' ((idR).comp (eta))).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R0 R0' ((idR).comp (eta))).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback R0 R0 idR).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback R0 R0 idR).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    (ringedToposDerivedPullbackSquareIso.{u + 1} (eps) (eps') (eta) (Ringed pn1)
        ((R1.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose)).hom.app
        ((unboundedTotalDirectImage (eps)).obj
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      (ringedToposTotalLeftPullback RA RB (Ringed pn1)).map
        ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        ringedToposCotangentBaseChange.{u + 1} (Ringed dn) (Ringed dn') (Ringed qn1)
          (Ringed pn1) ((R1.totalSquares hX hX' hS hS').1.choose_spec.choose) =
      (ringedToposDerivedPullbackSquareIso.{u + 1} (eps) (eps') (eta) (Ringed pn2)
          ((R2.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose)).hom.app
          ((unboundedTotalDirectImage (eps)).obj
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        (ringedToposTotalLeftPullback RA RB (Ringed pn2)).map
          ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
          ringedToposCotangentBaseChange.{u + 1} (Ringed dn) (Ringed dn') (Ringed qn2)
            (Ringed pn2) ((R2.totalSquares hX hX' hS hS').1.choose_spec.choose) :=
  let e1 := (R1.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose
  let e2 := (R2.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose
  let δ1 := (R1.totalSquares hX hX' hS hS').1.choose_spec.choose
  let δ2 := (R2.totalSquares hX hX' hS hS').1.choose_spec.choose
  let αR := ringedToposIsoSymm (RingedToposMorphism.leftUnitor (eta))
  let sq₁ :=
    ringedToposDerivedPullbackSquareIso.{u + 1} (eps) (pasteM).εm idR (pasteM).π₁ (pasteI).eπ₁
  let sq₂ :=
    ringedToposDerivedPullbackSquareIso.{u + 1} (eps) (pasteM).εm idR (pasteM).π₂ (pasteI).eπ₂
  let τdesc := sq₁.symm ≪≫ sq₂
  have hτ : sq₂ = sq₁ ≪≫ τdesc := (Iso.self_symm_id_assoc sq₁ sq₂).symm
  let hθ₁ :=
    derivedPullbackSquarePaste.{u + 1}
      (eps) idR (pasteM).εm (pasteM).π₁ (pasteM).pℓ (Ringed pn1) (eps') (eta) (eta)
      (pasteI).eπ₁ (pasteI).eℓ (pasteI).σP₁ αR e1
      (homotopyPasteHen1 hX hX' hS hS' R1 R2 ℓX ℓS
        hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).paste
  let hθ₂ :=
    derivedPullbackSquarePaste.{u + 1}
      (eps) idR (pasteM).εm (pasteM).π₂ (pasteM).pℓ (Ringed pn2) (eps') (eta) (eta)
      (pasteI).eπ₂ (pasteI).eℓ (pasteI).σP₂ αR e2
      (homotopyPasteHen2 hX hX' hS hS' R1 R2 ℓX ℓS
        hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).paste
  let hγ₁ :=
    ringedToposCotangentBaseChange_of_ring_paste.{u + 1}
      (ringedToposChartCellPastes_baseRingMap.{u + 1}
        (homotopyPasteHcell1 hX hX' hS hS' R1 R2 ℓX ℓS
          hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).paste)
  let hγ₂ :=
    ringedToposCotangentBaseChange_of_ring_paste.{u + 1}
      (ringedToposChartCellPastes_baseRingMap.{u + 1}
        (homotopyPasteHcell2 hX hX' hS hS' R1 R2 ℓX ℓS
          hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).paste)
  let hγτ :=
    homotopyProjectionCounitBaseChange hX hX' hS hS' R1 R2 ℓX ℓS
      hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS
  ringedToposCotangentPreMateEq_of_pullbackPaste.{u + 1}
    (eps) (eps') (pasteM).εm (eta) (Ringed dn) (Ringed dn') (pasteM).Fm
    (pasteM).π₁ (pasteM).π₂ (pasteM).pℓ (Ringed pn1) (Ringed pn2)
    (pasteM).κ₁ (pasteM).κ₂ (pasteM).qℓ (Ringed qn1) (Ringed qn2)
    e1 e2 (pasteI).eπ₁ (pasteI).eπ₂ (pasteI).eℓ
    δ1 δ2 (pasteI).dπ₁ (pasteI).dπ₂ (pasteI).dℓ
    (pasteI).σP₁ (pasteI).σP₂ αR τdesc
    hθ₁ hθ₂ hγ₁ hγ₂ hτ hγτ


end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
