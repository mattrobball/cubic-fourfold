module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_paste_diagram_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_reindex_cotangent_psi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_paste_diagram_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_cell_condition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso

/-! # The projection comparisons of an augmented Čech homotopy agree

For the factorization data of an augmented Čech homotopy, the two composites of
the augmentation counit pulled back along a projection with that projection's
cotangent base-change map agree. -/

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


set_option hygiene false in
set_option quotPrecheck false in
local notation "DMData" =>
  SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
      (𝟙 X.toSchPseudofunctor)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫ A.source.map))
    D.Am D.eAm)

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

local instance homotopyReindexPsiModuleDirectImageAdditive :
    (moduleDirectImage (eps)).Additive :=
  _root_.Child1 (eps)

/-- For factorization data of an augmented Čech homotopy, the augmentation counit
pulled back along the first projection and followed by that projection's cotangent
base-change map agrees, through the comparisons of the two augmentation squares,
with the same composite for the second projection. -/
theorem homotopyReindexPsiEq (D : PullbackPasteDiagramData hX hX' hS hS' R1 R2 ℓX hℓX1)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R0))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf RA))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf DMData))] :
    (ringedToposDerivedPullbackSquareIso.{u + 1} (eps) ((eps).comp (Ringed D.π₁)) idR
        (Ringed D.π₁) D.eπ₁).hom.app
        ((unboundedTotalDirectImage (eps)).obj
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      (ringedToposTotalLeftPullback RA DMData (Ringed D.π₁)).map
        ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      ringedToposCotangentBaseChange.{u + 1} (Ringed dn) (Ringed D.d) (Ringed D.κ₁)
        (Ringed D.π₁) D.dπ₁ =
    (ringedToposDerivedPullbackSquareIso.{u + 1} (eps) ((eps).comp (Ringed D.π₁)) idR
        (Ringed D.π₂) D.eπ₂).hom.app
        ((unboundedTotalDirectImage (eps)).obj
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      (ringedToposTotalLeftPullback RA DMData (Ringed D.π₂)).map
        ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
          (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
      ringedToposCotangentBaseChange.{u + 1} (Ringed dn) (Ringed D.d) (Ringed D.κ₂)
        (Ringed D.π₂) D.dπ₂ := by
  obtain ⟨σ₁, hσ₁⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso _ _ D.π₁ D.hj₁
  obtain ⟨σ₂, hσ₂⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso _ _ D.π₂ D.hj₂
  have hcell := relativeCechReindexCell_condition hX A.source D.Am D.eAm D.hπ1pts D.hπ2pts
    D.eπ₂ D.hchar D.hj₁ D.hj₂ σ₁ hσ₁ σ₂ hσ₂
  rw [← D.heπ₁] at hcell
  exact ringedToposReindexCotangentPsiEq semiSimplexDoubleFunctor semiSimplexDoubleTheta₁
    semiSimplexDoubleTheta₂ dn D.d (semiSimplexDoubleMap₁ _) (semiSimplexDoubleMap₂ _)
    (semiSimplexDoubleMap₁ _) (semiSimplexDoubleMap₂ _) (semiSimplexDoubleMap₁_app _)
    (semiSimplexDoubleMap₂_app _) (semiSimplexDoubleMap₁_app _) (semiSimplexDoubleMap₂_app _)
    _ _ D.hjd D.π₁ D.π₂ D.κ₁ D.κ₂ D.hj₁ D.hj₂ D.hk₁ D.hk₂ D.hd1 D.hd2 D.dπ₁ D.dπ₂
    (squareCellBetaPinned_beta _ _ _ _ _ _ D.hdπ₁β)
    (squareCellBetaPinned_beta _ _ _ _ _ _ D.hdπ₂β) σ₁ σ₂ hσ₁ hσ₂ (eps) D.eπ₁ D.eπ₂ hcell

include hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS in
/-- The two projection composites agree for the chosen paste morphisms and cells of
an augmented Čech homotopy. -/
theorem homotopyPastePsiEq
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf R0))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf RA))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (pasteBm (X := X) (f := f) (A := A) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).Am (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).eAm)))] :
    (ringedToposDerivedPullbackSquareIso.{u + 1} (eps) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).εm idR (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).π₁ (homotopyPasteIso hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).eπ₁).hom.app
          ((unboundedTotalDirectImage (eps)).obj
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        (ringedToposTotalLeftPullback RA
            (pasteBm (X := X) (f := f) (A := A) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).Am (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).eAm) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).π₁).map
          ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        ringedToposCotangentBaseChange.{u + 1} (Ringed dn) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).Fm (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).κ₁ (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).π₁ (homotopyPasteIso hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).dπ₁ =
      (ringedToposDerivedPullbackSquareIso.{u + 1} (eps) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).εm idR (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).π₂ (homotopyPasteIso hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).eπ₂).hom.app
          ((unboundedTotalDirectImage (eps)).obj
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        (ringedToposTotalLeftPullback RA
            (pasteBm (X := X) (f := f) (A := A) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).Am (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).eAm) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).π₂).map
          ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        ringedToposCotangentBaseChange.{u + 1} (Ringed dn) (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).Fm (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).κ₂ (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).π₂ (homotopyPasteIso hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS).dπ₂ := by
  have key := homotopyPaste_of_diagramData hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS
    (motive := fun M I => ∀ [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (pasteBm (X := X) (f := f) (A := A) M.Am M.eAm)))],
      (ringedToposDerivedPullbackSquareIso.{u + 1} (eps) M.εm idR M.π₁ I.eπ₁).hom.app
          ((unboundedTotalDirectImage (eps)).obj
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        (ringedToposTotalLeftPullback RA
            (pasteBm (X := X) (f := f) (A := A) M.Am M.eAm) M.π₁).map
          ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        ringedToposCotangentBaseChange.{u + 1} (Ringed dn) M.Fm M.κ₁ M.π₁ I.dπ₁ =
      (ringedToposDerivedPullbackSquareIso.{u + 1} (eps) M.εm idR M.π₂ I.eπ₂).hom.app
          ((unboundedTotalDirectImage (eps)).obj
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        (ringedToposTotalLeftPullback RA
            (pasteBm (X := X) (f := f) (A := A) M.Am M.eAm) M.π₂).map
          ((derivedPullbackDirectImageAdjunction.{u + 1} R0 RA (eps)).derivedAdj.counit.app
            (ringedToposCotangentComplex.{u + 1} (Ringed dn))) ≫
        ringedToposCotangentBaseChange.{u + 1} (Ringed dn) M.Fm M.κ₂ M.π₂ I.dπ₂)
    (fun D _ => homotopyReindexPsiEq hX hX' hS hS' R1 R2 ℓX hℓX1 D)
  exact key

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
