module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_paste_diagram_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_paste_diagram_data

/-! # What the pinned comparison cells and the paste data say -/

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1


universe v₁ v₂ u₁ u₂ w u

namespace RelativeDmCotangentPresentationMap

/-- The beta formula recorded by a pinned square comparison cell. -/
theorem squareCellBetaPinned_beta {X Y Z X' : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
    (a : X ⟶ Y) (b : Z ⟶ X) (c : X' ⟶ Y) (d : Z ⟶ X') (w : b ≫ a = d ≫ c)
    (e : RingedToposMorphism.Iso
      ((SimplicialSpaceEtaleSite.ringedToposMorphism a
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)).comp
        (SimplicialSpaceEtaleSite.ringedToposMorphism b
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism b)))
      ((SimplicialSpaceEtaleSite.ringedToposMorphism c
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism c)).comp
        (SimplicialSpaceEtaleSite.ringedToposMorphism d
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d))))
    (h : squareCellBetaPinned a b c d w e) :
    e.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso a b) (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology Y) (SimplicialSpaceEtaleSite.topology X)
          (SimplicialSpaceEtaleSite.topology Z)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism b).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (b ≫ a)).1 ≪≫
        eqToIso (congrArg (fun f => (SimplicialSpaceEtaleSite.ringedToposMorphism f
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism f)).geometric.R) w) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso c d) (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology Y) (SimplicialSpaceEtaleSite.topology X')
          (SimplicialSpaceEtaleSite.topology Z)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism c).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d ≫ c)).1).symm :=
  h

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

include hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX
  hAugS in
/-- A property of paste morphisms and cells holds for the chosen ones of an augmented
Čech homotopy if it holds for those read off the chosen factorization data. -/
theorem homotopyPaste_of_diagramData
    (motive : ∀ M : PullbackPasteMorphisms (f := f) (f' := f') (A := A) (B := B) hX hX' hS hS',
      PullbackPasteIsos hX hX' hS hS' R1 R2 M → Prop)
    (H : ∀ D : PullbackPasteDiagramData hX hX' hS hS' R1 R2 ℓX hℓX1,
      motive ⟨D.Am, D.eAm, D.Sm, D.eSm, (eps).comp (Ringed D.π₁), Ringed D.d, Ringed D.π₁,
          Ringed D.π₂, Ringed D.p, Ringed D.κ₁, Ringed D.κ₂, Ringed D.q⟩
        ⟨D.eπ₁, D.eπ₂, D.eℓ, D.dπ₁, D.dπ₂, D.dℓ, D.σP₁, D.σP₂, D.σQ₁, D.σQ₂⟩) :
    motive (homotopyPasteMorphism hX hX' hS hS' R1 R2 ℓX ℓS
        hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS)
      (homotopyPasteIso hX hX' hS hS' R1 R2 ℓX ℓS
        hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS) :=
  H (homotopyPasteDiagramData hX hX' hS hS' R1 R2 ℓX ℓS
    hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX hAugS)

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
