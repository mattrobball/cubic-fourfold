module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_homotopy_premate_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_homotopy_diagram_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_cech_double_cover_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_comp_iso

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

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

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
variable (ℓX : (schemeStack B.source.U).toSchPseudofunctor ⟶
    (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor)
variable (ℓS : (schemeStack B.base.U).toSchPseudofunctor ⟶
    (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor)
variable (hℓX1 : ℓX ≫ TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map =
    SchemeMap R1.sourceMap)
  (hℓX2 : ℓX ≫ TauCeti.Stack.twoFiberProduct.snd A.source.map A.source.map =
    SchemeMap R2.sourceMap)
  (hℓS1 : ℓS ≫ TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map =
    SchemeMap R1.baseMap)
  (hℓS2 : ℓS ≫ TauCeti.Stack.twoFiberProduct.snd A.base.map A.base.map =
    SchemeMap R2.baseMap)
variable (cA : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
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
include hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2 cA hcA1 hcA2 hcAcompat hchart hAugX
  hAugS in
/-- Existence of algebraic-space models and intermediate ringed-topos factorization morphisms
for the Čech nerves of the 2-fibre-product covers `wX : U_A ×_X U_A ⟶ X` and
`wS : V_A ×_S V_A ⟶ S`. In the pullback convention of `RingedToposMorphism`, the two
projections toward `A` induce `π₁, π₂ : RA → Bm` and `κ₁, κ₂ : TA → Tm` (over `idR` and
`id_S`), and the common lifts `ℓX, ℓS` from `B` into the 2-fibre products induce
`pℓ : Bm → RB` and `qℓ : Tm → TB` (over `eta` and `h`), with intermediate augmentation
`εm : R0 → Bm` and intermediate chart `Fm : Tm → Bm` (from `cA`), factoring `pnᵢ` as
`πᵢ.comp pℓ` and `qnᵢ` as `κᵢ.comp qℓ` compatibly with augmentations and charts. -/
@[blueprint "relative_dm_cotangent_homotopy_intermediate_morphisms"]
theorem intermediateMorphisms_exists :
    let RA := SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) A.source n).1.2))
    let RB := SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (𝟙 X'.toSchPseudofunctor) B.source.map)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable X') B.source n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
          (stackIdentity_isRepresentable X') B.source n).1.2))
    let TA := SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (𝟙 S.toSchPseudofunctor) A.base.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
          (stackIdentity_isRepresentable S) A.base n).1.2))
    let TB := SimplicialSpaceEtaleSite.structureSheaf (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (𝟙 S'.toSchPseudofunctor) B.base.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS' (𝟙 S'.toSchPseudofunctor)
          (stackIdentity_isRepresentable S') B.base n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS' (𝟙 S'.toSchPseudofunctor)
          (stackIdentity_isRepresentable S') B.base n).1.2))
    let wX : (twoFibreProductStack A.source.map A.source.map).toSchPseudofunctor ⟶
        X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst A.source.map A.source.map ≫ A.source.map
    let wS : (twoFibreProductStack A.base.map A.base.map).toSchPseudofunctor ⟶
        S.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst A.base.map A.base.map ≫ A.base.map
    ∃ (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
      (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
        Bicategory.Equivalence
          ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (𝟙 X.toSchPseudofunctor) wX).obj ⟨n⟩)
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
            (Spaces.AlgSpace.toPresheaf.obj (Am n))))
      (Sm : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
      (eSm : ∀ n : SemiSimplexCategoryᵒᵖ,
        Bicategory.Equivalence
          ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (𝟙 S.toSchPseudofunctor) wS).obj ⟨n⟩)
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
            (Spaces.AlgSpace.toPresheaf.obj (Sm n)))),
      let Bm := SimplicialSpaceEtaleSite.structureSheaf
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (𝟙 X.toSchPseudofunctor) wX) Am eAm)
      let Tm := SimplicialSpaceEtaleSite.structureSheaf
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
            (𝟙 S.toSchPseudofunctor) wS) Sm eSm)
      ∃ (εm : RingedToposMorphism R0 Bm) (Fm : RingedToposMorphism Tm Bm)
        (π₁ π₂ : RingedToposMorphism RA Bm) (pℓ : RingedToposMorphism Bm RB)
        (κ₁ κ₂ : RingedToposMorphism TA Tm) (qℓ : RingedToposMorphism Tm TB),
        Nonempty (RingedToposMorphism.Iso ((eps).comp π₁) ((idR).comp εm)) ∧
        Nonempty (RingedToposMorphism.Iso ((eps).comp π₂) ((idR).comp εm)) ∧
        Nonempty (RingedToposMorphism.Iso (εm.comp pℓ) ((eta).comp eps')) ∧
        Nonempty (RingedToposMorphism.Iso (Ringed pn1) (π₁.comp pℓ)) ∧
        Nonempty (RingedToposMorphism.Iso (Ringed pn2) (π₂.comp pℓ)) ∧
        Nonempty (RingedToposMorphism.Iso (Ringed qn1) (κ₁.comp qℓ)) ∧
        Nonempty (RingedToposMorphism.Iso (Ringed qn2) (κ₂.comp qℓ)) ∧
        Nonempty (RingedToposMorphism.Iso ((Ringed dn).comp π₁) (κ₁.comp Fm)) ∧
        Nonempty (RingedToposMorphism.Iso ((Ringed dn).comp π₂) (κ₂.comp Fm)) ∧
        Nonempty (RingedToposMorphism.Iso (Fm.comp pℓ) (qℓ.comp (Ringed dn'))) := by
  intro RA RB TA TB wX wS
  obtain ⟨Am, ⟨eAm⟩⟩ := relativeCechDoubleCoverModels hX.isAlgebraicStack A.source
  obtain ⟨Sm, ⟨eSm⟩⟩ := relativeCechDoubleCoverModels hS A.base
  obtain ⟨π₁, π₂, p, κ₁, κ₂, q, d, pt₁, pt₂, ptp, hp₁, hp₂, hq₁, hq₂, hd₁, hd₂, hdp, _, _, _, _, _⟩ :=
    homotopyDiagramMaps_exists hX hX' hS hS' R1 R2 ℓX ℓS hℓX1 hℓX2 hℓS1 hℓS2
      cA hcA1 hcA2 hcAcompat hchart hAugX hAugS Am eAm Sm eSm
  obtain ⟨εm, hε₁, hε₂, hεp⟩ :=
    relativeCechDoubleCoverAugmentation_exists hX hX' A.source B.source g ℓX
      (SchemeMap R1.sourceMap) hℓX1 R1.sourceComm Am eAm π₁ π₂ p pt₁ pt₂ ptp
  refine ⟨Am, eAm, Sm, eSm, ?_⟩
  intro Bm Tm
  refine ⟨εm, Ringed d, Ringed π₁, Ringed π₂, Ringed p, Ringed κ₁,
    Ringed κ₂, Ringed q, hε₁, hε₂, hεp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨cmp, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso π₁ p pn1 hp₁
    exact ⟨cmp⟩
  · obtain ⟨cmp, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso π₂ p pn2 hp₂
    exact ⟨cmp⟩
  · obtain ⟨cmp, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso κ₁ q qn1 hq₁
    exact ⟨cmp⟩
  · obtain ⟨cmp, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_comp_iso κ₂ q qn2 hq₂
    exact ⟨cmp⟩
  · obtain ⟨cmp, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso dn π₁ κ₁ d hd₁
    exact ⟨cmp⟩
  · obtain ⟨cmp, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso dn π₂ κ₂ d hd₂
    exact ⟨cmp⟩
  · obtain ⟨cmp, _⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso d p q dn' hdp
    exact ⟨cmp⟩

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
