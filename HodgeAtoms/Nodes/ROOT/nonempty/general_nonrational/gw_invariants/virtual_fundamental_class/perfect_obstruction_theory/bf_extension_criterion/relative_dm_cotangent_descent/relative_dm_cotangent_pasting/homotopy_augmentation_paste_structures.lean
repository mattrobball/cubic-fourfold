module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_homotopy_premate_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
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

variable {X S X' S' : StackInGroupoids.{u}}
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f}
  {B : RelativeDmCotangentPresentation f'}


/-- Pure renaming of the total structure sheaf of the strictified double-cover
commutative diagram, intended to be transparent. -/
abbrev pasteBm
    (Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (𝟙 X.toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫ A.source.map)).obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Am n)))) :=
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 X.toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫ A.source.map))
      Am eAm)

/-- Pure renaming of the total structure sheaf of the strictified base double-cover
commutative diagram, intended to be transparent. -/
abbrev pasteTm
    (Sm : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (eSm : ∀ n : SemiSimplexCategoryᵒᵖ,
      Bicategory.Equivalence
        ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
          (𝟙 S.toSchPseudofunctor)
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≫ A.base.map)).obj ⟨n⟩)
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (Spaces.AlgSpace.toPresheaf.obj (Sm n)))) :=
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 S.toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≫ A.base.map))
      Sm eSm)

/-- Intermediate ringed morphisms of one augmented Čech homotopy. -/
structure PullbackPasteMorphisms where
  Am : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}
  eAm : ∀ n : SemiSimplexCategoryᵒᵖ,
    Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 X.toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.source.map A.source.map ≫ A.source.map)).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (Spaces.AlgSpace.toPresheaf.obj (Am n)))
  Sm : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u}
  eSm : ∀ n : SemiSimplexCategoryᵒᵖ,
    Bicategory.Equivalence
      ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 S.toSchPseudofunctor)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} A.base.map A.base.map ≫ A.base.map)).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (Spaces.AlgSpace.toPresheaf.obj (Sm n)))
  εm : RingedToposMorphism R0 (pasteBm (X := X) (f := f) (A := A) Am eAm)
  Fm : RingedToposMorphism (pasteTm (S := S) (f := f) (A := A) Sm eSm)
    (pasteBm (X := X) (f := f) (A := A) Am eAm)
  π₁ : RingedToposMorphism RA (pasteBm (X := X) (f := f) (A := A) Am eAm)
  π₂ : RingedToposMorphism RA (pasteBm (X := X) (f := f) (A := A) Am eAm)
  pℓ : RingedToposMorphism (pasteBm (X := X) (f := f) (A := A) Am eAm) RB
  κ₁ : RingedToposMorphism TA (pasteTm (S := S) (f := f) (A := A) Sm eSm)
  κ₂ : RingedToposMorphism TA (pasteTm (S := S) (f := f) (A := A) Sm eSm)
  qℓ : RingedToposMorphism (pasteTm (S := S) (f := f) (A := A) Sm eSm) TB

variable {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
  {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
variable {e : StackIso X' S (g.vcomp f) (f'.vcomp h)}
variable (R1 R2 : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S')
  A B g h e)

/-- Inverse-image cells of the projection, lift, and chart squares. -/
structure PullbackPasteIsos (M : PullbackPasteMorphisms (f := f) (f' := f') (A := A) (B := B) hX hX' hS hS') where
  eπ₁ : RingedToposMorphism.Iso ((eps).comp M.π₁) ((idR).comp M.εm)
  eπ₂ : RingedToposMorphism.Iso ((eps).comp M.π₂) ((idR).comp M.εm)
  eℓ : RingedToposMorphism.Iso (M.εm.comp M.pℓ) ((eta).comp (eps'))
  dπ₁ : RingedToposMorphism.Iso ((Ringed dn).comp M.π₁) (M.κ₁.comp M.Fm)
  dπ₂ : RingedToposMorphism.Iso ((Ringed dn).comp M.π₂) (M.κ₂.comp M.Fm)
  dℓ : RingedToposMorphism.Iso (M.Fm.comp M.pℓ) (M.qℓ.comp (Ringed dn'))
  σP₁ : RingedToposMorphism.Iso (Ringed pn1) (M.π₁.comp M.pℓ)
  σP₂ : RingedToposMorphism.Iso (Ringed pn2) (M.π₂.comp M.pℓ)
  σQ₁ : RingedToposMorphism.Iso (Ringed qn1) (M.κ₁.comp M.qℓ)
  σQ₂ : RingedToposMorphism.Iso (Ringed qn2) (M.κ₂.comp M.qℓ)

structure PullbackPasteHen1 (M : PullbackPasteMorphisms (f := f) (f' := f') (A := A) (B := B) hX hX' hS hS')
    (I : PullbackPasteIsos hX hX' hS hS' R1 R2 M) : Prop where
  paste :
    ((R1.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose).toGeometricIso.alpha =
      Functor.isoWhiskerLeft (eps).geometric.L I.σP₁.toGeometricIso.alpha ≪≫
        (Functor.associator (eps).geometric.L M.π₁.geometric.L M.pℓ.geometric.L).symm ≪≫
        Functor.isoWhiskerRight I.eπ₁.toGeometricIso.alpha M.pℓ.geometric.L ≪≫
        Functor.associator (idR).geometric.L M.εm.geometric.L M.pℓ.geometric.L ≪≫
        Functor.isoWhiskerLeft (idR).geometric.L I.eℓ.toGeometricIso.alpha ≪≫
        (Functor.associator (idR).geometric.L (eta).geometric.L (eps').geometric.L).symm ≪≫
        Functor.isoWhiskerRight
          (ringedToposIsoSymm (RingedToposMorphism.leftUnitor eta)).toGeometricIso.alpha.symm
          (eps').geometric.L

structure PullbackPasteHen2 (M : PullbackPasteMorphisms (f := f) (f' := f') (A := A) (B := B) hX hX' hS hS')
    (I : PullbackPasteIsos hX hX' hS hS' R1 R2 M) : Prop where
  paste :
    ((R2.totalSquares hX hX' hS hS').2.choose_spec.choose_spec.choose).toGeometricIso.alpha =
      Functor.isoWhiskerLeft (eps).geometric.L I.σP₂.toGeometricIso.alpha ≪≫
        (Functor.associator (eps).geometric.L M.π₂.geometric.L M.pℓ.geometric.L).symm ≪≫
        Functor.isoWhiskerRight I.eπ₂.toGeometricIso.alpha M.pℓ.geometric.L ≪≫
        Functor.associator (idR).geometric.L M.εm.geometric.L M.pℓ.geometric.L ≪≫
        Functor.isoWhiskerLeft (idR).geometric.L I.eℓ.toGeometricIso.alpha ≪≫
        (Functor.associator (idR).geometric.L (eta).geometric.L (eps').geometric.L).symm ≪≫
        Functor.isoWhiskerRight
          (ringedToposIsoSymm (RingedToposMorphism.leftUnitor eta)).toGeometricIso.alpha.symm
          (eps').geometric.L

structure PullbackPasteHcell1 (M : PullbackPasteMorphisms (f := f) (f' := f') (A := A) (B := B) hX hX' hS hS')
    (I : PullbackPasteIsos hX hX' hS hS' R1 R2 M) : Prop where
  paste : RingedToposChartCellPastes
    (R1.totalSquares hX hX' hS hS').1.choose_spec.choose I.dπ₁ I.dℓ I.σP₁ I.σQ₁

structure PullbackPasteHcell2 (M : PullbackPasteMorphisms (f := f) (f' := f') (A := A) (B := B) hX hX' hS hS')
    (I : PullbackPasteIsos hX hX' hS hS' R1 R2 M) : Prop where
  paste : RingedToposChartCellPastes
    (R2.totalSquares hX hX' hS hS').1.choose_spec.choose I.dπ₂ I.dℓ I.σP₂ I.σQ₂

/-- The two augmentation pastes and the two chart pastes, given the morphisms and cells. -/
abbrev PullbackPasteCells
    (M : PullbackPasteMorphisms (f := f) (f' := f') (A := A) (B := B) hX hX' hS hS')
    (I : PullbackPasteIsos hX hX' hS hS' R1 R2 M) : Prop :=
  PullbackPasteHen1 hX hX' hS hS' R1 R2 M I ∧
    PullbackPasteHen2 hX hX' hS hS' R1 R2 M I ∧
      PullbackPasteHcell1 hX hX' hS hS' R1 R2 M I ∧
        PullbackPasteHcell2 hX hX' hS hS' R1 R2 M I


end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
