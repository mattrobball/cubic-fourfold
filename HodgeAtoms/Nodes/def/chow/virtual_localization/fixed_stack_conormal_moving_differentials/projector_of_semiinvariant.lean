module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.weight_of_monomial_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.semiinvariant_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.api

/-!
# The weight projector on the differential of a semi-invariant function, along a square

This is the statement for an arbitrary pair of squares of stacks; the action of a torus is not used.
-/

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The two maps from section pairs to points of the inverse image of a representable agree. -/
theorem dmSectionPairPoint_eq_sectionPairs {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((sectionPairFunctor i hX hF).obj W).obj.obj (op V)) :
    dmSectionPairPoint i hX hF a =
      (sectionPairsToEtaleInverseImage hX hF i W).hom.app (op V) a := by
  rw [dmSectionPairPoint_eq, inverse_image_sheafified_representable_inv,
    sectionPairsToEtaleInverseImage_eq]
  rfl

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {F X S F' X' S' : StackInGroupoids.{u}}

set_option quotPrecheck false in
local notation "Diff(" q "; " hS ", " hX ")" =>
  sheafDifferentialPair (Sheaf.RingedToposMorphism.structureMap
    (inducedEtaleRingedToposMorphism q hS hX))

set_option quotPrecheck false in
/-- The endomorphism of a module given by an endomorphism of the structure sheaf. -/
local notation "act[" m ", " L "]" =>
  CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.leftUnitor L).inv
    (CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.whiskerRight m L)
      (MonoidalCategoryStruct.leftUnitor L).hom)

open scoped Classical in
/-- Let `l` compare the two squares over `f₁` and `f₂`, let `b` be a function on a chart of `X` with
`f₁^# b = z * f₂^# b` and `d z = 0`, and let the endomorphism `m` of the structure sheaf given by the
restriction of `z` correspond to the summand of `ψ` under the projection formula. The projector of
`χ` for `l` sends the pullback of `d b` to itself when `χ = ψ` and to zero otherwise. -/
theorem weightProjectorOfProjFormula_of_semiinvariant (r : ℕ)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hS' : IsDeligneMumford S')
    (i : StackInGroupoids.Hom F X) (f₁ f₂ : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (q : StackInGroupoids.Hom X S) (q' : StackInGroupoids.Hom X' S')
    (c₁ : Cell(F', X; g.vcomp i, i'.vcomp f₁)) (c₂ : Cell(F', X; g.vcomp i, i'.vcomp f₂))
    (φ₁ : (dmModulePullback f₁ hX hX').obj (Diff(q; hS, hX)).1 ⟶ (Diff(q'; hS', hX')).1)
    (φ₂ : (dmModulePullback f₂ hX hX').obj (Diff(q; hS, hX)).1 ⟶ (Diff(q'; hS', hX')).1) [IsIso φ₂]
    (hφ₁ : DmRelativeDifferentialOnSections hS hX hS' hX' q q' f₁ φ₁)
    (hφ₂ : DmRelativeDifferentialOnSections hS hX hS' hX' q q' f₂ φ₂)
    (l : (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1) ⟶
      (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1))
    (hl : l ≫ squarePullbackMap hF hX hF' hX' i f₂ g i' c₂ φ₂ =
      squarePullbackMap hF hX hF' hX' i f₁ g i' c₁ φ₁)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
    (σ : (sectionPairPresheaf i V hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op W))
    (hτ : ∀ W' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor,
      Function.Bijective (fun a : W' ⟶ W => (sectionPairPresheaf g U hF hF').map a.op τ))
    (σ₁ : (sectionPairPresheaf f₁ V hX hX').obj (op V'))
    (σ₂ : (sectionPairPresheaf f₂ V hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf i' V' hX' hF').obj (op W))
    (H₁ : IsSectionPairSquare hF hX hF' hX' i f₁ g i' c₁ σ τ σ₁ τ')
    (H₂ : IsSectionPairSquare hF hX hF' hX' i f₂ g i' c₂ σ τ σ₂ τ')
    (b : (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op V))
    (z : (structureSheafCommRing X'.toSchPseudofunctor).obj.obj (op V'))
    (hz : (Diff(q'; hS', hX')).2.d (X := op V') z = 0)
    (hb : cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism f₁ hX hX').geometric
        (inducedEtaleRingedToposMorphism f₁ hX hX').structureMap
        ((sectionPairsToEtaleInverseImage hX hX' f₁ V).hom.app (op V') σ₁) b =
      z * cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism f₂ hX hX').geometric
        (inducedEtaleRingedToposMorphism f₂ hX hX').structureMap
        ((sectionPairsToEtaleInverseImage hX hX' f₂ V).hom.app (op V') σ₂) b)
    (m : 𝟙_ (Mod(F')) ⟶ 𝟙_ (Mod(F')))
    (hm : m.val.app (op W) (show (ringCatSheaf (structureSheafCommRing
          F'.toSchPseudofunctor)).obj.obj (op W) from 1) =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism i' hX' hF').geometric
        (inducedEtaleRingedToposMorphism i' hX' hF').structureMap
        ((sectionPairsToEtaleInverseImage hX' hF' i' V').hom.app (op W) τ') z)
    (pf : StackProjectionFormulaData g hF hF' (groupAlgebraSheaf F r))
    (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      F.toSchPseudofunctor))) ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1))
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hψ : (MonoidalCategoryStruct.leftUnitor ((dmModulePullback i hX hF).obj
        (Diff(q; hS, hX)).1)).inv ≫ (groupAlgebraCoordIncl F r ψ ▷ _) ≫
          (pf.moduleProjectionIso _ hH).inv =
      (dmModulePullbackAdj g hF hF').homEquiv _ _
        act[m, (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj
          (Diff(q; hS, hX)).1)]) :
    (dmModuleWeightProjectorOfProjFormula r g hF hF' pf _ hH l χ).val.app (op U)
        (dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op V)
            ((Diff(q; hS, hX)).2.d b))) =
      if χ = ψ then dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op V)
            ((Diff(q; hS, hX)).2.d b)) else 0 := by
  rw [isSectionPairSquare_iff] at H₁ H₂
  have h := transpose_app_of_semiinvariant hF hX hS hF' hX' hS' i f₁ f₂ g i' q q' c₁ c₂ φ₁ φ₂ hφ₁ hφ₂
    l hl V U V' W σ τ hτ σ₁ σ₂ τ' H₁ H₂ b z hz hb m hm
  have hs : dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
      (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op V)
        ((Diff(q; hS, hX)).2.d b)) =
      moduleUnitEvaluation (inducedEtaleRingedToposMorphism i hX hF) _
        (dmModulePullbackAdj i hX hF)
        ((sectionPairsToEtaleInverseImage hX hF i V).hom.app (op U) σ)
        ((Diff(q; hS, hX)).2.d b) := by
    rw [dmSectionPairPoint_eq_sectionPairs, dmEvaluateDirectImage_def]
    exact (moduleUnitEvaluation_eq_evaluate (inducedEtaleRingedToposMorphism i hX hF) _
      (dmModulePullbackAdj i hX hF) _ _).symm
  rw [hs]
  exact weightProjectorOfProjFormula_app_monomial r g hF hF' pf _ hH l m ψ χ hψ U _ h

end HodgeAtoms
