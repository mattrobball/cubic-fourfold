module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_on_chart_functions

/-!
# The weight projector of a descended isomorphism on the differential of a chart function
-/

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {F X S F' X' : StackInGroupoids.{u}} {T : Scheme.{u}}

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
/-- Let `p` and `a` identify the pullbacks along `f₁` and `f₂` of the differentials of `X` with the
differentials of `X'`, and let `b` be a function on the chart of `X` with `h₁^# b = k^# z * h₂^# b`
for a function `z` on the base `T` of `X'` which corresponds to the summand of `ψ`. The projector of
`χ` for the isomorphism descended from `p` and `a` sends the pullback of `d b` to itself when
`χ = ψ` and to zero otherwise. -/
theorem weightProjectorOfProjFormula_descentIso_chartFunction (r : ℕ)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f₁ f₂ : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (q : StackInGroupoids.Hom X S) (q' : StackInGroupoids.Hom X' (schemeStack T))
    (c₁ : Cell(F', X; g.vcomp i, i'.vcomp f₁)) (c₂ : Cell(F', X; g.vcomp i, i'.vcomp f₂))
    (p : (dmModulePullback f₁ hX hX').obj (Diff(q; hS, hX)).1 ≅
      (Diff(q'; schemeStack_isDeligneMumford T, hX')).1)
    (a : (dmModulePullback f₂ hX hX').obj (Diff(q; hS, hX)).1 ≅
      (Diff(q'; schemeStack_isDeligneMumford T, hX')).1)
    (hp : DmRelativeDifferentialOnSections hS hX
      (schemeStack_isDeligneMumford T) hX' q q' f₁ p.hom)
    (ha : DmRelativeDifferentialOnSections hS hX
      (schemeStack_isDeligneMumford T) hX' q q' f₂ a.hom)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (WX : SchemeChartEtaleObjectData X'.toSchPseudofunctor)
    (WF : SchemeChartEtaleObjectData F'.toSchPseudofunctor)
    (σ : (sectionPairPresheaf i W.object hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op WF.object))
    (hτ : ∀ W' : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor,
      Function.Bijective (fun a : W' ⟶ WF.object => (sectionPairPresheaf g U hF hF').map a.op τ))
    (σ₁ : (sectionPairPresheaf f₁ W.object hX hX').obj (op WX.object))
    (σ₂ : (sectionPairPresheaf f₂ W.object hX hX').obj (op WX.object))
    (τ' : (sectionPairPresheaf i' WX.object hX' hF').obj (op WF.object))
    (H₁ : IsSectionPairSquare hF hX hF' hX' i f₁ g i' c₁ σ τ σ₁ τ')
    (H₂ : IsSectionPairSquare hF hX hF' hX' i f₂ g i' c₂ σ τ σ₂ τ')
    (h₁ h₂ : WX.U ⟶ W.U) (h' : WF.U ⟶ WX.U) (k : WX.U ⟶ T)
    (hσ₁ : σ₁.1 = WX.chart.hom ≫ AlgSpace.ofScheme.map h₁ ≫ W.chart.inv)
    (hσ₂ : σ₂.1 = WX.chart.hom ≫ AlgSpace.ofScheme.map h₂ ≫ W.chart.inv)
    (hτ' : τ'.1 = WF.chart.hom ≫ AlgSpace.ofScheme.map h' ≫ WX.chart.inv)
    (cell : Cell(ofAlgSpace WX.object.V, schemeStack T; WX.object.v.vcomp q',
      ofPresheafHom (WX.chart.hom.hom ≫ yoneda.map k)))
    (b : Γ(W.U, ⊤)) (z : Γ(T, ⊤))
    (hb : h₁.appTop b = k.appTop z * h₂.appTop b)
    (m : 𝟙_ (Mod(F')) ⟶ 𝟙_ (Mod(F')))
    (hm : m.val.app (op WF.object) (show (ringCatSheaf (structureSheafCommRing
          F'.toSchPseudofunctor)).obj.obj (op WF.object) from 1) =
      dmChartFunction WF ((h' ≫ k).appTop z))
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
    (dmModuleWeightProjectorOfProjFormula r g hF hF' pf _ hH
      (fixedModuleDescentIso i i' f₁ f₂ g g c₁ c₂ hX hF hX' hF' (Diff(q; hS, hX)).1
        (p ≪≫ a.symm)).hom χ).val.app (op U)
        (dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
            ((Diff(q; hS, hX)).2.d (dmChartFunction W b)))) =
      if χ = ψ then dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
            ((Diff(q; hS, hX)).2.d (dmChartFunction W b))) else 0 := by
  exact weightProjectorOfProjFormula_chartFunction r hF hX hS hF' hX' i f₁ f₂ g i' q q' c₁ c₂ p.hom
    a.hom hp ha _ (fixedModuleDescentIso_hom_comp_squarePullbackMap hF hX hF' hX' i i' f₁ f₂ g g c₁
      c₂ p a) W U WX WF σ τ hτ σ₁ σ₂ τ' H₁ H₂ h₁ h₂ h' k hσ₁ hσ₂ hτ' cell b z hb m hm pf hH ψ χ hψ

end HodgeAtoms
