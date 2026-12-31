module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_function_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_semiinvariant

/-!
# The weight projector on the differential of a semi-invariant function on a chart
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

/-- Functions on a chart multiply as sections of the structure sheaf. -/
theorem dmChartFunction_mul {Z : StackInGroupoids.{u}}
    (W : SchemeChartEtaleObjectData Z.toSchPseudofunctor) (a b : Γ(W.U, ⊤)) :
    dmChartFunction W (a * b) = dmChartFunction W a * dmChartFunction W b := by
  obtain ⟨ρ, hρ⟩ := exists_dmChartFunction_equiv W
  rw [hρ, hρ, hρ, map_mul]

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
/-- Let `l` compare two squares over maps `f₁` and `f₂` to `X`, and let `h₁`, `h₂` be the maps of chart
schemes under them. Let `b` be a function on the chart of `X` with `h₁^# b = k^# z * h₂^# b` for a
function `z` on the base `T` of `X'`, and let `m`, multiplication by the pullback of `z`, correspond
to the summand of `ψ` under the projection formula. The projector of `χ` for `l` sends the pullback
of `d b` to itself when `χ = ψ` and to zero otherwise. -/
theorem weightProjectorOfProjFormula_chartFunction (r : ℕ)
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f₁ f₂ : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (q : StackInGroupoids.Hom X S) (q' : StackInGroupoids.Hom X' (schemeStack T))
    (c₁ : Cell(F', X; g.vcomp i, i'.vcomp f₁)) (c₂ : Cell(F', X; g.vcomp i, i'.vcomp f₂))
    (φ₁ : (dmModulePullback f₁ hX hX').obj (Diff(q; hS, hX)).1 ⟶ (Diff(q'; schemeStack_isDeligneMumford T, hX')).1)
    (φ₂ : (dmModulePullback f₂ hX hX').obj (Diff(q; hS, hX)).1 ⟶ (Diff(q'; schemeStack_isDeligneMumford T, hX')).1) [IsIso φ₂]
    (hφ₁ : DmRelativeDifferentialOnSections hS hX
      (schemeStack_isDeligneMumford T) hX' q q' f₁ φ₁)
    (hφ₂ : DmRelativeDifferentialOnSections hS hX
      (schemeStack_isDeligneMumford T) hX' q q' f₂ φ₂)
    (l : (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1) ⟶
      (dmModulePullback g hF hF').obj ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1))
    (hl : l ≫ squarePullbackMap hF hX hF' hX' i f₂ g i' c₂ φ₂ =
      squarePullbackMap hF hX hF' hX' i f₁ g i' c₁ φ₁)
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
    (dmModuleWeightProjectorOfProjFormula r g hF hF' pf _ hH l χ).val.app (op U)
        (dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
            ((Diff(q; hS, hX)).2.d (dmChartFunction W b)))) =
      if χ = ψ then dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
            ((Diff(q; hS, hX)).2.d (dmChartFunction W b))) else 0 := by
  refine weightProjectorOfProjFormula_of_semiinvariant r hF hX hS hF' hX'
    (schemeStack_isDeligneMumford T) i f₁ f₂ g i' q q' c₁ c₂ φ₁ φ₂ hφ₁ hφ₂ l hl W.object U WX.object
    WF.object σ τ hτ σ₁ σ₂ τ' H₁ H₂ (dmChartFunction W b) (dmChartFunction WX (k.appTop z))
    (relativeDifferential_chartFunction_eq_zero q' hX' WX k cell z) ?_ m ?_ pf hH ψ χ hψ
  · rw [cotangentPulledBackRingSections_of_chart_hom f₁ hX hX' W WX h₁ σ₁ hσ₁ b,
      cotangentPulledBackRingSections_of_chart_hom f₂ hX hX' W WX h₂ σ₂ hσ₂ b, hb,
      dmChartFunction_mul]
  · rw [cotangentPulledBackRingSections_of_chart_hom i' hX' hF' WX WF h' τ' hτ' (k.appTop z), hm,
      Scheme.Hom.comp_appTop]
    rfl

end HodgeAtoms
