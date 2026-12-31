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
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.unit_evaluation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.square_section_pairs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.semiinvariant_differential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_semiinvariant
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_function_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.weight_of_monomial_section
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_coefficient.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api

/-!
# The weight projector on a function whose differential is semi-invariant along the fixed locus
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

open scoped Classical in
/-- Let `p` and `a` identify the pullbacks along `f₁` and `f₂` of the differentials of `X` with the
differentials of `X'`, let `pf` be a projection formula along `g` which carries the summand of each
character `ψ` to multiplication by `m ψ`, and let `b` be a function on the chart of `X` such that the
restrictions to `F'` of `d (h₁^# b)` and `d (h₂^# b)` differ by the factor `m ψ`. The projector of `χ`
for the isomorphism descended from `p` and `a` sends the pullback of `d b` to itself when `χ = ψ` and
to zero otherwise. -/
theorem weightProjectorOfMatches_descentIso_of_evaluation (r : ℕ)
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
    (h₁ h₂ : WX.U ⟶ W.U)
    (hσ₁ : σ₁.1 = WX.chart.hom ≫ AlgSpace.ofScheme.map h₁ ≫ W.chart.inv)
    (hσ₂ : σ₂.1 = WX.chart.hom ≫ AlgSpace.ofScheme.map h₂ ≫ W.chart.inv)
    (b : Γ(W.U, ⊤)) (w : Γ(WF.U, ⊤))
    (hw : moduleUnitEvaluation (inducedEtaleRingedToposMorphism i' hX' hF') _
        (dmModulePullbackAdj i' hX' hF')
        ((sectionPairsToEtaleInverseImage hX' hF' i' WX.object).hom.app (op WF.object) τ')
        ((Diff(q'; schemeStack_isDeligneMumford T, hX')).2.d (X := op WX.object)
          (dmChartFunction WX (h₁.appTop b))) =
      (show (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor)).obj.obj (op WF.object) from
        dmChartFunction WF w) •
      moduleUnitEvaluation (inducedEtaleRingedToposMorphism i' hX' hF') _
        (dmModulePullbackAdj i' hX' hF')
        ((sectionPairsToEtaleInverseImage hX' hF' i' WX.object).hom.app (op WF.object) τ')
        ((Diff(q'; schemeStack_isDeligneMumford T, hX')).2.d (X := op WX.object)
          (dmChartFunction WX (h₂.appTop b))))
    (m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor))))
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hm : (m ψ).val.app (op WF.object) (show (ringCatSheaf (structureSheafCommRing
          F'.toSchPseudofunctor)).obj.obj (op WF.object) from 1) = dmChartFunction WF w)
    (pf : StackProjectionFormulaData g hF hF' (groupAlgebraSheaf F r))
    (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      F.toSchPseudofunctor))) ((dmModulePullback i hX hF).obj (Diff(q; hS, hX)).1))
    (hpf : ProjectionFormulaMatches r g hF hF' pf m) :
    (dmModuleWeightProjectorOfProjFormula r g hF hF' pf _ hH
      (fixedModuleDescentIso i i' f₁ f₂ g g c₁ c₂ hX hF hX' hF' (Diff(q; hS, hX)).1
        (p ≪≫ a.symm)).hom χ).val.app (op U)
        (dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
            ((Diff(q; hS, hX)).2.d (dmChartFunction W b)))) =
      if χ = ψ then dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
          (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
            ((Diff(q; hS, hX)).2.d (dmChartFunction W b))) else 0 := by
  rw [isSectionPairSquare_iff] at H₁ H₂
  have hpb₁ := cotangentPulledBackRingSections_of_chart_hom f₁ hX hX' W WX h₁ σ₁ hσ₁ b
  have hpb₂ := cotangentPulledBackRingSections_of_chart_hom f₂ hX hX' W WX h₂ σ₂ hσ₂ b
  rw [← hpb₁, ← hpb₂] at hw
  have h := transpose_app_of_evaluation_eq hF hX hS hF' hX' (schemeStack_isDeligneMumford T) i f₁ f₂ g i'
    q q' c₁ c₂ p.hom a.hom hp ha _ (fixedModuleDescentIso_hom_comp_squarePullbackMap hF hX hF' hX' i i'
      f₁ f₂ g g c₁ c₂ p a) W.object U WX.object WF.object σ τ hτ σ₁ σ₂ τ' H₁ H₂ (dmChartFunction W b)
    (dmChartFunction WF w) hw (m ψ) hm
  have hs : dmEvaluateDirectImage i hX hF _ (dmSectionPairPoint i hX hF σ)
      (((dmModulePullbackAdj i hX hF).unit.app (Diff(q; hS, hX)).1).val.app (op W.object)
        ((Diff(q; hS, hX)).2.d (dmChartFunction W b))) =
      moduleUnitEvaluation (inducedEtaleRingedToposMorphism i hX hF) _
        (dmModulePullbackAdj i hX hF)
        ((sectionPairsToEtaleInverseImage hX hF i W.object).hom.app (op U) σ)
        ((Diff(q; hS, hX)).2.d (dmChartFunction W b)) := by
    rw [dmSectionPairPoint_eq_sectionPairs, dmEvaluateDirectImage_def]
    exact (moduleUnitEvaluation_eq_evaluate (inducedEtaleRingedToposMorphism i hX hF) _
      (dmModulePullbackAdj i hX hF) _ _).symm
  rw [hs]
  exact weightProjectorOfProjFormula_app_monomial r g hF hF' pf _ hH _ (m ψ) ψ χ
    (hpf.incl_comp_inv _ hH ψ) U _ h

end HodgeAtoms
