module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Unit
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.HilbertCycleOfClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections_indexed_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_chart_coefficient_base_change.api
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.canonical_cohomology_pullback
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.chartLiftCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.module_pullback_transport
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.square_category.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
public section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
set_option maxRecDepth 4096

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)
theorem obstructionCompatiblePhiOfIdeal_eval
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S) [Smooth q]
    (i₁ : T₁ ⟶ T₁') (b₁ : T₁' ⟶ S)
    (i₂ : T₂ ⟶ T₂') (b₂ : T₂' ⟶ S)
    (a : T₁ ⟶ T₂)
    {X₁ X₂ : AlgSpace.{u}} (c : X₁ ⟶ X₂)
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₁ : f₁ ≫ AlgSpace.ofScheme.map q = π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁))
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f₂ ≫ AlgSpace.ofScheme.map q = π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂))
    (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
    (hcf : c ≫ f₂ = f₁)
    (J₂ : T₂.Modules) (hJ₂ : J₂.IsQuasicoherent)
    (J₁ : T₁.Modules) (hJ₁ : J₁.IsQuasicoherent)
    (mm : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁)
    (φ : (etaleChartAbelianPullbackData X₁ X₂ c).inverseImage.obj ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)) ⟶ ((SheafOfModules.toSheaf (O X₁)).obj (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)))
    (hφchart : ∀ (W : (inverseImageSquareCategory X₁ X₂ c).1)
      (D₂ : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right)),
      φ.hom.app (op W.obj.left)
        (((etaleChartAbelianPullbackData X₁ X₂ c).chartUnit ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂))).app (op W) D₂) =
        obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D₂) :
    etaleChartCoefficientEvaluationCompatibility q a (i₁ ≫ b₁) (i₂ ≫ b₂)
      c π₁ f₁ hf₁ π₂ f₂ hf₂ J₁ hJ₁ J₂ hJ₂ mm φ := by
  rw [etaleChartCoefficientEvaluationCompatibility_iff]
  dsimp only
  intro W
  have hey : AlgSpace.ofScheme.preimage
        (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
      schemeChartToBase W.obj.right (algebraicSpaceStackMap f₂) =
      schemeChartToBase W.obj.left (algebraicSpaceStackMap f₁) :=
    (schemeChartToBase_square_comp_y c W f₂).trans (by rw [hcf])
  have het : AlgSpace.ofScheme.preimage
        (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom) ≫
      schemeChartToBase W.obj.right (algebraicSpaceStackMap π₂) =
      schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁) ≫ a :=
    schemeChartToBase_square_comp_t c W π₁ π₂ a hcπ
  refine ⟨hey, het, ?_⟩
  intro D₂ x
  apply ULift.ext
  rw [hφchart W D₂]
  rw [coefficientChartEquiv_eval_id (i := i₁) (b' := b₁) (q := q)
    (π := π₁) (f := f₁) (hf := hf₁) (J := J₁) (hJ := hJ₁)
    (A := W.obj.left) (D := obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D₂)
    (x := ULift.up (((Scheme.Modules.pullbackComp
      (AlgSpace.ofScheme.preimage
        (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
      (schemeChartToBase W.obj.right (algebraicSpaceStackMap f₂))).hom.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullbackCongr hey).hom.app
        (HodgeAtoms.schemeDifferentialPair q).1).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (AlgSpace.ofScheme.preimage
          (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))).unit.app
        ((Scheme.Modules.pullback
          (schemeChartToBase W.obj.right (algebraicSpaceStackMap f₂))).obj
          (HodgeAtoms.schemeDifferentialPair q).1)).app ⊤ x.down)))]
  rw [coefficientChartEquiv_eval_id (i := i₂) (b' := b₂) (q := q)
    (π := π₂) (f := f₂) (hf := hf₂) (J := J₂) (hJ := hJ₂)
    (A := W.obj.right) (D := D₂) (x := x)]
  have hE₁ : (coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ W.obj.left) (obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D₂) =
      obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D₂ := by
    rw [obstructionCompatibleThetaComp_def]
    exact AddEquiv.apply_symm_apply _ _
  rw [hE₁]
  have hconj := pullback_conj_eval
    (s := AlgSpace.ofScheme.preimage
      (W.obj.left.chart.inv ≫ W.obj.hom ≫ W.obj.right.chart.hom))
    (y₂ := schemeChartToBase W.obj.right (algebraicSpaceStackMap f₂))
    (y₁ := schemeChartToBase W.obj.left (algebraicSpaceStackMap f₁))
    (t₂ := schemeChartToBase W.obj.right (algebraicSpaceStackMap π₂))
    (t₁ := schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁)) (a := a)
    (ey := hey) (et := het)
    (Ω := (HodgeAtoms.schemeDifferentialPair q).1) (J₂ := J₂) (J₁ := J₁)
    (m := mm) (θ₂ := (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) D₂) (x := x.down)
  rw [obstructionCompatiblePsi_def]
  dsimp only
  exact hconj


end HodgeAtoms.Stack
