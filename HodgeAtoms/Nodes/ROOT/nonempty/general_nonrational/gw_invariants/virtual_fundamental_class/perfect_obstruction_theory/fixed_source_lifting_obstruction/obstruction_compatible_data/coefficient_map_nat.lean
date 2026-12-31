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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_restrict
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
theorem obstructionCompatibleChartEquiv₂_restrict
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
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
    {W' W : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W)
    (D : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right)) :
    (coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W'.obj.right) (((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.map (β.hom.right.op) D) =
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₂).toSchPseudofunctor Y
          (op W.obj.right) (op W'.obj.right) (β.hom.right.op) (ofPresheafHom f₂.hom))).inv.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullbackComp
        (AlgSpace.ofScheme.preimage
          (W'.obj.right.chart.inv ≫ β.hom.right.hom.φ ≫ W.obj.right.chart.hom))
        (schemeChartToBase W.obj.right (algebraicSpaceStackMap f₂))).inv.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullback
        (AlgSpace.ofScheme.preimage
          (W'.obj.right.chart.inv ≫ β.hom.right.hom.φ ≫ W.obj.right.chart.hom))).map
        ((coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ W.obj.right) D) ≫
      (Scheme.Modules.pullbackComp
        (AlgSpace.ofScheme.preimage
          (W'.obj.right.chart.inv ≫ β.hom.right.hom.φ ≫ W.obj.right.chart.hom))
        (schemeChartToBase W.obj.right (algebraicSpaceStackMap π₂))).hom.app J₂ ≫
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₂).toSchPseudofunctor T₂
          (op W.obj.right) (op W'.obj.right) (β.hom.right.op) (ofPresheafHom π₂.hom))).hom.app J₂ := by
  exact chartCoefficient_restrict i₂ b₂ q π₂ f₂ hf₂ J₂ hJ₂ β.hom.right
    (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₂).toSchPseudofunctor Y
      (op W.obj.right) (op W'.obj.right) (β.hom.right.op) (ofPresheafHom f₂.hom))
    (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₂).toSchPseudofunctor T₂
      (op W.obj.right) (op W'.obj.right) (β.hom.right.op) (ofPresheafHom π₂.hom)) D

theorem obstructionCompatibleChartEquiv₁_restrict
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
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
    {W' W : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W)
    (D : ((SheafOfModules.toSheaf (O X₁)).obj (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)).obj.obj (op W.obj.left)) :
    (coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ W'.obj.left) (((SheafOfModules.toSheaf (O X₁)).obj (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)).obj.map (β.hom.left.op) D) =
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor Y
          (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom f₁.hom))).inv.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullbackComp
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))
        (schemeChartToBase W.obj.left (algebraicSpaceStackMap f₁))).inv.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullback
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))).map
        ((coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ W.obj.left) D) ≫
      (Scheme.Modules.pullbackComp
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))
        (schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁))).hom.app J₁ ≫
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor T₁
          (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom π₁.hom))).hom.app J₁ := by
  exact chartCoefficient_restrict i₁ b₁ q π₁ f₁ hf₁ J₁ hJ₁ β.hom.left
    (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor Y
      (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom f₁.hom))
    (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor T₁
      (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom π₁.hom)) D

theorem obstructionCompatiblePsi_restrict
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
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
    {W' W : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W)
    (D : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right)) :
    obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W'
      (((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂
        (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.map (β.hom.right.op) D) =
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor Y
          (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom f₁.hom))).inv.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullbackComp
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))
        (schemeChartToBase W.obj.left (algebraicSpaceStackMap f₁))).inv.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullback
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))).map
        (obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
          (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
          (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D) ≫
      (Scheme.Modules.pullbackComp
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))
        (schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁))).hom.app J₁ ≫
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor T₁
          (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom π₁.hom))).hom.app J₁ := by
  let sOf := fun (V : (inverseImageSquareCategory X₁ X₂ c).1) =>
    AlgSpace.ofScheme.preimage
      (V.obj.left.chart.inv ≫ V.obj.hom ≫ V.obj.right.chart.hom)
  let y₁Of := fun (V : (inverseImageSquareCategory X₁ X₂ c).1) =>
    schemeChartToBase V.obj.left (algebraicSpaceStackMap f₁)
  let y₂Of := fun (V : (inverseImageSquareCategory X₁ X₂ c).1) =>
    schemeChartToBase V.obj.right (algebraicSpaceStackMap f₂)
  let t₁Of := fun (V : (inverseImageSquareCategory X₁ X₂ c).1) =>
    schemeChartToBase V.obj.left (algebraicSpaceStackMap π₁)
  let t₂Of := fun (V : (inverseImageSquareCategory X₁ X₂ c).1) =>
    schemeChartToBase V.obj.right (algebraicSpaceStackMap π₂)
  let u₁ : W'.obj.left.U ⟶ W.obj.left.U :=
    AlgSpace.ofScheme.preimage
      (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom)
  let u₂ : W'.obj.right.U ⟶ W.obj.right.U :=
    AlgSpace.ofScheme.preimage
      (W'.obj.right.chart.inv ≫ β.hom.right.hom.φ ≫ W.obj.right.chart.hom)
  have hu : u₁ ≫ sOf W = sOf W' ≫ u₂ :=
    inverseImageSquareMap_comp_chartMap c β
  have ha₁ : u₁ ≫ y₁Of W = y₁Of W' :=
    chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor Y
      (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom f₁.hom)
  have ha₂ : u₂ ≫ y₂Of W = y₂Of W' :=
    chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₂).toSchPseudofunctor Y
      (op W.obj.right) (op W'.obj.right) (β.hom.right.op) (ofPresheafHom f₂.hom)
  have ht₁ : u₁ ≫ t₁Of W = t₁Of W' :=
    chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor T₁
      (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom π₁.hom)
  have ht₂ : u₂ ≫ t₂Of W = t₂Of W' :=
    chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₂).toSchPseudofunctor T₂
      (op W.obj.right) (op W'.obj.right) (β.hom.right.op) (ofPresheafHom π₂.hom)
  have hE₂ := obstructionCompatibleChartEquiv₂_restrict (q := q) (i₁ := i₁) (b₁ := b₁)
    (i₂ := i₂) (b₂ := b₂) (a := a)
    (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
    (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) β D
  have heyW : sOf W ≫ y₂Of W = y₁Of W :=
    (schemeChartToBase_square_comp_y c W f₂).trans (by rw [hcf])
  have heyW' : sOf W' ≫ y₂Of W' = y₁Of W' :=
    (schemeChartToBase_square_comp_y c W' f₂).trans (by rw [hcf])
  have hetW : sOf W ≫ t₂Of W = t₁Of W ≫ a :=
    schemeChartToBase_square_comp_t c W π₁ π₂ a hcπ
  have hetW' : sOf W' ≫ t₂Of W' = t₁Of W' ≫ a :=
    schemeChartToBase_square_comp_t c W' π₁ π₂ a hcπ
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  rw [obstructionCompatiblePsi_eq_chartPullbackTransport]
  rw [obstructionCompatiblePsi_eq_chartPullbackTransport]
  rw [hE₂]
  apply chartPullbackTransport_transport
    (s := sOf W') (s' := sOf W) (u₁ := u₁) (u₂ := u₂) (hu := hu)
    (y₂ := y₂Of W') (y₂' := y₂Of W) (y₁' := y₁Of W) (y₁ := y₁Of W')
    (ey' := heyW) (ey := heyW') (hu₁y := ha₁) (hu₂y := ha₂)
    (t₂ := t₂Of W') (t₂' := t₂Of W) (t₁' := t₁Of W) (t₁ := t₁Of W')
    (a := a) (et' := hetW) (et := hetW') (hu₁t := ht₁) (hu₂t := ht₂)
    (Ω := Ω) (J₂ := J₂) (J₁ := J₁) (mm := mm)

theorem obstructionCompatibleThetaComp_naturality
    {S Y T₁ T₁' T₂ T₂' : Scheme.{u}}
    (q : Y ⟶ S)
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
    {W' W : (inverseImageSquareCategory X₁ X₂ c).1} (β : W' ⟶ W)
    (D : ((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.obj (op W.obj.right)) :
    obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W' (((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.map (β.hom.right.op) D) =
      ((SheafOfModules.toSheaf (O X₁)).obj (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)).obj.map (β.hom.left.op) (obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D) := by
  let E₂W := fun (V : (inverseImageSquareCategory X₁ X₂ c).1) =>
    coefficientChartEquiv q (i₂ ≫ b₂) J₂ hJ₂ X₂
      (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂ V.obj.right
  let E₁W := fun (V : (inverseImageSquareCategory X₁ X₂ c).1) =>
    coefficientChartEquiv q (i₁ ≫ b₁) J₁ hJ₁ X₁
      (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁ V.obj.left
  apply (E₁W W').injective
  have hL : E₁W W' (obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W' (((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.map (β.hom.right.op) D)) =
      obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W' (((SheafOfModules.toSheaf (O X₂)).obj (coefficientSheaf q (i₂ ≫ b₂) J₂ hJ₂ X₂ (π₂ ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂)) π₂ rfl f₂ hf₂)).obj.map (β.hom.right.op) D) := by
    rw [obstructionCompatibleThetaComp_def]
    exact AddEquiv.apply_symm_apply (E₁W W') _
  have hR : E₁W W' (((SheafOfModules.toSheaf (O X₁)).obj (coefficientSheaf q (i₁ ≫ b₁) J₁ hJ₁ X₁ (π₁ ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁)) π₁ rfl f₁ hf₁)).obj.map (β.hom.left.op) (obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D)) =
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor Y
          (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom f₁.hom))).inv.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullbackComp
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))
        (schemeChartToBase W.obj.left (algebraicSpaceStackMap f₁))).inv.app
        (HodgeAtoms.schemeDifferentialPair q).1 ≫
      (Scheme.Modules.pullback
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))).map
        (E₁W W (obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D)) ≫
      (Scheme.Modules.pullbackComp
        (AlgSpace.ofScheme.preimage
          (W'.obj.left.chart.inv ≫ β.hom.left.hom.φ ≫ W.obj.left.chart.hom))
        (schemeChartToBase W.obj.left (algebraicSpaceStackMap π₁))).hom.app J₁ ≫
      (Scheme.Modules.pullbackCongr
        (chartRealizationRestrictionBaseCompatibility (ofAlgSpace X₁).toSchPseudofunctor T₁
          (op W.obj.left) (op W'.obj.left) (β.hom.left.op) (ofPresheafHom π₁.hom))).hom.app J₁ :=
    obstructionCompatibleChartEquiv₁_restrict (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) β (obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D)
  have hE₁ : E₁W W (obstructionCompatibleThetaComp (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D) = obstructionCompatiblePsi (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) W D := by
    rw [obstructionCompatibleThetaComp_def]
    exact AddEquiv.apply_symm_apply (E₁W W) _
  have hP := obstructionCompatiblePsi_restrict (q := q) (i₁ := i₁) (b₁ := b₁) (i₂ := i₂) (b₂ := b₂) (a := a)
      (c := c) (π₁ := π₁) (f₁ := f₁) (hf₁ := hf₁) (π₂ := π₂) (f₂ := f₂) (hf₂ := hf₂)
      (hcπ := hcπ) (hcf := hcf) (J₂ := J₂) (hJ₂ := hJ₂) (J₁ := J₁) (hJ₁ := hJ₁) (mm := mm) (W := W) (W' := W') β D
  rw [hL, hR, hE₁]
  exact hP


end HodgeAtoms.Stack
