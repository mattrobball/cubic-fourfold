module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁ w

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

theorem nodalTwoSingleCompEq {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {hX : IsDeligneMumford X}
    (W : NodalSchemeChart f) (hC : IsDeligneMumford (schemeStack W.curve))
    (tC : StackInGroupoids.Hom (schemeStack W.curve) X)
    (κ : Cell(schemeStack W.curve, X; W.toCurve, tC)) (ω : Mod[X]) :
    (dmEtaleDerivedTwoMorphism hX (hC) κ).hom.app
        ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj ω) ≫
      ringedToposSinglePullbackComparison E[tC, hX, hC] (-1) ω =
    ringedToposSinglePullbackComparison E[W.toCurve, hX, hC] (-1) ω ≫
      (DerivedCategory.singleFunctor (Mod[schemeStack W.curve]) (-1)).map
        ((etaleModuleTwoIso κ hX (hC)).hom.app ω) := by
  letI : (Sheaf.modulePullback (Oet[X]) (Oet[schemeStack W.curve])
      E[W.toCurve, hX, hC]).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[schemeStack W.curve])
      E[W.toCurve, hX, hC]).choose
  letI : ((Sheaf.modulePullback (Oet[X]) (Oet[schemeStack W.curve])
      E[W.toCurve, hX, hC]).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X])
      (Oet[schemeStack W.curve]) E[W.toCurve, hX, hC]).choose_spec.2
  letI : (Sheaf.modulePullback (Oet[X]) (Oet[schemeStack W.curve])
      E[tC, hX, hC]).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X]) (Oet[schemeStack W.curve])
      E[tC, hX, hC]).choose
  letI : ((Sheaf.modulePullback (Oet[X]) (Oet[schemeStack W.curve])
      E[tC, hX, hC]).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Oet[X])
      (Oet[schemeStack W.curve]) E[tC, hX, hC]).choose_spec.2
  have hraw := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two
    (etaleRingedToposTwoCellIso hX (hC) κ) (-1) ω
    (𝟙 ((P(E[tC, hX, hC])).obj ω))
  have hraw' : (dmEtaleDerivedTwoMorphism hX (hC) κ).hom.app
        ((DerivedCategory.singleFunctor (Mod[X]) (-1)).obj ω) ≫
      ringedToposSinglePullbackComparison E[tC, hX, hC] (-1) ω ≫
        (DerivedCategory.singleFunctor (Mod[schemeStack W.curve]) (-1)).map
          (𝟙 ((P(E[tC, hX, hC])).obj ω)) =
    ringedToposSinglePullbackComparison E[W.toCurve, hX, hC] (-1) ω ≫
      (DerivedCategory.singleFunctor (Mod[schemeStack W.curve]) (-1)).map
        ((etaleModuleTwoIso κ hX (hC)).hom.app ω ≫
          𝟙 ((P(E[tC, hX, hC])).obj ω)) := by
    rw [dmEtaleDerivedTwoMorphism_eq hX (hC) κ, etaleModuleTwoIso_eq κ hX hC]
    exact hraw
  simpa only [Functor.map_comp, CategoryTheory.Functor.map_id,
    Category.comp_id, Category.id_comp] using hraw'

end HodgeAtoms
