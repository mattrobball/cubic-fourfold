module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineBaseChangeOnChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianTraceBaseChange

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceLineCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceChartSheafMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceFlatChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceFlatImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.isNormalized.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u v u₁ v₁

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "H₀[" X "]" => DerivedCategory.homologyFunctor (Mod[X]) 0
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

-- The generic descent lemmas below range over arbitrary category-valued pseudofunctors, so
-- they use the shared `TwoCartesianSquare` provider directly rather than the stack-only
-- `IsTwoCartesian` predicate. This subtype records its chosen provider witness and only the
-- apex and projection identifications needed to read that witness as the named boundary maps.
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)


local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

/-- The truncation comparison whose projection induces the identity on degree-zero
cohomology. This gives the passage from the descended sheaf trace to a derived trace. -/
theorem truncationComparisonOfHasDerivedCategory
    {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{v} A] (K : DerivedCategory A) [K.IsLE 0] :
    let t := DerivedCategory.TStructure.t (C := A)
    let H := DerivedCategory.homologyFunctor A 0
    let single := DerivedCategory.singleFunctor A 0
    ∃ e : (t.truncGE 0).obj K ≅ single.obj (H.obj K),
      H.map ((t.truncGEπ 0).app K ≫ e.hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso A 0).hom.app (H.obj K) =
        𝟙 (H.obj K) := by
  dsimp only
  let t := DerivedCategory.TStructure.t (C := A)
  let H := DerivedCategory.homologyFunctor A 0
  let single := DerivedCategory.singleFunctor A 0
  let π := (t.truncGEπ 0).app K
  let T := (t.triangleLTGE 0).obj K
  have hT := t.triangleLTGE_distinguished 0 K
  have hBound : T.obj₁.IsLE (-1) := t.isLE_truncLT_obj K 0 (-1) (by decide)
  have h₀ := DerivedCategory.isZero_of_isLE T.obj₁ (-1) 0 (by decide)
  have h₁ := DerivedCategory.isZero_of_isLE T.obj₁ (-1) 1 (by decide)
  have : Mono (H.map π) :=
    (H.homologySequence_mono_shift_map_mor₂_iff T hT 0).mpr (h₀.eq_of_src _ _)
  have : Epi (H.map π) :=
    (H.homologySequence_epi_shift_map_mor₂_iff T hT 0 1 (by decide)).mpr
      (h₁.eq_of_tgt _ _)
  have : IsIso (H.map π) := isIso_of_mono_of_epi _
  let i := asIso (H.map π)
  obtain ⟨M, ⟨a⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncGE 0).obj K) 0
  let j := DerivedCategory.singleFunctorCompHomologyFunctorIso A 0
  let b : H.obj K ≅ M := i ≪≫ H.mapIso a ≪≫ j.app M
  refine ⟨a ≪≫ single.mapIso b.symm, ?_⟩
  change H.map (π ≫ a.hom ≫ single.map b.inv) ≫ j.hom.app _ = 𝟙 _
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.comp_map, j.hom.naturality b.inv]
  have hb := b.hom_inv_id
  change (H.map π ≫ (H.map a.hom ≫ j.hom.app M)) ≫ b.inv = 𝟙 (H.obj K) at hb
  change H.map π ≫ H.map a.hom ≫ j.hom.app M ≫ b.inv = 𝟙 (H.obj K)
  simpa only [Category.assoc] using hb

/-- For a normalized scheme nodal trace family, a single morphism of
Deligne-Mumford stacks with affine nodal scheme charts admits a nodal trace
descent. -/
theorem nodalTraceDescentExists (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f) :
    Nonempty (NodalTraceDescent f hX hS tr) := by
  obtain ⟨line, chart, hi, hq, hn, hc, hqc, hge, hle⟩ := nodalTraceLineCharts tr htr f hX hS hf
  obtain ⟨e, he⟩ := truncationComparisonOfHasDerivedCategory (nodalLineImage f hX hS line)
  obtain ⟨t, ht⟩ := nodalTraceChartSheafMap tr htr f hX hS hf line chart hi hq hn
    @hc hqc hge hle e he
  let D : NodalTraceData f hX hS tr := {
    hasCharts := hf
    line := line
    invertible := hi
    qc := hq
    normalizedSchemeTrace := htr
    imageQc := hqc
    imageGE := hge
    imageLE := hle
    truncation := e
    normalized := he
    sheafTrace := t
    chart := chart
    normalizedChart := fun U => NodalTraceChartComparison.isNormalized_of_parts (hn U).1 (hn U).2 (ht U) }
  have hflat := @nodalTraceFlatImage tr htr X S f hX hS hf D @hc
  exact ⟨{
    data := D
    sheafTraceOnFlatChart := nodalTraceFlatChart tr htr f hX hS hf D
    lineCompatibility := @hc
    flatCompatibility := @hflat
    unique := nodalTraceDataUnique tr htr f hX hS hf D @hc @hflat }⟩

end HodgeAtoms
