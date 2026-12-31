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

import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopDegreePullbackNaturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRefinementEquation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalChartMapLocality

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


local notation "Unit[" X "]" => Functor.obj (Single[X]) (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

/-- Given an invertible quasi-coherent module with normalized shifted line and image comparisons, shifted line compatibility on refinements, quasi-coherent image cohomology in degrees minus one and zero only and a truncation comparison inducing the identity in degree zero, there exists a sheaf trace on degree-zero cohomology whose induced derived trace transports to the prescribed trace on each scheme chart. -/
theorem nodalTraceChartSheafMap (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    (line : Mod[X])
    (chart : ∀ U : NodalSchemeChart f, NodalTraceChartComparison (hX := hX) (hS := hS) line U)
    (hi : TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Oet[X])) line)
    (hq : SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[X])) line)
    (hn : ∀ U, (chart U).normalizedLine ∧ (chart U).normalizedImage)
    (hc : ∀ {U V} (r : NodalChartRefinement U V), r.lineCompatibility (chart U) (chart V))
    (_hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[S]))
      ((DerivedCategory.homologyFunctor (Mod[S]) i).obj (nodalLineImage f hX hS line)))
    (_hge : (nodalLineImage f hX hS line).IsGE (-1))
    (hle : (nodalLineImage f hX hS line).IsLE 0)
    (e : ((DerivedCategory.TStructure.t (C := Mod[S])).truncGE 0).obj
      (nodalLineImage f hX hS line) ≅ (Single[S]).obj ((H₀[S]).obj (nodalLineImage f hX hS line)))
    (he : (H₀[S]).map (((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app
      (nodalLineImage f hX hS line) ≫ e.hom) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[S]) 0).hom.app
        ((H₀[S]).obj (nodalLineImage f hX hS line)) =
      𝟙 ((H₀[S]).obj (nodalLineImage f hX hS line))) :
    ∃ t : (H₀[S]).obj (nodalLineImage f hX hS line) ⟶ SheafOfModules.unit (ringCatSheaf (Oet[S])),
      ∀ U, (chart U).transportsTrace tr
        (((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app (nodalLineImage f hX hS line) ≫
          e.hom ≫ (Single[S]).map t) := by
  let K := nodalLineImage f hX hS line
  let α := fun U => (chart U).image.hom ≫ U.etaleTrace tr
  obtain ⟨τ, ha⟩ := nodalChartMapDescent f hX hS hf K hle α
    (fun r hv hu => nodalTraceRefinementEquation tr htr f hX hS hf line chart hi hq hn hc r hv (.inl hu))
  let j := DerivedCategory.singleFunctorCompHomologyFunctorIso (Mod[S]) 0
  let t := (H₀[S]).map τ ≫ j.hom.app _
  refine ⟨t, fun U => (chart U).transportsTrace_of_eq tr _ ?_⟩
  have hK : (DerivedCategory.TStructure.t (C := Mod[S])).IsLE K 0 := hle
  have ht : ((DerivedCategory.TStructure.t (C := Mod[S])).truncGEπ 0).app K ≫
      e.hom ≫ (Single[S]).map t = τ := by
    apply Stacks.AlgebraicGeometry.TopDegreeBaseChange.hom_ext_singleFunctor_of_isLE K 0 hK
    apply (cancel_mono (j.hom.app _)).mp
    rw [← Category.assoc, Functor.map_comp, Category.assoc]
    change _ ≫ ((Single[S]) ⋙ (H₀[S])).map t ≫ j.hom.app _ = _
    rw [j.hom.naturality, ← Category.assoc, he, Category.id_comp]
    rfl
  rw [ht]
  exact nodalChartMapLocality f hX hS hf K hle α (fun r hv ho => nodalTraceRefinementEquation tr htr f hX hS hf line chart hi hq hn hc r hv (.inr ho)) τ ha U

end HodgeAtoms
