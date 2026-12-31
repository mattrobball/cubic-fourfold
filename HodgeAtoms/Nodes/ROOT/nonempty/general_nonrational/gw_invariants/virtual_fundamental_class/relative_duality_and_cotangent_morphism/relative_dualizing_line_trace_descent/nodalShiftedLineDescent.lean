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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.lineCompatibility.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.normalizedLine.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalOrdinaryLineDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalShiftedLinePullback_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.finite_locally_free.api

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

local notation "Shift[" X "]" => DerivedCategory.singleFunctor (Mod[X]) (-1)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- The scheme nodal lines descend to an invertible quasi-coherent module on the source with ordinary and shifted line isomorphisms on all charts. The native comparison of single complexes is invertible and identifies the shifted isomorphism with that induced by the ordinary one, and the shifted isomorphisms commute with all refinements. -/
theorem nodalShiftedLineDescent (tr : SchemeNodalTraceFamily.{u})
    (htr : IsNormalizedSchemeTraceFamily tr) {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (hX : IsDeligneMumford X)
    (hS : IsDeligneMumford S) (hf : hasAffineNodalSchemeCharts f)
    : ∃ (line : Mod[X]) (b : ∀ U : NodalSchemeChart f,
        (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine)
      (s : ∀ U : NodalSchemeChart f, letI := U.prestable
        (L(E[U.toCurve,hX,DM[U.curve]])).obj ((Shift[X]).obj line) ≅
          (J[U.curve]).obj As[U.curve,U.family]),
      TauCeti.SheafOfModules.IsInvertible (R := ringCatSheaf (Oet[X])) line ∧
      SheafOfModules.isQuasicoherent (ringCatSheaf (Oet[X])) line ∧
      (∀ U : NodalSchemeChart f, letI := U.prestable
        IsIso (nativeEtaleSingleComparison U.curve (-1) ωs[U.family]) ∧
        (s U).hom ≫ nativeEtaleSingleComparison U.curve (-1) ωs[U.family] =
          shiftedLinePullback E[U.toCurve,hX,DM[U.curve]] line U.etaleLine (b U).hom) ∧
      ∀ {U V} (r : NodalChartRefinement U V),
    letI : PrestableFamily U.family := U.prestable
    letI : PrestableFamily V.family := V.prestable
    let k := r.curveMap
    let kE := E[schemeStackMap k,DM[U.curve],DM[V.curve]]
    let A := As[U.curve,U.family]
    let χ := dmEtaleDerivedTriangleComparison U.toCurve (schemeStackMap k) V.toCurve
      r.curveCell (DM[U.curve]) hX (DM[V.curve])
    let d := (nativeEtaleDerivedPullbackComparison k).app A
    let d' := schemeShiftedLinePullback U.family V.family r.baseMap k r.cartesian U.prestable
    χ.inv.app ((Shift[X]).obj line) ≫
        (L(kE)).map (s U).hom ≫ d ≫ (J[V.curve]).map d' = (s V).hom := by
  obtain ⟨line, b, hi, hq, hb⟩ := nodalOrdinaryLineDescent tr htr f hX hS hf
  have := hi
  have hfin : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Oet[X])) line :=
    ⟨inferInstance, inferInstance⟩
  have hn (U : NodalSchemeChart f) : letI := U.prestable
      IsIso (nativeEtaleSingleComparison U.curve (-1) ωs[U.family]) := by
    have := U.prestable
    exact nativeEtaleSingleComparison_isIso_of_liftFiniteLocallyFree_deg _ _
      (schemeNodalDualizingLine_lift_isFiniteLocallyFree U.family)
  let s (U : NodalSchemeChart f) : letI := U.prestable
      (L(E[U.toCurve,hX,DM[U.curve]])).obj ((Shift[X]).obj line) ≅
        (J[U.curve]).obj As[U.curve,U.family] := by
    letI := U.prestable
    letI := hn U
    letI := shiftedLinePullback_isIso_of_finiteLocallyFree
      E[U.toCurve,hX,DM[U.curve]] line U.etaleLine (b U) hfin
    exact asIso (shiftedLinePullback E[U.toCurve,hX,DM[U.curve]] line U.etaleLine (b U).hom) ≪≫
      (asIso (nativeEtaleSingleComparison U.curve (-1) ωs[U.family])).symm
  have hs (U : NodalSchemeChart f) : letI := U.prestable
      (s U).hom ≫ nativeEtaleSingleComparison U.curve (-1) ωs[U.family] =
        shiftedLinePullback E[U.toCurve,hX,DM[U.curve]] line U.etaleLine (b U).hom := by
    have := U.prestable
    have := hn U
    simp only [s, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
  refine ⟨line, b, s, hi, hq, fun U => ⟨hn U, hs U⟩, ?_⟩
  intro U V r
  have := U.prestable
  have := V.prestable
  have := hn V
  apply (cancel_mono (nativeEtaleSingleComparison V.curve (-1) ωs[V.family])).mp
  rw [Category.assoc, Category.assoc, Category.assoc, hs V,
    schemeNodalEtaleLineBaseChangeIso_shifted U.prestable r.cartesian,
    ← Category.assoc ((L(E[schemeStackMap r.curveMap,DM[U.curve],DM[V.curve]])).map (s U).hom),
    ← Functor.map_comp, hs U]
  exact nodalShiftedLinePullback_refinement hX line b r (hb r)

end HodgeAtoms
