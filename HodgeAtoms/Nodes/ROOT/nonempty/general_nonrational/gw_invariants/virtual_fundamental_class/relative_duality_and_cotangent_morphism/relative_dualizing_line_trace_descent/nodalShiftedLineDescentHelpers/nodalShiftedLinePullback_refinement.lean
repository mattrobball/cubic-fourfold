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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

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

/-- On a refinement of nodal charts over a DM source, ordinary chart identifications of a module compatible with nodal base change induce compatible shifted pullback maps via the derived triangle comparison. -/
theorem nodalShiftedLinePullback_refinement
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S} (hX : IsDeligneMumford X)
    (line : Mod[X]) (b : ∀ U : NodalSchemeChart f,
        (P(E[U.toCurve,hX,DM[U.curve]])).obj line ≅ U.etaleLine)
    {U V : NodalSchemeChart f} (r : NodalChartRefinement U V)
    (hb :
    letI := U.prestable
    letI := V.prestable
    let k := r.curveMap
    let kE := E[schemeStackMap k,DM[U.curve],DM[V.curve]]
    (etaleModuleTwoIso r.curveCell hX (DM[V.curve])).inv.app line ≫
      (etaleModuleCompIso U.toCurve (schemeStackMap k) hX (DM[U.curve]) (DM[V.curve])).hom.app line ≫
      (P(kE)).map (b U).hom ≫ (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom =
      (b V).hom) :
    letI := U.prestable
    letI := V.prestable
    let k := r.curveMap
    let kE := E[schemeStackMap k,DM[U.curve],DM[V.curve]]
    let χ := dmEtaleDerivedTriangleComparison U.toCurve (schemeStackMap k) V.toCurve
      r.curveCell (DM[U.curve]) hX (DM[V.curve])
    χ.inv.app ((Shift[X]).obj line) ≫
      (L(kE)).map (shiftedLinePullback E[U.toCurve,hX,DM[U.curve]] line U.etaleLine (b U).hom) ≫
      shiftedLinePullback kE U.etaleLine V.etaleLine
        (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom =
      shiftedLinePullback E[V.toCurve,hX,DM[V.curve]] line V.etaleLine (b V).hom := by
  dsimp only at hb ⊢
  let kS := schemeStackMap r.curveMap
  let kE := E[kS, DM[U.curve], DM[V.curve]]
  let χ := dmEtaleDerivedTriangleComparison U.toCurve kS V.toCurve r.curveCell
    (DM[U.curve]) hX (DM[V.curve])
  change χ.inv.app ((Shift[X]).obj line) ≫
    (L(kE)).map (shiftedLinePullback E[U.toCurve,hX,DM[U.curve]] line U.etaleLine (b U).hom) ≫
    shiftedLinePullback kE U.etaleLine V.etaleLine
      (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom =
    shiftedLinePullback E[V.toCurve,hX,DM[V.curve]] line V.etaleLine (b V).hom
  have hT := HodgeAtoms.dmEtaleDerivedTriangleComparison_single U.toCurve kS V.toCurve
    r.curveCell hX (DM[U.curve]) (DM[V.curve]) line
  have hnat := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_naturality
    kE (-1) (M := (P(E[U.toCurve,hX,DM[U.curve]])).obj line)
    (N := U.etaleLine) (b U).hom
  have hδ :
      (((etaleModuleCompIso U.toCurve kS hX (DM[U.curve]) (DM[V.curve])).symm ≪≫
        etaleModuleTwoIso r.curveCell hX (DM[V.curve])).hom.app line) ≫ (b V).hom =
      (P(kE)).map (b U).hom ≫
        (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [Category.assoc]
    rw [← hb]
    rw [Iso.hom_inv_id_app_assoc (HodgeAtoms.etaleModuleTwoIso r.curveCell hX (DM[V.curve])) line
      ((etaleModuleCompIso U.toCurve kS hX (DM[U.curve]) (DM[V.curve])).hom.app line ≫
        (P(kE)).map (b U).hom ≫
          (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom)]
    rw [Iso.inv_hom_id_app_assoc (HodgeAtoms.etaleModuleCompIso U.toCurve kS hX
      (DM[U.curve]) (DM[V.curve])) line
      ((P(kE)).map (b U).hom ≫
        (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom)]
  have hpre : χ.hom.app ((Shift[X]).obj line) ≫
      (χ.inv.app ((Shift[X]).obj line) ≫
        (L(kE)).map (shiftedLinePullback E[U.toCurve,hX,DM[U.curve]] line U.etaleLine (b U).hom) ≫
        shiftedLinePullback kE U.etaleLine V.etaleLine
          (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom) =
      χ.hom.app ((Shift[X]).obj line) ≫
        shiftedLinePullback E[V.toCurve,hX,DM[V.curve]] line V.etaleLine (b V).hom := by
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
    rw [HodgeAtoms.shiftedLinePullback_def (E[V.toCurve,hX,DM[V.curve]])
      line V.etaleLine (b V).hom]
    rw [← Category.assoc]
    rw [hT]
    rw [Category.assoc, Category.assoc]
    rw [← Functor.map_comp]
    rw [hδ]
    rw [Functor.map_comp]
    rw [← Category.assoc (ringedToposSinglePullbackComparison kE (-1)
      ((P(E[U.toCurve,hX,DM[U.curve]])).obj line))]
    rw [← hnat]
    rw [Category.assoc]
    rw [← Category.assoc]
    rw [← Functor.map_comp]
    rw [← HodgeAtoms.shiftedLinePullback_def (E[U.toCurve,hX,DM[U.curve]])
      line U.etaleLine (b U).hom]
    rw [← HodgeAtoms.shiftedLinePullback_def kE U.etaleLine V.etaleLine
      (schemeNodalEtaleLineBaseChangeIso U.prestable r.cartesian).hom]
  have h := congrArg (fun t => χ.inv.app ((Shift[X]).obj line) ≫ t) hpre
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp] at h
  rw [Category.assoc] at h
  exact h

end HodgeAtoms
