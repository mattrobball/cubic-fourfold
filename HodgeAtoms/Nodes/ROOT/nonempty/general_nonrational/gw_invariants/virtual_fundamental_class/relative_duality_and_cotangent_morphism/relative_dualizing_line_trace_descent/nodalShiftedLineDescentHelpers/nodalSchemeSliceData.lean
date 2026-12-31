module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.slice_forget_ringed_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.slice_forget_is_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceDataUnique.chartRefinements
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- A ring comparison for the forgetful functor from an étale slice, preserving the images of functions on every object of the slice. -/
structure NodalSchemeSliceData {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) where
  φ : letI := sliceForget_isContinuous hX U
    (ringCatSheaf (Oet[X])).over U ⟶
      ((sliceForgetFunctor hX U).sheafPushforwardContinuous RingCat.{u+1}
        ((etaleTopology X.toSchPseudofunctor).over U)
        (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)).obj (ringCatSheaf (Oet[ofAlgSpace U.V]))
  iso : IsIso φ
  functions : ∀ (D : Over U) (s : globalFunctions D.left.V.obj),
    let unit (Y : SchPseudofunctor.{u}) :=
      @CategoryTheory.toSheafify _ _ (etaleTopology Y) CommRingCat.{u + 1} _
        (Stacks.CategoryTheory.Sheaf.hasWeakSheafifyCommRingCat.{u + 1, u + 1, u + 1} _)
        (structurePresheaf Y)
    (φ.hom.app (op D)).hom (((unit X.toSchPseudofunctor).app (op D.left)).hom s) =
      ((unit (ofAlgSpace U.V).toSchPseudofunctor).app
        (op ((sliceForgetFunctor hX U).obj D))).hom s

end HodgeAtoms
