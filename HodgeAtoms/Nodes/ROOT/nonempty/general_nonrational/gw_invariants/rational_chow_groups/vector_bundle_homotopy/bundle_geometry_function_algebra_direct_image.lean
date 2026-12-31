module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_projection_isCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra_comma_initial

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

local notation "𝒪[" X "]" =>
  Stack.StackBigFlatSite.structureSheaf (StackInGroupoids.toSchPseudofunctor X)
    (StackInGroupoids.isGroupoid X)

/-- The direct-image part of the function-algebra package over a total-stack geography. -/
@[blueprint "bundle_geometry_function_algebra_direct_image"]
theorem bundleGeometry_functionAlgebraDirectImage {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E) :
    ∃ (algebra : Sheaf ((forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      CommRingCat.{u})
      (evaluate : (map G.proj).op ⋙ algebra.obj ⟶ 𝒪[G.total].obj),
      algebra.obj.IsRightKanExtension evaluate := by
  have hInit : ∀ x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor,
      Limits.HasInitial (StructuredArrow (op x) (map G.proj).op) := by
    intro x
    haveI : Limits.HasInitial (CostructuredArrow (map G.proj) x)ᵒᵖ :=
      bundleGeometry_functionAlgebra_comma_initial G x
    exact (costructuredArrowOpEquivalence (map G.proj) x).hasInitial_iff.mp inferInstance
  haveI := bundleGeometry_projection_isCocontinuous G
  haveI : ∀ y : (Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)ᵒᵖ,
      Limits.HasInitial (StructuredArrow y (map G.proj).op) := fun y => hInit y.unop
  haveI : ∀ (F : (Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)ᵒᵖ ⥤ CommRingCat.{u}),
      (map G.proj).op.HasPointwiseRightKanExtension F := by
    intro F y
    infer_instance
  refine ⟨((map G.proj).sheafPushforwardCocontinuous CommRingCat.{u} _ _).obj
    𝒪[G.total], ?_, ?_⟩
  · exact (CategoryTheory.Functor.ranCounit (map G.proj).op).app _
  · exact CategoryTheory.Functor.instIsRightKanExtensionObjRanAppRanCounit
      (map G.proj).op 𝒪[G.total].obj

end HodgeAtoms.Stack
