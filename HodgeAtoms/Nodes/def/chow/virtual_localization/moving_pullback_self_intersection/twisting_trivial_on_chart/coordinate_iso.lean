module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionProjPair
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part3_f_twist_top_chern_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.stack_finite_locally_free_to_etale_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.first_chern_chow_operation_unit_eq_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.carrier_iso
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoheratorInternalHom
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.DerivedPushforwardShiftedSumSections
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_exists.coordinate_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory BigOperators

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Where the coordinate at a point is an isomorphism of sheaves, the coordinate is an
isomorphism on the sections at that point. -/
private theorem coordAApp_isIso_of_atPoint_isIso {S : Scheme.{u}}
    (X : StackOver S) (hX : IsDeligneMumford X.X) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (pt : (projectiveCompletionProjPair X hX E hE).1.X.toSchPseudofunctor.CoGrothendieck)
    (h : IsIso (projectiveCompletionCoordAAtPoint X hX E hE pt)) :
    IsIso ((projectiveCompletionCoordA X hX E hE).val.app (op pt)) := by
  let x := stackProjTestPoint X hX (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
    (stackFiniteLocallyFree_toEtale_hasRank hX (projectiveCompletionBundle X E) (r + 1)
      (stackFiniteLocallyFree_biprod_unit_rank E hE)) pt
  have h1 : IsIso ((projectiveCompletionCoordAAtPoint X hX E hE pt).val.app (op ⊤)) :=
    (SheafOfModules.evaluation pt.base.ringCatSheaf (op ⊤)).map_isIso
      (projectiveCompletionCoordAAtPoint X hX E hE pt)
  have h2 : IsIso (((Scheme.Modules.pullbackId pt.base).inv.app
      ((stackFiniteLocallyFree_unit X.X).pullback x).obj).val.app (op ⊤)) := by
    have hi : IsIso ((Scheme.Modules.pullbackId pt.base).inv.app
        ((stackFiniteLocallyFree_unit X.X).pullback x).obj) :=
      Iso.isIso_inv ((Scheme.Modules.pullbackId pt.base).app
        ((stackFiniteLocallyFree_unit X.X).pullback x).obj)
    exact Functor.map_isIso (SheafOfModules.evaluation pt.base.ringCatSheaf (op ⊤))
      ((Scheme.Modules.pullbackId pt.base).inv.app
        ((stackFiniteLocallyFree_unit X.X).pullback x).obj)
  have h3 : IsIso (((stackFiniteLocallyFree_unit X.X).pullbackIso x).inv.app
      (op (Over.mk (𝟙 x)))) :=
    Stacks.PresheafOfModules.isIso_app_of_isIso ((stackFiniteLocallyFree_unit X.X).pullbackIso x).inv
      (op (Over.mk (𝟙 x)))
  exact (congrArg (fun f => IsIso f) (projectiveCompletionCoordA_app X hX E hE pt)).mpr
    (@IsIso.comp_isIso' _ _ _ _ _ _ _ h1 (@IsIso.comp_isIso' _ _ _ _ _ _ _ h2 h3))

/-- A map of finite locally free modules on a stack which is an isomorphism on the sections at the
images of all test points pulls back to an isomorphism. -/
private theorem isIso_pullbackMap_of_points {W X : StackInGroupoids.{u}} (f : StackInGroupoids.Hom W X)
    {M N : StackFiniteLocallyFreeModule X} (α : M.carrier ⟶ N.carrier)
    (h : ∀ y : W.toSchPseudofunctor.CoGrothendieck,
      IsIso (α.val.app (op ((Pseudofunctor.CoGrothendieck.map f).obj y)))) :
    IsIso (stackFiniteLocallyFree_pullbackMap f α) := by
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (Stack.StackBigFlatSite.structureSheaf W.toSchPseudofunctor W.isGroupoid)
  have hMap : IsIso ((SheafOfModules.forget R).map (stackFiniteLocallyFree_pullbackMap f α)) := by
    apply Stacks.PresheafOfModules.isIso_of_isIso_app
    intro y
    have hy := h y.unop
    change IsIso ((stackFiniteLocallyFree_pullbackMap f α).val.app y)
    rw [stackFiniteLocallyFree_pullbackMap_val]
    exact hy
  exact @isIso_of_reflects_iso _ _ _ _ _ _ _ (SheafOfModules.forget R) hMap inferInstance

/-- The image in the projective completion of a test point of the affine chart is the point of a
section at which the coordinate is an isomorphism. -/
private theorem affineChartIncl_point {S : Scheme.{u}}
    (X : StackOver S) (hX : IsDeligneMumford X.X) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r)
    (y : (projectiveCompletionAffineChart X hX E hE).X.toSchPseudofunctor.CoGrothendieck) :
    ∃ (x0 : X.X.toSchPseudofunctor.CoGrothendieck) (s : _),
      projectiveCompletionInAffineChart X hX E hE x0 s ∧
      (Pseudofunctor.CoGrothendieck.map (projectiveCompletionAffineChartIncl X hX E hE).left).obj y =
        projectiveCompletionPointOfSection X hX E hE x0 s := by
  refine ⟨⟨y.base, y.fiber.base⟩, y.fiber.fiber.down.as.1, y.fiber.fiber.down.as.2, ?_⟩
  have h₁ : (Pseudofunctor.CoGrothendieck.map (projectiveCompletionAffineChartIncl X hX E hE).left).obj
      y = ⟨y.base, (totalStackPresheafMap
        (projectiveCompletionAffineChartSectionsIncl X hX E hE)).app
          ⟨op y.base⟩ |>.toFunctor.obj y.fiber⟩ := rfl
  refine h₁.trans ?_
  rw [totalStackPresheafMap_app_obj]
  rfl

/-- The coordinate of the projective completion becomes an isomorphism on the affine chart. -/
theorem projectiveCompletionCoordA_pullback_affineChart_isIso {S : Scheme.{u}}
    (X : StackOver S) (hX : IsDeligneMumford X.X) {r : ℕ}
    (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r) :
    IsIso (stackFiniteLocallyFree_pullbackMap
      (projectiveCompletionAffineChartIncl X hX E hE).left
      (projectiveCompletionCoordA X hX E hE)) := by
  refine isIso_pullbackMap_of_points _ _ fun y => ?_
  obtain ⟨x0, s, hs, hy⟩ := affineChartIncl_point X hX E hE y
  exact (congrArg (fun p => IsIso ((projectiveCompletionCoordA X hX E hE).val.app (op p))) hy).mpr
    (coordAApp_isIso_of_atPoint_isIso X hX E hE _ hs)

end HodgeAtoms.Stack
