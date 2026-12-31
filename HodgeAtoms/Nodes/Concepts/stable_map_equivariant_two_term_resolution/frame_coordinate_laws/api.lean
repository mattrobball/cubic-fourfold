module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api

import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_sections.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_sections.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_pushout
public import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.pullback_dual.scheme_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.chart_pullback_scalars
import Mathlib.AlgebraicGeometry.Morphisms.Affine

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_affine_sections.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import Mathlib.Algebra.Module.ULift

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option allowUnsafeReducibility true in
attribute [local reducible] HodgeAtoms.dmModulePullback

variable {X Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z)

set_option backward.isDefEq.respectTransparency false in
/-- The scheme morphism underlying a map between affine scheme charts. -/
def frameChartArrow
    {U V : FrameSchemeChart X} (d : U.obj ⟶ V.obj) : U.U ⟶ V.U :=
  yoneda.preimage (X := U.U) (Y := V.U) d.φ.hom

set_option backward.isDefEq.respectTransparency false in
/-- Scalar multiplication by a function from the source chart restricts to multiplication by the pulled function on the smaller chart. -/
theorem frameChartScalarRestriction
    (F : DifferentialStackModules X) (U V : FrameSchemeChart X) (d : U.obj ⟶ V.obj)
    (c : globalFunctions V.obj.V.obj) (x : F.val.obj (op V.obj)) :
    F.val.map d.op (chartRingSection X V.obj c • x) =
      chartRingSection X U.obj (globalFunctionsMap d.φ.hom c) • F.val.map d.op x := by
  rw [F.val.map_smul,chartRingSection_eq,chartRingSection_eq]
  let a := toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)
  have h := ConcreteCategory.congr_hom (a.naturality d.op).symm c
  change _ = (a.app (op U.obj)).hom (((structurePresheaf X.toSchPseudofunctor).map d.op).hom c) at h
  rw [structurePresheaf_map_hom] at h
  exact congrArg (fun z : (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U.obj) =>
    z • (show F.val.obj (op U.obj) from F.val.map d.op x)) h

set_option backward.isDefEq.respectTransparency false in
/-- Two additive coordinate formulas into a small ring with a given action of chart functions agree on all pullback sections if they agree on pulled generators. -/
theorem frameSectionCoordinateExt
    (i : StackInGroupoids.Hom Y X) (F : DifferentialStackModules X)
    (hF : F.IsQuasicoherent) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i V.obj hX hY).obj (op W.obj))
    {Q : Type} [CommRing Q] (σ : globalFunctions W.obj.V.obj →+* Q)
    (f g : ((dmModulePullback i hX hY).obj F).val.obj (op W.obj) → Q)
    (fa : ∀ x y, f (x + y) = f x + f y) (ga : ∀ x y, g (x + y) = g x + g y)
    (hf : ∀ a x, f (chartRingSection Y W.obj a • x) = σ a * f x)
    (hg : ∀ a x, g (chartRingSection Y W.obj a • x) = σ a * g x)
    (he : ∀ x, f (framePullSection hX hY i F V W s x) =
      g (framePullSection hX hY i F V W s x)) : ∀ y, f y = g y := by
  let _ : Module (globalFunctions W.obj.V.obj) Q := Module.compHom Q σ
  let l := AddMonoidHom.mk' (fun x => ULift.up.{1} (f x))
    (fun x y => congrArg ULift.up (fa x y))
  let r := AddMonoidHom.mk' (fun x => ULift.up.{1} (g x))
    (fun x y => congrArg ULift.up (ga x y))
  have h := framePullSectionExt hX hY i F hF V W s l r
    (fun a x => congrArg ULift.up (hf a x)) (fun a x => congrArg ULift.up (hg a x))
    (fun x => congrArg ULift.up (he x))
  exact fun y => congrArg ULift.down (DFunLike.congr_fun h y)

set_option backward.isDefEq.respectTransparency false in
/-- Coordinate identifications from two section pairs related by a target chart refinement coincide when the formulas agree on the coarser generators. -/
theorem frameSectionRefinement
    (i : StackInGroupoids.Hom Y X) (F : DifferentialStackModules X)
    (hF : F.IsQuasicoherent) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i V.obj hX hY).obj (op W.obj))
    (U : FrameSchemeChart X) (d : V.obj ⟶ U.obj)
    {B : Scheme.{0}} (π : B ⟶ W.U)
    (a b : ((dmModulePullback i hX hY).obj F).val.obj (op W.obj) ≃+ Γ(B, ⊤))
    (ha : ∀ c x, a (chartRingSection Y W.obj c • x) = π.appTop.hom (frameChartEvaluation W c) * a x)
    (hb : ∀ c x, b (chartRingSection Y W.obj c • x) = π.appTop.hom (frameChartEvaluation W c) * b x)
    (hc : ∀ x, a (framePullSection hX hY i F U W
      (((sectionPairFunctor i hX hY).map d).hom.app (op W.obj) s) x) =
      b (framePullSection hX hY i F V W s (F.val.map d.op x))) : ∀ x, a x = b x := by
  apply frameSectionCoordinateExt hX hY i F hF U W
    (((sectionPairFunctor i hX hY).map d).hom.app (op W.obj) s)
    (π.appTop.hom.comp (frameChartEvaluation W).toRingHom) a b (map_add a) (map_add b) ha hb
  intro x
  rw [hc]
  exact congrArg b (etaleSectionPullbackPub_map_chart i hX hY F d W.obj s x)

set_option backward.isDefEq.respectTransparency false in
/-- A comparison on pulled generators extends to the formula on all sections under source chart restriction when the coordinate change lies over the same scheme map. -/
theorem frameSectionRestriction
    (i : StackInGroupoids.Hom Y X) (F : DifferentialStackModules X)
    (hF : F.IsQuasicoherent) (V : FrameSchemeChart X) (W : FrameSchemeChart Y)
    (s : (sectionPairPresheaf i V.obj hX hY).obj (op W.obj))
    (U : FrameSchemeChart Y) (d : U.obj ⟶ W.obj)
    {A B : Scheme.{0}} (π : A ⟶ W.U) (ρ : B ⟶ U.U)
    (u : B ⟶ A) (hu : u ≫ π = ρ ≫ frameChartArrow d)
    (a : ((dmModulePullback i hX hY).obj F).val.obj (op W.obj) ≃+ Γ(A, ⊤))
    (b : ((dmModulePullback i hX hY).obj F).val.obj (op U.obj) ≃+ Γ(B, ⊤))
    (ha : ∀ c x, a (chartRingSection Y W.obj c • x) = π.appTop.hom (frameChartEvaluation W c) * a x)
    (hb : ∀ c x, b (chartRingSection Y U.obj c • x) = ρ.appTop.hom (frameChartEvaluation U c) * b x)
    (hc : ∀ x, b (framePullSection hX hY i F V U
      ((sectionPairPresheaf i V.obj hX hY).map d.op s) x) =
      u.appTop.hom (a (framePullSection hX hY i F V W s x))) :
    ∀ x, b (((dmModulePullback i hX hY).obj F).val.map d.op x) = u.appTop.hom (a x) := by
  refine frameSectionCoordinateExt hX hY i F hF V W s
    (u.appTop.hom.comp (π.appTop.hom.comp (frameChartEvaluation W).toRingHom))
    (fun x => b (((dmModulePullback i hX hY).obj F).val.map d.op x))
    (fun x => u.appTop.hom (a x)) (by intros; rw [map_add,map_add])
    (by intros; rw [map_add,map_add]) ?_ (by intros; rw [ha,map_mul]; rfl) ?_
  · intro c x
    rw [frameChartScalarRestriction,hb]
    congr 1
    have hk : d.φ.hom = yoneda.map (frameChartArrow d) :=
      (yoneda.map_preimage (X := U.U) (Y := W.U) d.φ.hom).symm
    rw [hk]
    change ρ.appTop.hom (representedGlobalSectionsEvaluation U.U _) =
      u.appTop.hom (π.appTop.hom (representedGlobalSectionsEvaluation W.U c))
    refine (congrArg ρ.appTop.hom (representedGlobalSectionsEvaluation_map W.U U.U
      (frameChartArrow d) c).symm).trans ?_
    exact congrArg (fun k : B ⟶ W.U => k.appTop.hom (representedGlobalSectionsEvaluation W.U c)) hu.symm
  · intro x
    exact (congrArg b (etaleSectionPullbackPub_map_restrict i hX hY F V.obj d s x).symm).trans (hc x)

end HodgeAtoms
