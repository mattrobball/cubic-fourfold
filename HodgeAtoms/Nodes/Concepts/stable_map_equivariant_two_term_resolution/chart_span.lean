module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.atlas_change
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.chart_generation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped TensorProduct ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Let p be a quasi-affine smooth atlas of a Deligne–Mumford stack and Z a quasi-coherent module. For every affine étale chart there is a faithfully flat extension of its ring of functions over which evaluations of global sections of the pullback of Z to p span the extended module of chart sections. The evaluation of a section coming from a finite locally free module lies in the image of the corresponding extended map on chart sections. -/
theorem affineChartSpan {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (p : SmoothAtlas X.toSchPseudofunctor) (hp : p.U.IsQuasiAffine)
    (Z : DifferentialStackModules X)
    (hZ : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z)
    (U : AffineEtaleChart X) :
    let P := dmModulePullback p.map hX (schemeStack_isDeligneMumford p.U)
    let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op U.object)
    ∃ (A : CommRingCat.{1}) (_ : Algebra R A) (_ : Module.FaithfullyFlat R A)
      (eval : (P.obj Z).sections → A ⊗[R] Z.val.obj (op U.object)),
      Submodule.span A (Set.range eval) = ⊤ ∧
      ∀ (B : DifferentialStackModules X), SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) B →
        ∀ (u : B ⟶ Z) t, ∃ y : A ⊗[R] B.val.obj (op U.object),
          (u.val.app (op U.object)).hom.baseChange A y =
            eval (SheafOfModules.sectionsMap (P.map u) t) := by
  intro P R
  obtain ⟨W, alg, flat, e, he⟩ := affineAtlasBaseChange hX p Z hZ U
  let A := (structureSheafCommRing (schemeStack p.U).toSchPseudofunctor).obj.obj (op W.object)
  let res : (P.obj Z).sections → (P.obj Z).val.obj (op W.object) := fun s : (P.obj Z).sections => s.val (op W.object)
  refine ⟨A, alg, flat, e.toLinearMap ∘ res, ?_, ?_⟩
  · have h : Submodule.span A (Set.range res) = ⊤ :=
      quasiAffineChartGeneration p.U hp (P.obj Z)
        (dmModulePullback_isQuasicoherent p.map hX _ Z hZ) W
    rw [Set.range_comp, ← Submodule.map_span, h, Submodule.map_top, LinearEquiv.range]
  · intro B hB u t
    exact he B hB u (t.val (op W.object))

end HodgeAtoms
