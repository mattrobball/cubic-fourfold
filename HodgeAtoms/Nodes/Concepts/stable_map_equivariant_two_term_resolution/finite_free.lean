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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.finite_locally_free_descent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.finite_dual
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_binary_products

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A colimit preserving functor from small vector spaces to étale modules taking the field to the unit carries finite dimensional spaces to finite locally free modules. -/
theorem frameScalarExtensionFinite
    {K : Type} [Field K] {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (G : ModuleCat.{0} K ⥤ DifferentialStackModules X)
    [PreservesColimitsOfSize.{1,1} G]
    (e : G.obj (ModuleCat.of K K) ≅ 𝟙_ (DifferentialStackModules X))
    (A : ModuleCat.{0} K) [Module.Finite K A] :
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)) (G.obj A) := by
  have := etaleSite_hasBinaryProducts X hX
  let R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let n := Module.finrank K A
  let f := fun _ : Fin n => ModuleCat.of K K
  have : PreservesColimitsOfSize.{0,0} G := preservesColimitsOfSize_shrink.{0,1,0,1} G
  let b : A ≅ ∐ f := (Module.finBasis K A).equivFun.toModuleIso ≪≫
    (ModuleCat.biproductIsoPi f).symm ≪≫ biproduct.isoCoproduct f
  let c : G.obj A ≅ SheafOfModules.free (R := R) (ULift.{1} (Fin n)) :=
    G.mapIso b ≪≫ PreservesCoproduct.iso G f ≪≫
      Sigma.mapIso (g := fun _ : Fin n => SheafOfModules.unit R) (fun _ => e) ≪≫
      Sigma.reindex Equiv.ulift.symm (fun _ : ULift.{1} (Fin n) => SheafOfModules.unit R)
  refine ObjectProperty.prop_of_iso (P := SheafOfModules.isFiniteLocallyFree R) c.symm ⟨?_, ?_⟩
  · change (SheafOfModules.free (R := R) (ULift.{1} (Fin n))).IsLocallyFree
    infer_instance
  · change (SheafOfModules.free (R := R) (ULift.{1} (Fin n))).IsFinitePresentation
    infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- A linearized module whose étale pullbacks are scalar extensions of a finite dimensional vector space has a finite locally free linearized right dual. -/
theorem frameComoduleDual
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    (A : DifferentialStackModules M.X)
    (l : DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht A)
    {J : Type} (V : J → Scheme.{0})
    (v : ∀ j, StackInGroupoids.Hom (schemeStack (V j)) M.X)
    (hv : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (v j))
    (hj : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X) (x : T),
      ∃ (j : J) (R : SpaceRep (v j) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    {K : Type} [Field K] (U : ModuleCat.{0} K) [Module.Finite K U]
    (G : ∀ j, ModuleCat.{0} K ⥤ DifferentialStackModules (schemeStack (V j)))
    [∀ j, PreservesColimitsOfSize.{1,1} (G j)]
    (η : ∀ j, (G j).obj (ModuleCat.of K K) ≅ 𝟙_ (DifferentialStackModules (schemeStack (V j))))
    (e : ∀ j, (Sheaf.modulePullback.{1}
      (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack (V j)).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (v j) hM (schemeStack_isDeligneMumford (V j)))).obj A ≅ (G j).obj U) :
    ∃ B : DifferentialStackModules M.X,
      (SheafOfModules.isFiniteLocallyFree (ringCatSheaf
        (structureSheafCommRing M.X.toSchPseudofunctor)) B ∧
        Nonempty (DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht B)) ∧
      Nonempty (ExactPairing A B) := by
  exact frameAssociatedFiniteDual hM a hG ht A l V v hv hj (fun j => (G j).obj U)
    (fun j => frameScalarExtensionFinite (schemeStack_isDeligneMumford (V j)) (G j) (η j) U) e

end HodgeAtoms
