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

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.chart_span
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_atlas
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.finite_lifts
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit_biprod
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category_public.dmStackQcohDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.dense_subsite_qc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject TensorProduct
open CategoryTheory.Limits
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- On the degree component of the genus zero stable map stack with the indicated torus postcomposition action and DM triple product, let C be a complex with quasi-coherent terms in degrees zero and one. Given finitely many sections of its degree zero cycles on affine étale charts, there is a torus-linearized finite locally free module mapping to the cycles so that each given section lifts on its chart. The map need not be equivariant. -/
theorem finiteKernelSections (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let G := groupSchemeActionProduct T.X M
    let hG := groupSchemeActionProduct_isDeligneMumford T M hM
    let a := act.descendedAction
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ (ht : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (C : CochainComplex (DifferentialStackModules M.X) ℤ),
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) (C.X 0) →
      SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) (C.X 1) →
      ∀ (k : ℕ) (U : Fin k → AffineEtaleChart M.X)
        (s : ∀ i, (C.cycles 0).val.obj (op (U i).object)),
        ∃ (B : DifferentialStackModules M.X)
          (_ : SheafOfModules.isFiniteLocallyFree
            (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) B)
          (_ : DmStackModuleLinearization S T.X hM a hG ht B)
          (u : B ⟶ C.cycles 0),
          ∀ i, ∃ t, u.val.app (op (U i).object) t = s i := by
  intro S M hM G hG a projection ht C h₀ h₁ k U s
  let R := ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)
  let Q := fun B : DifferentialStackModules M.X =>
    SheafOfModules.isFiniteLocallyFree R B ∧
      Nonempty (DmStackModuleLinearization S T.X hM a hG ht B)
  have hz : Q 0 :=
    ⟨isFiniteLocallyFree_of_isZero (R := R) (isZero_zero (DifferentialStackModules M.X)),
      ⟨dmStackModuleLinearization_of_isZero (action := a) hM hG ht (isZero_zero _)⟩⟩
  have hb {B E} (b : Q B) (e : Q E) : Q (B ⊞ E) := by
    obtain ⟨z, -⟩ := dmOrbitBiprod hM T a hG ht B E b.2.some e.2.some
    exact ⟨isFiniteLocallyFree_biprod (structureSheafCommRing M.X.toSchPseudofunctor)
      b.1 e.1, ⟨z⟩⟩
  let Z := C.cycles 0
  have hZ : SheafOfModules.isQuasicoherent R Z := by
    have := (HodgeAtoms.Stack.qcoherentModules_weakSerre M.X hM).1
    let e := (structureSheafComparison M.X).symm
    let F := SheafOfModules.restrictScalars.{1} e.hom
    haveI : F.IsEquivalence := Stacks.SheafOfModules.RestrictScalars.isEquivalence e.hom
    haveI : F.PreservesZeroMorphisms := ⟨by intro X Y; ext; rfl⟩
    apply isQuasicoherent_of_restrictScalars_iso e Z
    exact (SheafOfModules.isQuasicoherent (structureSheaf M.X.toSchPseudofunctor)).prop_of_isLimit_kernelFork
      (KernelFork.mapIsLimit _ (C.cyclesIsKernel 0 1 (ComplexShape.next_eq' _ (by change (0 : ℤ) + 1 = 1; decide))) F)
      (isQuasicoherent_restrictScalars_of_iso e h₀) (isQuasicoherent_restrictScalars_of_iso e h₁)
  obtain ⟨p, hp, lift⟩ := quasiAffineFrame Y T hT n β act ht
  suffices ∀ (W : AffineEtaleChart M.X)
      (V : Submodule ((structureSheafCommRing M.X.toSchPseudofunctor).obj.obj (op W.object))
        (Z.val.obj (op W.object))),
      (∀ (B : DifferentialStackModules M.X), Q B → ∀ (u : B ⟶ Z) t,
        u.val.app (op W.object) t ∈ V) → V = ⊤ by
    obtain ⟨B, hB, u, hu⟩ := finiteLinearizedSections Z Q hz hb this k U s
    exact ⟨B, hB.1, hB.2.some, u, hu⟩
  intro W V hV
  obtain ⟨A, alg, flat, ev, span, natural⟩ := affineChartSpan hM p hp Z hZ W
  apply Submodule.baseChange_injective (A := A)
  rw [Submodule.baseChange_top, eq_top_iff, ← span]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  obtain ⟨B, hB, b, u, t, rfl⟩ := lift Z hZ x
  obtain ⟨y, hy⟩ := natural B hB u t
  rw [← hy]
  clear hy
  induction y using TensorProduct.inductionOn with
  | tmul c v =>
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem c (hV B ⟨hB, ⟨b⟩⟩ u v)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

end HodgeAtoms
