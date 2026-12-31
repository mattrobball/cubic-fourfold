module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_proper
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.fixed_rank_dual_locally_free
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_smooth_of_relative_dimension

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Part (a) of projective bundle geometry: stack properties of `P(F)`, morphism properties
of `p`, and the tautological quotient `Q` with its short exact sequence. -/
@[blueprint "projective_bundle_geometry_a"]
theorem projectiveBundleGeometryA
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let B := Spec (CommRingCat.of K)
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let taut := stackTautologicalLineSubbundle Y hY.1 F hF
    ∃ hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P,
      ∃ (hpProper : IsProperMorphismDMStacks hP hY p)
        (hpFlat : IsFlatMorphismDMStacks p.left)
        (hpRelDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1)),
        IsRepresentableWith (HoldsViaSome @Smooth) p.left ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p.left ∧
        (∃ (Q : StackFiniteLocallyFreeModule P.X)
          (qMap : (stackFiniteLocallyFree_pullback p.left F).carrier ⟶ Q.carrier),
          (∀ (y : P.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
            (Q.pullback y).rank t = ρ - 1) ∧
          ∃ hcomp : stackFiniteLocallyFree_toEtaleMap taut.inclusion ≫
              stackFiniteLocallyFree_toEtaleMap qMap = 0,
            (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap taut.inclusion)
              (stackFiniteLocallyFree_toEtaleMap qMap) hcomp).ShortExact) := by
  have hSmooth : IsRepresentableWith (HoldsViaSome @Smooth)
      (stackProjectiveBundleProj Y hY.1 (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).left := by
    refine ⟨fun V => (stackProjectiveBundleStack Y hY.1
      (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).X.isGroupoid V,
      fun V => Y.X.isGroupoid V, ?_⟩
    intro T t
    let Mt := projectiveBundleTestModule hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF) t
    let M := Mt.dual
    let D : SheafOfModules T.ringCatSheaf := M.obj
    have : D.IsLocallyFree := M.property.1
    have : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
    obtain ⟨R, e, hR⟩ := stackProjectiveBundle_chart Y hY.1
      (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF) t
    have hMtRank : FiniteLocallyFreeSheaf.isConstantRank T ρ Mt :=
      projectiveBundleTestModule_isConstantRank hY.1 _ _ t
    have hrank : ∀ z : T, ∃ U : T.Opens, z ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj M.obj ≅
          SheafOfModules.free (ULift.{u} (Fin ρ))) := by
      intro z
      obtain ⟨U, hz, hiso⟩ :=
        HodgeAtoms.ChernOperators.fixed_rank_dual_locally_free ⟨Mt, hMtRank⟩ z
      exact ⟨U, hz, hiso⟩
    have hπSmooth : Smooth M.obj.projectiveBundleπ :=
      (projectiveBundle_smoothOfRelativeDimension M.obj ρ hρ hrank).smooth
    refine ⟨R, ⟨⟨M.obj.projectiveBundle, e.inv, Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩⟩
    rw [hR, ← Category.assoc, e.inv_hom_id, Category.id_comp, yoneda.preimage_map]
    exact hπSmooth
  refine ⟨⟨stackProjectiveBundle_isDeligneMumford hY.1 _ _,
    HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 _ _,
    stackProjectiveBundle_isFiniteType hY.1 hY.2.2 _ _⟩,
    stackProjectiveBundle_isProper hY _ _,
    stackProjectiveBundle_isFlat hY.1 _ _,
    stackProjectiveBundle_isPureRelativeDimension hY.1 _ hρ _,
    hSmooth, stackProjectiveBundle_isSurjective hY.1 _ hρ _,
    projectiveBundleTautologicalQuotient Y hY hρ F hF⟩

end HodgeAtoms.Stack
