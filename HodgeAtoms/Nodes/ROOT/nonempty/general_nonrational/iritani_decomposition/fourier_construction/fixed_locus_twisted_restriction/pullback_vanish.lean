module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_smooth_expected_dimension
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_fundamental_class

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_exists
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.cech_point_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_stalkFaithfullyFlat.local_rings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.flat_k_resolution_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.hzero_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.rank_stalk
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative
import StacksFrontier.Cotangent.Spaces.DerivedStalkHomology
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import StacksFrontier.CategoryTheory.Triangulated.ZeroRetract
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section
open Opposite CategoryTheory.Limits
open scoped Bicategory
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- An expected-rank absolute obstruction theory on a smooth scheme
has no degree minus one homology after arbitrary derived DM pullback. -/
theorem bigJFixed_pullback_vanish (Y : SmoothProjectiveComplexVariety)
    {M G : StackOver S} (hM : IsSeparatedDMFiniteType M) (hG : IsSeparatedDMFiniteType G)
    (v : StackOver.Hom M ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩)
    (hv : v.left.IsFiberwiseEquiv) (i : StackOver.Hom G M)
    (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory M.toBase hM.1 hS)
    {r₁ r₀ : ℕ} (he : E.HasRanks r₁ r₀)
    (hd : (r₀ : ℤ) - r₁ = (TopologicalSpace.dim Y.over.left : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback i.left hM.1 hG.1).obj (DerivedCategory.Q.obj E.resolution))) := by
  rw [dmStackDerivedPullback_eq]
  haveI hdc : ∀ k : Subtype (fun p : GrothendieckTopology.Point.{1}
      (etaleTopology G.X.toSchPseudofunctor) =>
        ∃ x : GeometricPoint G.X, Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)),
      HasDerivedCategory.{1} (ModuleCat.{1}
        (((Subtype.val k).presheafFiber (A := CommRingCat.{1})).obj
          (structureSheafCommRing G.X.toSchPseudofunctor).obj)) :=
    fun _ => Stacks.ModuleCat.hasDerivedCategory
  refine Stacks.isZero_homology_of_forall_isZero_homology_derivedModuleFiber
    (structureSheafCommRing G.X.toSchPseudofunctor)
    ((Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing G.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism i.left hM.1 hG.1)).obj
        (DerivedCategory.Q.obj E.resolution))
    (Subtype.val : Subtype (fun p : GrothendieckTopology.Point.{1}
      (etaleTopology G.X.toSchPseudofunctor) =>
        ∃ x : GeometricPoint G.X, Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) →
      GrothendieckTopology.Point.{1} (etaleTopology G.X.toSchPseudofunctor)) ?_ (-1) fun k => ?_
  · rw [ObjectProperty.ofObj_subtypeVal]
    exact geometricPoints_conservative
  · rcases subsingleton_or_nontrivial
      (((Subtype.val k).presheafFiber (A := CommRingCat.{1})).obj
        (structureSheafCommRing G.X.toSchPseudofunctor).obj) with hsub | hnon
    · haveI := hsub
      refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => ?_⟩
      have h1 : (1 : ((Subtype.val k).presheafFiber (A := CommRingCat.{1})).obj
          (structureSheafCommRing G.X.toSchPseudofunctor).obj) = 0 :=
        Subsingleton.elim 1 0
      have ha : a = 0 := by
        calc a = (1 : ((Subtype.val k).presheafFiber (A := CommRingCat.{1})).obj
              (structureSheafCommRing G.X.toSchPseudofunctor).obj) • a :=
            (one_smul _ a).symm
          _ = 0 := by rw [h1]; exact zero_smul _ a
      have hb : b = 0 := by
        calc b = (1 : ((Subtype.val k).presheafFiber (A := CommRingCat.{1})).obj
              (structureSheafCommRing G.X.toSchPseudofunctor).obj) • b :=
            (one_smul _ b).symm
          _ = 0 := by rw [h1]; exact zero_smul _ b
      rw [ha, hb]
    · exact (@bigJFixed_rank_stalk _ _ _ _ _ _ _ _
        (inducedEtaleRingedToposMorphism i.left hM.1 hG.1) _ k.1 (hdc k)
        E.resolution E.boundedBelow E.boundedAbove E.finiteLocallyFreeMinusOne
        E.finiteLocallyFreeZero r₁ r₀ he.1 he.2 _
        (bigJFixed_hzero_rank Y hM.1 v hv hS E) hnon).mp hd

end HodgeAtoms
