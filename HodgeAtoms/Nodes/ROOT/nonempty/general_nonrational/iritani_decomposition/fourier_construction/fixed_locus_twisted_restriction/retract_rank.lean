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

/-- An absolute obstruction theory on a smooth scheme, obtained as a
retract of the pullback of one of expected rank on a smooth scheme,
itself has expected rank. Both schemes may be given by equivalent stacks. -/
theorem bigJFixed_retract_rank (Y F : SmoothProjectiveComplexVariety)
    {M G : StackOver S} (hM : IsSeparatedDMFiniteType M) (hG : IsSeparatedDMFiniteType G)
    (v : StackOver.Hom M ⟨schemeStack Y.scheme, schemeStackMap Y.structureMap⟩)
    (hv : v.left.IsFiberwiseEquiv)
    (w : StackOver.Hom ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ G)
    (hw : w.left.IsFiberwiseEquiv)
    (i : StackOver.Hom G M) (hS : IsAlgebraicStack (schemeStack S))
    (E : RelativePerfectObstructionTheory M.toBase hM.1 hS)
    (P : RelativePerfectObstructionTheory G.toBase hG.1 hS)
    {r₁ r₀ a₁ a₀ : ℕ} (he : E.HasRanks r₁ r₀) (hp : P.HasRanks a₁ a₀)
    (hd : (r₀ : ℤ) - r₁ = (TopologicalSpace.dim Y.over.left : ℤ))
    (j : @Retract (DerivedCategory.{1} (DifferentialStackModules G.X)) inferInstance (DerivedCategory.Q.obj P.resolution)
      ((dmStackDerivedPullback i.left hM.1 hG.1).obj (DerivedCategory.Q.obj E.resolution))) :
    (a₀ : ℤ) - a₁ = (TopologicalSpace.dim F.over.left : ℤ) := by
  obtain ⟨u,hu,-,-⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv w hw
  have he0 := bigJFixed_hzero_rank Y hM.1 v hv hS E
  have hp0 := bigJFixed_hzero_rank F hG.1 u hu hS P
  let z : F.scheme := Classical.arbitrary _
  let k := F.scheme.residueField z
  let b := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ F.scheme.fromSpecResidueField z
  let x : GeometricPoint G.X := { K := AlgebraicClosure k, point := (schemeStackMap b).vcomp w.left }
  let a := P.presentation.source
  let n : SemiSimplexCategoryᵒᵖ := op ⟨0⟩
  obtain ⟨ξ⟩ := exists_point_representedSmoothCech hG.1.isAlgebraicStack a x n
  obtain ⟨q, -, -⟩ := exists_isTotalSitePointOver _ n ξ
  let T := SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech G.X hG.1.isAlgebraicStack a)
  let R := (q.presheafFiber (A := CommRingCat.{1})).obj T.obj
  let _ : HasDerivedCategory.{1} (ModuleCat.{1} R) := Stacks.ModuleCat.hasDerivedCategory
  have : Nontrivial R := (relativeCotangentAugmentation_stalkRings_local hG.1.isAlgebraicStack
    (𝟙 G.X.toSchPseudofunctor) (stackIdentity_isRepresentable G.X) a hG.1 q).2.toNontrivial
  let g := relativeCotangentAugmentation hG.1.isAlgebraicStack
    (𝟙 G.X.toSchPseudofunctor) (stackIdentity_isRepresentable G.X) a hG.1
  let f := inducedEtaleRingedToposMorphism i.left hM.1 hG.1
  let fg := Sheaf.RingedToposMorphism.comp f g
  have h := (bigJFixed_rank_stalk T fg q E.resolution E.boundedBelow E.boundedAbove
    E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero r₁ r₀ he.1 he.2 _ he0).mp hd
  apply (bigJFixed_rank_stalk T g q P.resolution P.boundedBelow P.boundedAbove
    P.finiteLocallyFreeMinusOne P.finiteLocallyFreeZero a₁ a₀ hp.1 hp.2 _ hp0).mpr
  obtain ⟨af,df,-⟩ := Sheaf.ringedToposTotalLeftPullback_flatKResolution_comparison _ _ f
  obtain ⟨ag,dg,-⟩ := Sheaf.ringedToposTotalLeftPullback_flatKResolution_comparison _ _ g
  obtain ⟨ac,dc,-⟩ := Sheaf.ringedToposTotalLeftPullback_flatKResolution_comparison _ _ fg
  let e := (@Sheaf.totalPullbackCompositionComparison.{1} _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f g _ _ _ af df ag dg ac dc).app (DerivedCategory.Q.obj E.resolution)
  rw [dmStackDerivedPullback_eq] at j
  let U := Stacks.derivedModuleFiber q T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{1} R) (-1)
  let L := Sheaf.ringedToposTotalLeftPullback (structureSheafCommRing G.X.toSchPseudofunctor) T g
  exact Stacks.CategoryTheory.Limits.IsZero.of_retract (h.of_iso (U.mapIso e.symm)) (j.map (L ⋙ U))

end HodgeAtoms
