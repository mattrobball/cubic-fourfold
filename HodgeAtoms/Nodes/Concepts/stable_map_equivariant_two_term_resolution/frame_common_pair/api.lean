module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_cover_refinement_of_cover

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_locally_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.covering_sieve_epimorphism
import StacksFrontier.CategoryTheory.Sites.JointlyLocallySurjective

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- For a stack over a scheme, two section pairs with affine scheme targets admit a simultaneous lift to one étale chart. -/
theorem frameCommonSectionPair
    {X Y : StackInGroupoids.{0}} {S : Scheme.{0}} (q : StackInGroupoids.Hom X (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (U V : FrameSchemeChart X)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf g U.obj hX hY).obj (op W))
    (t : (sectionPairPresheaf g V.obj hX hY).obj (op W)) :
    ∃ (P : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (a : P ⟶ U.obj) (b : P ⟶ V.obj)
      (r : (sectionPairPresheaf g P hX hY).obj (op W)),
      ((sectionPairFunctor g hX hY).map a).hom.app (op W) r = s ∧
      ((sectionPairFunctor g hX hY).map b).hom.app (op W) r = t := by
  obtain ⟨k,⟨ek⟩⟩ := exists_schemeStackMap_iso (U.v.vcomp q)
  obtain ⟨l,⟨el⟩⟩ := exists_schemeStackMap_iso (V.v.vcomp q)
  obtain ⟨u,-⟩ := exists_sectionPair_whole q hX U.v U.et k ek.symm
  obtain ⟨v,-⟩ := exists_sectionPair_whole q hX V.v V.et l el.symm
  obtain ⟨P,a,b,r,-,h₁,h₂⟩ := etaleCompositeSectionPair_commonChart q g
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)) hX hY
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object W U.obj V.obj
    u v s t (sectionPair_whole_eq (g.vcomp q) hY W _ _)
  exact ⟨P,a,b,r,h₁,h₂⟩

set_option backward.isDefEq.respectTransparency false in
/-- For a stack over a scheme, two section pairs to affine scheme charts locally lift simultaneously to an affine scheme chart on a covering sieve of their common source. -/
theorem frameAffineCommonPair
    {X Y : StackInGroupoids.{0}} {S : Scheme.{0}} (q : StackInGroupoids.Hom X (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (U V : FrameSchemeChart X)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf g U.obj hX hY).obj (op W))
    (t : (sectionPairPresheaf g V.obj hX hY).obj (op W)) :
    ∃ T : Sieve W, T ∈ etaleTopology Y.toSchPseudofunctor W ∧
      ∀ ⦃W'⦄ (d : W' ⟶ W), T d →
      ∃ (A : FrameSchemeChart X) (a : A.obj ⟶ U.obj) (b : A.obj ⟶ V.obj)
        (r : (sectionPairPresheaf g A.obj hX hY).obj (op W')),
        ((sectionPairFunctor g hX hY).map a).hom.app (op W') r =
          (sectionPairPresheaf g U.obj hX hY).map d.op s ∧
        ((sectionPairFunctor g hX hY).map b).hom.app (op W') r =
          (sectionPairPresheaf g V.obj hX hY).map d.op t := by
  obtain ⟨P,a,b,r,h₁,h₂⟩ := frameCommonSectionPair q hX hY g U V W s t
  let J := etaleTopology Y.toSchPseudofunctor
  let : HasWeakSheafify J (Type 1) := (instHasSheafifyType (J := J)).isRightAdjoint
  let : CategoryTheory.Limits.HasColimitsOfSize.{1,1} (Sheaf J (Type 1)) :=
    Sheaf.instHasColimitsOfSize
  have he := sectionPair_coveringSieve_epi g hX hY P _ ((frameSchemeChartsDense X).is_cover P)
  have hl := (Sheaf.isLocallySurjective_iff_epi _).2 he
  obtain ⟨T,hT,ht⟩ := Stacks.CategoryTheory.Sheaf.exists_sieve_of_isLocallySurjective_sigmaDesc _ hl r
  refine ⟨T,hT,?_⟩
  intro W' d hd
  obtain ⟨idx,z,hz⟩ := ht d hd
  obtain ⟨⟨A,l,m,hm⟩⟩ := idx.2
  let F := sectionPairFunctor g hX hY
  change l ≫ m = idx.1.2 at hm
  change (F.map idx.1.2).hom.app (op W') z = (F.obj P).obj.map d.op r at hz
  have aux {C} (f : P ⟶ C) :
      (F.map (m ≫ f)).hom.app (op W') ((F.map l).hom.app (op W') z) =
        (F.obj C).obj.map d.op ((F.map f).hom.app (op W) r) := by
    change (F.map l ≫ F.map (m ≫ f)).hom.app (op W') z = _
    rw [← F.map_comp,← Category.assoc,hm,F.map_comp]
    change (F.map f).hom.app (op W') ((F.map idx.1.2).hom.app (op W') z) = _
    rw [hz]
    exact ConcreteCategory.congr_hom ((F.map f).hom.naturality d.op) r
  subst s
  subst t
  exact ⟨A,m ≫ a,m ≫ b,(F.map l).hom.app (op W') z,aux a,aux b⟩

end HodgeAtoms
