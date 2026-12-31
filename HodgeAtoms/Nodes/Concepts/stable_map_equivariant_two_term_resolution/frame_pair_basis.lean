module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_cover_refinement_of_cover

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A cover-dense family remains cover-dense after retaining the members admitting a section pair to a member of a fixed cover-dense family on the target stack. -/
theorem frameDenseSectionPairs
    {X Y : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) {I : Type 1} {J : Type*}
    (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V : J → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hu : (inducedFunctor U).IsCoverDense (etaleTopology X.toSchPseudofunctor))
    (hv : (inducedFunctor V).IsCoverDense (etaleTopology Y.toSchPseudofunctor)) :
    (inducedFunctor (fun j : {j // ∃ i, Nonempty
      ((sectionPairPresheaf g (U i) hX hY).obj (op (V j)))} => V j.val)).IsCoverDense
        (etaleTopology Y.toSchPseudofunctor) := by
  have hc : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i : ULift.{2} I => U i.down) := by
    intro W
    refine (etaleTopology _).superset_covering ?_ (hu.is_cover W)
    rintro T f ⟨⟨i,t,_,_⟩⟩
    exact ⟨⟨i⟩,⟨t⟩⟩
  constructor
  intro W
  obtain ⟨S,hS,hs⟩ := sectionPairCoverRefinementOfCover g hX hY _ _ hc W
  refine (etaleTopology _).transitive hS _ ?_
  intro T f hf
  obtain ⟨i,⟨s⟩⟩ := hs f hf
  refine (etaleTopology _).superset_covering ?_ (hv.is_cover T)
  rintro B k ⟨⟨j,l,r,he⟩⟩
  refine ⟨⟨⟨j,⟨i.down,⟨(sectionPairPresheaf g (U i.down) hX hY).map r.op s⟩⟩⟩,l,r ≫ f,?_⟩⟩
  rw [← Category.assoc]
  simp [he]

set_option backward.isDefEq.respectTransparency false in
/-- An affine scheme together with a representable étale map to the stack. -/
structure FrameSchemeChart (X : StackInGroupoids.{0}) where
  U : Scheme.{0}
  v : StackInGroupoids.Hom (schemeStack U) X
  [aff : IsAffine U]
  et : IsRepresentableWith (HoldsViaSome @Etale) v

variable {X Y : StackInGroupoids.{0}}

set_option backward.isDefEq.respectTransparency false in
/-- The small étale site object of a scheme chart. -/
def FrameSchemeChart.obj (V : FrameSchemeChart X) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
  ⟨AlgSpace.ofScheme.obj V.U,V.v,V.et⟩

set_option backward.isDefEq.respectTransparency false in
/-- The family of all affine scheme charts is cover-dense in the small étale site. -/
theorem frameSchemeChartsDense (X : StackInGroupoids.{0}) :
    (inducedFunctor (FrameSchemeChart.obj (X := X))).IsCoverDense
      (etaleTopology X.toSchPseudofunctor) :=
  frameAffineCoverDense (M := X) _ (fun U hU v hv => ⟨{ U := U, v := v, aff := hU, et := hv },rfl⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A scheme chart admits a section pair along a stack morphism to some affine scheme chart of the target. -/
def frameHasSectionPair
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (V : FrameSchemeChart Y) : Prop :=
  ∃ U : FrameSchemeChart X, Nonempty ((sectionPairPresheaf g U.obj hX hY).obj (op V.obj))

set_option backward.isDefEq.respectTransparency false in
/-- Affine charts admitting section pairs for both of two stack morphisms form a cover-dense family. -/
theorem frameDenseTwoPairs
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (i j : StackInGroupoids.Hom Y X) :
    (inducedFunctor (fun W : {V : FrameSchemeChart Y // frameHasSectionPair hX hY i V ∧
      frameHasSectionPair hX hY j V} => W.val.obj)).IsCoverDense (etaleTopology Y.toSchPseudofunctor) := by
  have hi := frameDenseSectionPairs hX hY i _ _ (frameSchemeChartsDense X) (frameSchemeChartsDense Y)
  have hj := frameDenseSectionPairs hX hY j _ _ (frameSchemeChartsDense X) hi
  constructor
  intro W
  refine (etaleTopology _).superset_covering ?_ (hj.is_cover W)
  rintro T f ⟨⟨⟨⟨V,p⟩,q⟩,a,b,e⟩⟩
  exact ⟨⟨⟨V,p,q⟩,a,b,e⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Affine charts admitting section pairs for three given stack morphisms form a cover-dense family. -/
theorem frameDenseThreePairs
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (i j k : StackInGroupoids.Hom Y X) :
    (inducedFunctor (fun W : {V : FrameSchemeChart Y // frameHasSectionPair hX hY i V ∧
      frameHasSectionPair hX hY j V ∧ frameHasSectionPair hX hY k V} => W.val.obj)).IsCoverDense
        (etaleTopology Y.toSchPseudofunctor) := by
  have hi := frameDenseSectionPairs hX hY i _ _ (frameSchemeChartsDense X)
    (frameDenseTwoPairs hX hY j k)
  constructor
  intro W
  refine (etaleTopology _).superset_covering ?_ (hi.is_cover W)
  rintro T f ⟨⟨⟨⟨V,q⟩,p⟩,a,b,e⟩⟩
  exact ⟨⟨⟨V,p,q⟩,a,b,e⟩⟩

end HodgeAtoms
