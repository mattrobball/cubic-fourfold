module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.base_change.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The total space of the pulled-back bundle maps to the total space of `V` over the
base, and the resulting square over the projection of `V` and `g` is 2-Cartesian with
apex the total stack of the pulled-back bundle. -/
@[blueprint "dm_vector_bundle_pullback_cartesian"]
theorem dmVectorBundlePullbackCartesian
    {K : Type u} [Field K]
    {X X' : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (g : StackOver.Hom X' X)
    (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (W : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r
      (stackFiniteLocallyFree_pullback g.left M)) :
    ∃ (gV : StackOver.Hom
        (⟨W.total, W.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K)))
        (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
      (eV : (gV.left ≫ V.proj : W.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
        W.proj ≫ g.left)
      (sqV : TwoCartesianSquare V.proj g.left),
      sqV.apex = W.total.toSchPseudofunctor ∧
        HEq sqV.fst gV.left ∧ HEq sqV.snd W.proj ∧ HEq sqV.comm eV := by
  let F_V : X.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    (bundleSectionSheaf X.X M).obj ⋙ CategoryTheory.forget AddCommGrpCat
  let F_W : X'.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M)).obj ⋙
      CategoryTheory.forget AddCommGrpCat
  have hα : F_W = (Pseudofunctor.CoGrothendieck.map g.left).op ⋙ F_V := by
    dsimp only [F_W, F_V]
    rw [bundleSectionSheaf_obj, bundleSectionSheaf_obj]
    rfl
  obtain ⟨L, hL, sq, hcomm⟩ :=
    cartesianBundleSectionStack_baseChangeSquareAt g.left
      (bundleSectionSheaf X'.X (stackFiniteLocallyFree_pullback g.left M))
      (bundleSectionSheaf X.X M) (eqToIso hα)
  have hbase : L ≫ V.proj.vcomp X.toBase = W.proj.vcomp X'.toBase := by
    change L.vcomp (V.proj.vcomp X.toBase) = W.proj.vcomp X'.toBase
    erw [← strongTrans_vcomp_assoc]
    change (L ≫ V.proj).vcomp X.toBase = W.proj.vcomp X'.toBase
    change L ≫ V.proj = W.proj ≫ g.left at hL
    rw [hL]
    change (W.proj ≫ g.left).vcomp X.toBase = W.proj.vcomp X'.toBase
    have hg : Pseudofunctor.StrongTrans.vcomp (Over.Hom.left g) X.toBase = X'.toBase := Over.w g
    erw [strongTrans_vcomp_assoc, hg]
    rfl
  let gV : StackOver.Hom
      (⟨W.total, W.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K)))
      (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) :=
    Over.homMk L hbase
  have hcomm_heq : HEq sq.square.comm sq.comm := (TwoCartesianSquareAt.comm_heq sq).symm
  refine ⟨gV, eqToIso hL, sq.square, sq.apex_eq, ?_, sq.snd_heq, ?_⟩
  · exact sq.fst_heq
  · exact hcomm_heq.trans (heq_of_eq hcomm)

end HodgeAtoms.Stack
