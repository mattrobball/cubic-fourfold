module

public import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentDenseSubsite
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteTypeLocality
import StacksFrontier.CategoryTheory.Sites.SliceTopos.IteratedSliceSheafification
import StacksFrontier.CategoryTheory.Sites.Topos.ToposReplacement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

universe u v

namespace HodgeAtoms.Stack

set_option profiler true in
set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition from a relative differential chart's scheme-object site to the
stack site, after slicing at one of the selected generator objects, is a dense subsite. -/
theorem relativeChartPostDense
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object)) :
    (Over.post (X := Q) (relativeChartSiteFunctor V)).IsDenseSubsite
      ((schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor).over Q)
      ((etaleTopology X.toSchPseudofunctor).over
        ((relativeChartSiteFunctor V).obj Q)) := by
  classical
  let J := etaleTopology X.toSchPseudofunctor
  let A := (ofAlgSpace V.V).toSchPseudofunctor
  let Jc := schemeObjectSite A
  let F := relativeChartSiteFunctor V
  let I := inducedFunctor (fun T : SchemeChartEtaleObjectData A => T.object)
  let G₀ := sliceChartFunctor hX V
  let G := I ⋙ G₀
  let H₀ := Over.post (X := Q) G
  let E := Over.iteratedSliceEquiv (G.obj Q)
  have hF : F = G ⋙ Over.forget V := by
    refine CategoryTheory.Functor.ext (F := F) (G := G ⋙ Over.forget V)
      ?_ ?_
    · intro T
      change (relativeChartSiteFunctor V).obj T =
        ((sliceChartFunctor hX V).obj (I.obj T)).left
      rfl
    · intro T T' a
      simp only [CategoryTheory.eqToHom_refl, Category.id_comp, Category.comp_id]
      change (relativeChartSiteFunctor V).map a =
        ((sliceChartFunctor hX V).map (I.map a)).left
      rfl
  haveI : I.IsDenseSubsite Jc (etaleTopology A) := schemeChartsDense V.V
  haveI : G₀.IsDenseSubsite (etaleTopology A) (J.over V) := sliceChartDense hX V
  haveI : G.IsDenseSubsite Jc (J.over V) :=
    Stacks.CategoryTheory.Functor.isDenseSubsite_comp Jc (etaleTopology A) (J.over V) I G₀
  haveI : H₀.IsDenseSubsite (Jc.over Q) ((J.over V).over (G.obj Q)) :=
    Stacks.Sites.overPost_isDenseSubsite G Q
  have hEraw : E.functor.IsDenseSubsite ((J.over V).over (G.obj Q))
      (J.over (G.obj Q).left) := by
    have hFwd : E.functor.IsCocontinuous ((J.over V).over (G.obj Q))
        (J.over (G.obj Q).left) :=
      CategoryTheory.instIsCocontinuousOverLeftIteratedSliceForwardOver
        (J := J) (G.obj Q)
    have hBwd : E.inverse.IsCocontinuous (J.over (G.obj Q).left)
        ((J.over V).over (G.obj Q)) :=
      CategoryTheory.instIsCocontinuousOverLeftIteratedSliceBackwardOver
        (J := J) (G.obj Q)
    exact @CategoryTheory.Equivalence.isDenseSubsite_functor_of_isCocontinuous
      _ _ ((J.over V).over (G.obj Q)) _ _ (J.over (G.obj Q).left) E hFwd hBwd
  have hcomp : (H₀ ⋙ E.functor).IsDenseSubsite (Jc.over Q)
      (J.over (G.obj Q).left) :=
    Stacks.CategoryTheory.Functor.isDenseSubsite_comp
      (Jc.over Q) ((J.over V).over (G.obj Q)) (J.over (G.obj Q).left) H₀ E.functor
  exact Eq.mpr
    (congrArg
      (fun F => (Over.post (X := Q) F).IsDenseSubsite
        (Jc.over Q) (J.over (F.obj Q))) hF)
    hcomp

end HodgeAtoms.Stack
