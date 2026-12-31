module
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverRestrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverModules
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A map obtained by restricting a slice morphism along a chart change
has the prescribed value on a section pair if all compatible test arrows do. -/
theorem chartOver_section {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (g : V ⟶ U)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (Pseudofunctor.ofPresheafMap g.φ.hom)) :
    let u₀ : StackInGroupoids.Hom (ofAlgSpace V.V) (ofAlgSpace U.V) := Pseudofunctor.ofPresheafMap g.φ.hom
    let Z : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor :=
      ⟨V.V, u₀, h⟩
    let L := sliceChartFunctor hX V ⋙ Over.map g
    let R := sliceChartFunctor (algebraicSpace_isDeligneMumford U.V) Z ⋙
      Over.forget Z ⋙ sliceChartFunctor hX U
    let hU := algebraicSpace_isDeligneMumford U.V
    let hV := algebraicSpace_isDeligneMumford V.V
    let RX := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (ofAlgSpace U.V).toSchPseudofunctor
    let RV := structureSheafCommRing (ofAlgSpace V.V).toSchPseudofunctor
    let T := normalChartSliceModules hX U
    let S := normalChartSliceModules hX V
    let W := normalChartSliceModules hU Z
    let D := Sheaf.modulePullback.{1} RU RV (inducedEtaleRingedToposMorphism u₀ hU hV)
    let F := SheafOfModules.overMap.{1} (ringCatSheaf RX) g
    ∀ (j : D ≅ SheafOfModules.overFunctor (ringCatSheaf RU) Z ⋙ W),
      normalChartModulePullbackComparison hU Z j →
    ∀ (e : L ≅ R) (a : T ⋙ SheafOfModules.overFunctor (ringCatSheaf RU) Z ⋙ W ≅ F ⋙ S),
    (∀ M Q (x : M.val.obj (op (R.obj Q))),
        ((a.hom.app M).val.app (op Q)) x = M.val.map (e.hom.app Q).op x) →
    let α : T ⋙ D ≅ F ⋙ S := Functor.isoWhiskerLeft T j ≪≫ a
    ∀ (M : SheafOfModules.{1} ((ringCatSheaf RX).over U))
      (N : SheafOfModules.{1} ((ringCatSheaf RX).over V))
      (β : F.obj M ⟶ N) (k : D.obj (T.obj M) ⟶ S.obj N),
    α.hom.app M ≫ S.map β = k →
    ∀ (A : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
      (Q : AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (s : (sectionPairPresheaf u₀ A hU hV).obj (op Q))
      (x : M.val.obj (op ((sliceChartFunctor hX U).obj A)))
      (y : N.val.obj (op ((sliceChartFunctor hX V).obj Q))),
    (∀ l : L.obj Q ⟶ (sliceChartFunctor hX U).obj A,
      β.val.app (op ((sliceChartFunctor hX V).obj Q)) (M.val.map l.op x) = y) →
    k.val.app (op Q) (etaleSectionPullbackPub u₀ hU hV (T.obj M) A Q s x) = y := by
  intro u₀ Z L R hU hV RX RU RV T S W D F j hj e a ha α M N β k hk A Q s x y hy
  let f : ((sliceChartFunctor hU Z).obj Q).left ⟶ A := ⟨s.1, s.2.symm⟩
  let l := (e.hom.app Q) ≫ (sliceChartFunctor hX U).map f
  have hl := hy l
  have hr := chartOver_restrict hU Z j hj (T.obj M) A Q s x
  dsimp only at hr
  subst k
  refine Eq.trans (congrArg ((S.map β).val.app (op Q))
    (congrArg ((a.hom.app M).val.app (op Q)) hr)) ?_
  refine Eq.trans (congrArg ((S.map β).val.app (op Q))
    (ha M Q (M.val.map ((sliceChartFunctor hX U).map f).op x))) ?_
  dsimp only [l] at hl
  rw [op_comp, M.val.map_comp] at hl
  exact hl

end HodgeAtoms.Stack.CotangentLocal
