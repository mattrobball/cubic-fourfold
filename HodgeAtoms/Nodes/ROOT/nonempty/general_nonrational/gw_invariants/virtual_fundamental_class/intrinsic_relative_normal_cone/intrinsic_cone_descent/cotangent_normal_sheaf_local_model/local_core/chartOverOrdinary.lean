module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverTriangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverModules
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

/-- The comparison on ordinary modules satisfies both the section formula and the triangle. -/
theorem chartOver_ordinary {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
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
    let P := SheafOfModules.overFunctor.{1} (ringCatSheaf RX) U
    let P' := SheafOfModules.overFunctor.{1} (ringCatSheaf RX) V
    let F := SheafOfModules.overMap.{1} (ringCatSheaf RX) g
    let m := etaleModuleTwoIso (f := V.v) (g := u₀.vcomp U.v) g.iso hX hV ≪≫
      etaleModuleCompIso U.v u₀ hX hU hV
    ∀ (j : D ≅ SheafOfModules.overFunctor (ringCatSheaf RU) Z ⋙ W),
      normalChartModulePullbackComparison hU Z j →
    ∃ (e : L ≅ R) (a : T ⋙ SheafOfModules.overFunctor (ringCatSheaf RU) Z ⋙ W ≅ F ⋙ S),
    (∀ Q, EtaleSiteHom.φ (e.hom.app Q).left = 𝟙 Q.V) ∧
    (∀ M Q (x : M.val.obj (op (R.obj Q))),
        ((a.hom.app M).val.app (op Q)) x = M.val.map (e.hom.app Q).op x) ∧
    let α : T ⋙ D ≅ F ⋙ S := Functor.isoWhiskerLeft T j ≪≫ a
    ∀ (i : Sheaf.modulePullback.{1} RX RU (inducedEtaleRingedToposMorphism U.v hX hU) ≅ P ⋙ T)
      (i' : Sheaf.modulePullback.{1} RX RV (inducedEtaleRingedToposMorphism V.v hX hV) ≅ P' ⋙ S),
      normalChartModulePullbackComparison hX U i →
      normalChartModulePullbackComparison hX V i' →
      ∀ M, m.hom.app M ≫ D.map (i.hom.app M) ≫ α.hom.app (P.obj M) ≫
        S.map ((SheafOfModules.overFunctorMap (ringCatSheaf RX) g).hom.app M) = i'.hom.app M := by
  intro u₀ Z L R hU hV RX RU RV T S W D P P' F m j hj
  obtain ⟨e, a, he, ha⟩ := chartOver_modules hX g h
  refine ⟨e, a, he, ha, ?_⟩
  intro α i i' hi hi' M
  exact chartOver_triangle hX g h e a he ha i i' j hi hi' hj M

end HodgeAtoms.Stack.CotangentLocal
