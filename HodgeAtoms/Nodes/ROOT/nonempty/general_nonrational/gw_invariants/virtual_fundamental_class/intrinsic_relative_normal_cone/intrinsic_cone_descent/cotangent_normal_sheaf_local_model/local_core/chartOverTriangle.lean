module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverTriangleEval

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverHomExt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PowerPresentationSequences
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

/-- On modules restricted from the stack the change of chart agrees with
the pullback comparison given by composition and the source cell. -/
theorem chartOver_triangle {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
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
    ∀ (e : L ≅ R) (a : T ⋙ SheafOfModules.overFunctor (ringCatSheaf RU) Z ⋙ W ≅ F ⋙ S),
    (∀ Q, EtaleSiteHom.φ (e.hom.app Q).left = 𝟙 Q.V) →
    (∀ M Q (x : M.val.obj (op (R.obj Q))),
        ((a.hom.app M).val.app (op Q)) x = M.val.map (e.hom.app Q).op x) →
    ∀ (b : Sheaf.modulePullback.{1} RX RU (inducedEtaleRingedToposMorphism U.v hX hU) ≅ P ⋙ T)
      (b' : Sheaf.modulePullback.{1} RX RV (inducedEtaleRingedToposMorphism V.v hX hV) ≅ P' ⋙ S)
      (j : D ≅ SheafOfModules.overFunctor (ringCatSheaf RU) Z ⋙ W),
      normalChartModulePullbackComparison hX U b →
      normalChartModulePullbackComparison hX V b' →
      normalChartModulePullbackComparison hU Z j →
    ∀ M : SheafOfModules.{1} (ringCatSheaf RX), (etaleModuleTwoIso (f := V.v) (g := u₀.vcomp U.v) (Y := ofAlgSpace V.V) g.iso hX hV).hom.app M ≫
      (etaleModuleCompIso (Z := ofAlgSpace V.V) U.v u₀ hX hU hV).hom.app M ≫ D.map (b.hom.app M) ≫
      j.hom.app (T.obj (P.obj M)) ≫ a.hom.app (P.obj M) ≫
      S.map ((SheafOfModules.overFunctorMap (ringCatSheaf RX) g).hom.app M) = b'.hom.app M := by
  intro u₀ Z L R hU hV RX RU RV T S W D P P' F e a he ha b b' j hb hb' hj M
  refine chartOver_hom_ext hX V b' hb' M _ ?_
  intro Q
  let A := (R.obj Q).left
  let B := ((sliceChartFunctor hU Z).obj Q).left
  let s : (sectionPairPresheaf U.v A hX hU).obj (op B) :=
    ⟨𝟙 Q.V, (EtaleSiteHom.iso (𝟙 A)).symm⟩
  let t : (sectionPairPresheaf u₀ B hU hV).obj (op Q) :=
    ⟨𝟙 Q.V, (EtaleSiteHom.iso (𝟙 B)).symm⟩
  let c := etaleCompositeSectionPair U.v u₀ hX hU hV A B Q s t
  let d : (sectionPairPresheaf V.v A hX hV).obj (op Q) :=
    ⟨c.1, c.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q.v g.iso.symm⟩
  refine ⟨A, d, ?_, ?_⟩
  · rw [chartOver_pair hX g h e Q (he Q)]
    exact (inferInstance : IsIso ((Over.forget U).map (e.app Q).hom))
  intro y
  have hp := chartOver_pair hX g h e Q (he Q)
  dsimp only at hp
  rw [hp]
  simp only [Stacks.Root.SheafOfModules.comp_val_app_apply]
  have h₀ := chartOver_triangle_eval hX hU hV U.v u₀ V.v g.iso M _ (b.hom.app M) A B Q s t y
  dsimp only at h₀
  erw [h₀]
  have hh := chartOver_identity hX U b hb M B y
  dsimp only at hh
  erw [hh]
  have hh' := chartOver_identity hU Z j hj (T.obj (P.obj M)) Q y
  dsimp only at hh'
  refine Eq.trans (congrArg ((a.hom.app (P.obj M)).val.app (op Q)) hh') ?_
  exact ha (P.obj M) Q y

end HodgeAtoms.Stack.CotangentLocal
