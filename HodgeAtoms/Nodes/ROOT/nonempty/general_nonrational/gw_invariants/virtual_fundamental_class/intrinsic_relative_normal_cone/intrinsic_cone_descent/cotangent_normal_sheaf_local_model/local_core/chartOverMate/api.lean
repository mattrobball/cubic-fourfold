module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartMateOfPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOpenTestSection.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOpenTestValue
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal

open HodgeAtoms.SchemeEtaleZariski
set_option quotPrecheck false
attribute [local irreducible] schemeEtaleZariskiModulePresheaf
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "OpenAt" S:arg W:arg =>
  (zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.v
    ((schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))).object.isEtale).obj W
set_option cleanup.letToHave false in
/-- Evaluation on all slice arrows over opens computes the Zariski adjunction mate. -/
theorem chartOver_mate {X Base : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {p : X.toSchPseudofunctor ⟶ Base.toSchPseudofunctor}
    (u v : RelativeConeEmbeddingChart p) (f : v.U ⟶ u.U)
    (cell : (show (schemeStack v.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor from v.toSource) ≅ schemeStackMap f ≫ u.toSource)
    (h : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap f)) :
    let U := (normalSheafChartEtaleObject u).object
    let V := (normalSheafChartEtaleObject v).object
    let g : V ⟶ U := (⟨AlgSpace.ofScheme.map f, cell⟩ : EtaleSiteHom V U)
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
    ∀ (M : SheafOfModules.{1} (ringCatSheaf (RX.over U)))
      (N : SheafOfModules.{1} (ringCatSheaf (RX.over V)))
      (β : F.obj M ⟶ N) (k : D.obj (T.obj M) ⟶ S.obj N),
    α.hom.app M ≫ S.map β = k →
    ∀ {P : u.U.Modules} {P' : v.U.Modules}
      (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj P.val ≅
        schemeEtaleZariskiModulePresheaf u.U (T.obj M))
      (t' : uliftModulePresheaf.{1} v.U.ringCatSheaf.obj P'.val ≅
        schemeEtaleZariskiModulePresheaf v.U (S.obj N))
      (O : u.U.Opens) (x : P.val.obj (op O)) (y : P'.val.obj (op (f ⁻¹ᵁ O))),
    let B := (sliceChartFunctor hX U).obj (OpenAt u.U O)
    let B' := (sliceChartFunctor hX V).obj (OpenAt v.U (f ⁻¹ᵁ O))
    (∀ l : (Over.map g).obj B' ⟶ B,
      β.val.app (op B') (M.val.map l.op (chartOpenTestSection hX u M (N := P) t O x)) =
        chartOpenTestSection hX v N (N := P') t' (f ⁻¹ᵁ O) y) →
    t'.hom.app (op (f ⁻¹ᵁ O)) (ULift.up y) =
      chartMateSection f ((Sheaf.modulePullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM u.U) (SDM v.U))).homEquiv _ _ k)
        O (t.hom.app (op O) (ULift.up x)) := by
  intro U V g u₀ Z L R hU hV RX RU RV T S W D F j hj e a ha α M N β k hk
  intro P P' t t' O x y B B' hs
  refine chartMateSection_of_pair f (T.obj M) (S.obj N) k O _ _ ?_
  intro q
  refine chartOver_section hX (U := U) (V := V) g h j hj e a ha M N β k hk
    (OpenAt u.U O) (OpenAt v.U (f ⁻¹ᵁ O)) q
    (chartOpenTestValue hX u M O (t.hom.app (op O) (ULift.up x)))
    (chartOpenTestValue hX v N (f ⁻¹ᵁ O) (t'.hom.app (op (f ⁻¹ᵁ O)) (ULift.up y))) ?_
  intro l
  have hl := hs l
  rw [chartOpenTestSection_eq, chartOpenTestSection_eq] at hl
  exact hl

end HodgeAtoms.Stack.CotangentLocal
