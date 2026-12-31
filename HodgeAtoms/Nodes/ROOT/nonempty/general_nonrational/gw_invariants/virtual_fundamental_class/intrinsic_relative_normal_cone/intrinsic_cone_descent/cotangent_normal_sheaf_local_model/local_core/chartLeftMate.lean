module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverMate.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalLiftMate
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
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The conormal component of a chart comparison realizes the pulled-back ideal map
on opens if the slice formula holds for the marked models. -/
theorem chartOver_mate_left {X Base : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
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
      (β : F.obj M ⟶ N)
      (k : D.obj (T.obj M) ⟶ S.obj N),
    α.hom.app M ≫ S.map β = k →

    let hi : IsClosedImmersion u.i := u.isClosedImmersion
    let hi₂ : IsClosedImmersion v.i := v.isClosedImmersion
    ∀ (r : v.P ⟶ u.P) (w : v.i ≫ r = f ≫ u.i),
    let P := u.i.conormal.obj
    let P' := v.i.conormal.obj
    let d := conormalSquareMap w
    let I := (Scheme.Modules.pullback u.i).obj u.i.ker.sheaf
    let I' := (Scheme.Modules.pullback v.i).obj v.i.ker.sheaf
    ∀ (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj I.val ≅
        schemeEtaleZariskiModulePresheaf u.U (T.obj M))
    (t' : uliftModulePresheaf.{1} v.U.ringCatSheaf.obj I'.val ≅
        schemeEtaleZariskiModulePresheaf v.U (S.obj N))
    {fix : (uliftModulePresheaf.{1} u.U.ringCatSheaf.obj P.val ≅
        schemeEtaleZariskiModulePresheaf u.U (T.obj M)) → Prop}
    {fix' : (uliftModulePresheaf.{1} v.U.ringCatSheaf.obj P'.val ≅
        schemeEtaleZariskiModulePresheaf v.U (S.obj N)) → Prop}
    {β₀ : F.obj M ⟶ N},
    (∃ z, fix z ∧ HEq t.hom (conormalLift (i := u.i) ≫ z.hom)) → (∃ z, fix' z ∧ HEq t'.hom (conormalLift (i := v.i) ≫ z.hom)) → β = β₀ →
    (∀ z z', fix z → fix' z' → ∀ b : F.obj M ⟶ N, b = β₀ →
      ∀ (O : u.U.Opens) (x : P.val.obj (op O)),
      let B := (sliceChartFunctor hX U).obj (OpenAt u.U O)
      let B' := (sliceChartFunctor hX V).obj (OpenAt v.U (f ⁻¹ᵁ O))
      ∀ l : (Over.map g).obj B' ⟶ B,
        b.val.app (op B') (M.val.map l.op (chartOpenTestSection hX u M (N := P) z O x)) =
          chartOpenTestSection hX v N (N := P') z' (f ⁻¹ᵁ O) (d.app _ (f.pullbackSections _ O x))) →
    let δ := (Scheme.Modules.pullback f).map u.i.conormalObjIsoPullbackKer.inv ≫
      d ≫ v.i.conormalObjIsoPullbackKer.hom
    ∀ (O : u.U.Opens) (x : Γ(I, O)),
      t'.hom.app (op (f ⁻¹ᵁ O)) (ULift.up (δ.app _ (f.pullbackSections _ O x))) =
        chartMateSection f ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM u.U) (SDM v.U))).homEquiv _ _ k)
          O (t.hom.app (op O) (ULift.up x)) := by

  refine fun j hj e a ha M N β k hk r w t t' fix fix' β₀ ht ht' hβ test => ?_
  have hi := u.isClosedImmersion
  have hi₂ := v.isClosedImmersion
  refine ht.elim fun b hb₀ => ?_
  refine ht'.elim fun b' hb₁ => ?_
  with_reducible_and_instances
    have hs := fun (O : u.U.Opens) (x : u.i.conormal.obj.val.obj (op O)) =>
      chartOver_mate hX u v f cell h j hj e a ha M N β k hk b b' O x _
        (test b b' hb₀.1 hb₁.1 β hβ O x)
    refine @conormalLift_chartMate u.U u.P v.U v.P u.i v.i f r hi hi₂ w
      _ _ t t' b b' hb₀.2 hb₁.2 _ ?_
  exact hs
end HodgeAtoms.Stack.CotangentLocal
