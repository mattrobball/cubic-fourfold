module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverMate.api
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
attribute [local irreducible] Sheaf.modulePullback inducedEtaleRingedToposMorphism
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The right component of a chart comparison realizes a specified differential
on opens if the slice formula holds for the marked models. -/
theorem chartOver_mate_right {X Base : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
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
    ∀ {P : u.U.Modules} {P' : v.U.Modules} (d : (Scheme.Modules.pullback f).obj P ⟶ P')
    (t : uliftModulePresheaf.{1} u.U.ringCatSheaf.obj P.val ≅
        schemeEtaleZariskiModulePresheaf u.U (T.obj M))
    (t' : uliftModulePresheaf.{1} v.U.ringCatSheaf.obj P'.val ≅
        schemeEtaleZariskiModulePresheaf v.U (S.obj N))
    {fix : (uliftModulePresheaf.{1} u.U.ringCatSheaf.obj P.val ≅
        schemeEtaleZariskiModulePresheaf u.U (T.obj M)) → Prop}
    {fix' : (uliftModulePresheaf.{1} v.U.ringCatSheaf.obj P'.val ≅
        schemeEtaleZariskiModulePresheaf v.U (S.obj N)) → Prop}
    {β₀ : F.obj M ⟶ N},
    (∃ z, fix z ∧ HEq t z) → (∃ z, fix' z ∧ HEq t' z) → β = β₀ →
    (∀ z z', fix z → fix' z' → ∀ b : F.obj M ⟶ N, b = β₀ →
      ∀ (O : u.U.Opens) (x : P.val.obj (op O)),
      let B := (sliceChartFunctor hX U).obj (OpenAt u.U O)
      let B' := (sliceChartFunctor hX V).obj (OpenAt v.U (f ⁻¹ᵁ O))
      ∀ l : (Over.map g).obj B' ⟶ B,
        b.val.app (op B') (M.val.map l.op (chartOpenTestSection hX u M (N := P) z O x)) =
          chartOpenTestSection hX v N (N := P') z' (f ⁻¹ᵁ O) (d.app _ (f.pullbackSections _ O x))) →
    ∀ (O : u.U.Opens) (x : P.val.obj (op O)),
      t'.hom.app (op (f ⁻¹ᵁ O)) (ULift.up (d.app _ (f.pullbackSections _ O x))) =
        chartMateSection f ((Sheaf.modulePullbackDirectImageAdjunction _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM u.U) (SDM v.U))).homEquiv _ _ k)
          O (t.hom.app (op O) (ULift.up x)) := by
  intro U V g u₀ Z L R hU hV RX RU RV T S W D F j hj e a ha α M N β k hk P P' d t t' fix fix' β₀ ht ht' hβ test
    O x
  have hu : fix t := ht.elim fun z hz => (eq_of_heq hz.2).symm ▸ hz.1
  have hv : fix' t' := ht'.elim fun z hz => (eq_of_heq hz.2).symm ▸ hz.1
  let y : P'.val.obj (op (f ⁻¹ᵁ O)) := d.app _ (f.pullbackSections P O x)
  with_reducible_and_instances
    exact chartOver_mate hX u v f cell h j hj e a ha M N β k hk t t' O x y
      (test t t' hu hv β hβ O x)

end HodgeAtoms.Stack.CotangentLocal
