module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.frame_coefficient

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the transported conormal representative on one frame section
after a change of frame is its specified coefficient in the full-open module model. -/
theorem chartFrameCoefficient_iso_top (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p)
    (Y : Mod(X.toSchPseudofunctor)) :
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject c).object
  let hU : IsDeligneMumford (schemeStack c.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism c.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack c.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let trivialChart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack c.U).toSchPseudofunctor c.U trivialChart.v trivialChart.isEtale
  let opens : c.U.Opens ≌ AsSmall.{1} c.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism c.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z
  let model := normalChartSliceModules hX Z
  let V := opensSite.obj ⊤
  let B := (sliceChartFunctor hX Z).obj V
  let L := ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val
  ∀ (M : Mod((schemeStack c.U).toSchPseudofunctor))
    (M' : SheafOfModules.{1} (ringCatSheaf (R.over Z)))
    (r : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj L ≅ schemeEtaleZariskiModulePresheaf c.U M)
    (mEt : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj L ≅ schemeEtaleZariskiModulePresheaf c.U (model.obj M'))
    (ordinary : pull ≅ res ⋙ model) (b : M ≅ model.obj M')
    (γ : pull.obj Y ⟶ M) {Y' : Mod(X.toSchPseudofunctor)} (E : Y' ≅ Y) (g : res.obj Y' ⟶ M')
    (ι : 𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶ res.obj Y)
    (e : Y.val.obj (op Z)) (w : L.obj (op ⊤))
    (pt : (sectionPairPresheaf c.toSource Z hX hU).obj (op V)),
    (∃ f : B.left ⟶ Z, f = B.hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : V.V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    γ.val.app (op V) (etaleSectionPullbackPub c.toSource hX hU Y Z V pt e) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (r.hom.app (op ⊤) (ULift.up w)) →
    normalChartModulePullbackComparison hX Z ordinary →
    ((Sheaf.moduleDirectImage eps).map b.hom).val.app (op (opens.functor.obj ⊤))
      (r.hom.app (op ⊤) (ULift.up w)) = mEt.hom.app (op ⊤) (ULift.up w) →
    ordinary.hom.app Y' ≫ model.map g = (pull.map E.hom ≫ γ) ≫ b.hom →
    ι.val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = e →
    g.val.app (op B) ((ι ≫ res.map E.inv).val.app (op B) (1 : (ringCatSheaf (R.over Z)).obj.obj (op B))) =
      (uD.hom.app (model.obj M')).hom.app (op (opens.functor.obj ⊤)) (mEt.hom.app (op ⊤) (ULift.up w)) := by
  intro R Z hU RU η pull trivialChart opensSite opens eps uD res model V B L
    M M' r mEt ordinary b γ Y' E g ι e w pt hp hγ ho hb hg he
  set_option backward.isDefEq.respectTransparency true in
  · have changeFrame {C D T : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} T]
        {P : C ⥤ T} {R : C ⥤ D} {F : D ⥤ T} (a : P ≅ R ⋙ F) {X Y : C} (e : X ≅ Y)
        {M : T} {M' : D} (b : M ≅ F.obj M') (γ : P.obj Y ⟶ M) (j : R.obj X ⟶ M')
        (hj : a.hom.app X ≫ F.map j = (P.map e.hom ≫ γ) ≫ b.hom) :
        a.hom.app Y ≫ F.map (R.map e.inv ≫ j) = γ ≫ b.hom := by
      have hn := a.hom.naturality e.inv
      dsimp only [Functor.comp_map] at hn
      rw [Functor.map_comp, ← Category.assoc, ← hn, Category.assoc, hj,
        ← Category.assoc, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    have hs := changeFrame (R := res) (F := model) ordinary E b γ g hg
    have step := chartFrameCoefficient_top hX c Y M M' r mEt ordinary b γ (res.map E.inv ≫ g) e w pt
    with_reducible_and_instances
      have step₁ := step hp
      have step₂ := step₁ hγ
      have step₃ := step₂ ho hb
    have hc := step₃ hs
    with_reducible_and_instances
      refine Eq.trans ?_ hc
    let A := SheafOfModules.{1} (ringCatSheaf (R.over Z))
    let O := ringCatSheaf (R.over Z)
    let B₀ := Over.mk (𝟙 Z)
    let f : B ⟶ B₀ := Over.homMk B.hom (Category.comp_id _)
    have hι : ι.val.app (op B) (1 : O.obj.obj (op B)) = Y.val.map B.hom.op e := by
      have ho' : (𝟙_ A).val.map f.op (1 : O.obj.obj (op B₀)) = (1 : O.obj.obj (op B)) :=
        map_one (O.obj.map f.op).hom
      rw [← he]
      exact (congrArg (ι.val.app (op B)) ho'.symm).trans
        (PresheafOfModules.naturality_apply ι.val f.op _)
    exact congrArg ((res.map E.inv ≫ g).val.app (op B)) hι

end HodgeAtoms.Stack
