module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.iso_coefficient
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.conormal_lift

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
theorem chartFrameCoefficient_conormal (hX : IsDeligneMumford X) (c : RelativeConeEmbeddingChart p)
    (Y : Mod(X.toSchPseudofunctor)) :
  letI := c.isClosedImmersion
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
    (mdl : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj c.i.conormal.obj.val ≅ schemeEtaleZariskiModulePresheaf c.U (model.obj M')),
      let conormalIso := c.i.conormalObjIsoPullbackKer.symm
      let conormalLift : uliftModulePresheaf.{1} c.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback c.i).obj c.i.ker.sheaf).val ⟶
        uliftModulePresheaf.{1} c.U.ringCatSheaf.obj c.i.conormal.obj.val :=
        PresheafOfModules.homMk
          (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
            AddCommGrpCat.uliftFunctor.{1, 0})
          (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
      HEq mEt.hom (conormalLift ≫ mdl.hom) →
      normalChartModulePullbackComparison hX Z ordinary →
      (∀ (W₀ : c.U.Opens) (x : L.obj (op W₀)),
        ((Sheaf.moduleDirectImage eps).map b.hom).val.app (op (opens.functor.obj W₀))
          (r.hom.app (op W₀) (ULift.up x)) = mEt.hom.app (op W₀) (ULift.up x)) →
      ordinary.hom.app Y' ≫ model.map g = (pull.map E.hom ≫ γ) ≫ b.hom →
      ∀ (s : c.i.conormal.obj.val.obj (op ⊤)),
          ∀ (ι : 𝟙_ (SheafOfModules.{1} (ringCatSheaf (R.over Z))) ⟶ res.obj Y)
          (e : Y.val.obj (op Z))
          (pair : (sectionPairPresheaf c.toSource Z hX hU).obj (op V)),
          (∃ f : B.left ⟶ Z, f = B.hom ∧ pair.1 = EtaleSiteHom.φ f ∧
            ∀ (Q : Scheme.{0}ᵒᵖ) (z : V.V.obj.obj Q),
              HEq (((Pseudofunctor.StrongTrans.isoApp pair.2.symm ⟨Q⟩).hom.toNatTrans).app
                (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
          γ.val.app (op V) (etaleSectionPullbackPub c.toSource hX hU Y Z V pair e) =
            (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (r.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app c.i.conormalObjIsoPullbackKer.hom ⊤ s))) →
          ι.val.app (op (Over.mk (𝟙 Z))) (1 : (ringCatSheaf (R.over Z)).obj.obj (op (Over.mk (𝟙 Z)))) = e →
          g.val.app (op B) ((ι ≫ res.map E.inv).val.app (op B) (1 : (ringCatSheaf (R.over Z)).obj.obj (op B))) =
            (uD.hom.app (model.obj M')).hom.app (op (opens.functor.obj ⊤)) (mdl.hom.app (op ⊤) (ULift.up s)) := by
  refine fun M M' r mEt ordinary b γ Y' E g mdl hc ho hb hf s ι e pair hp hγ he => ?_
  have cancel := @chartConormalLift_cancel _ _ c.i c.isClosedImmersion _ mEt mdl hc s
  have coeff := chartFrameCoefficient_iso_top hX c Y M M' r mEt ordinary b γ E g ι e _
    pair hp hγ ho (hb ⊤ _) hf he
  refine coeff.trans ?_
  exact congrArg _ cancel

end HodgeAtoms.Stack
