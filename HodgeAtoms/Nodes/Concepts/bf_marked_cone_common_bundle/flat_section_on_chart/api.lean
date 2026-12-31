module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_evaluation_iso
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_transport_map
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Scheme.Modules

open CategoryTheory.Sheaf MonoidalClosed
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false in
def MarkedFlatModuleSquare {Base U : Scheme.{0}}
    (F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    [∀ T : Over Base, IsGroupoid (G.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (site' : StackBigFlatSite Base G)
    (q : AsSmall.{1} F.CoGrothendieck) (p : AsSmall.{1} G.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (hp : (AsSmall.down.obj p).base.left = U)
    (E : AsSmall.{1} G.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck) (L : QuasicoherentSheaf U) :
    let P := normalSheafChartTests F q hq
    let Q := normalSheafChartTests G p hp
    let A := flatSlice_vectorModuleRealization F site q
    let B := flatSlice_vectorModuleRealization G site' p
    let S := site.structureSheafAsSmall.{0,1,1}.over q
    let R := site'.structureSheafAsSmall.{0,1,1}.over p
    let H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf S) := hq ▸ A.choose_spec.choose
    let I : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) := hp ▸ B.choose_spec.choose
    let M := H.obj L
    let N := I.obj L
    let A₀ := SheafOfModules.dual.{1} (R := S) M
    let B₀ := SheafOfModules.dual.{1} (R := R) N
    let T := site.structureSheafAsSmall.{0,1,1}
    let T' := site'.structureSheafAsSmall.{0,1,1}
    ∀ (X : SheafOfModules.{1} (ringCatSheaf T)) (Y : SheafOfModules.{1} (ringCatSheaf T'))
      (b : E.op ⋙ X.val.presheaf ⟶ Y.val.presheaf)
      (H₁ : (A₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T) q).obj X) → Prop)
      (H₂ : (B₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T') p).obj Y) → Prop) , Prop := by
  intro P Q A B S R H I M N A₀ B₀ T T' X Y b H₁ H₂
  exact (
    let P₀ := Over.post (X := q) (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q).base
    let Q₀ := Over.post (X := p) (AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget G) ⋙ Over.iteratedSliceForward (AsSmall.down.obj p).base
    (∀ (z : A₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T) q).obj X)
       (w : B₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T') p).obj Y),
      H₁ z → H₂ w → ∃ j : E.obj p ≅ q,
      let D := Over.post (X := p) E ⋙ Over.map j.hom
      let J := ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology).over q
      let K := ((AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _).inducedTopology site'.siteTopology).over p
      ∃ (_hc : D.IsContinuous K J) (_hcc : D.IsCocontinuous K J)
        (i : Q ≅ D ⋙ P) (a : D.op ⋙ S.obj ≅ R.obj)
        (φ : RingedToposMorphism S R) (ε : φ.geometric.L ≅ D.sheafPushforwardContinuous (Type 1) K J),
      let t : ringCatSheaf R ⟶ (D.sheafPushforwardContinuous RingCat.{1} K J).obj (ringCatSheaf S) :=
        ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
      let G₀ := SheafOfModules.pushforward.{1} t
      let U₀ := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose J (forget AddCommGrpCat.{1})
      ∃ Φ : modulePullback S R φ ≅ G₀,
      (∀ V x, φ.structureMap.hom.app V x =
        a.hom.app V ((ε.hom.app ((sheafCompose J (forget CommRingCat.{1})).obj S)).hom.app V x)) ∧
      (∀ (adj : modulePullback S R φ ⊣ moduleDirectImage φ),
        adj = modulePullbackDirectImageAdjunction S R φ → ∀ M,
        HEq (U₀.map (adj.homEquiv M (G₀.obj M) (Φ.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app (G₀.obj M))
          (φ.geometric.adj.homEquiv (U₀.obj M) _ (ε.hom.app (U₀.obj M)))) ∧
      (∀ V (c : (ringCatSheaf R).obj.obj (op V)), (i.hom.app V).left.appTop.hom
        (A.choose.hom.app (op (D.obj V)) ((t.hom.app (op V)).hom c)).down =
        (B.choose.hom.app (op V) c).down) ∧
      letI : (modulePullback S R φ).Monoidal := modulePullbackMonoidal S R φ
      ∀ e : G₀.obj M ≅ N,
        (∀ (V : Over p) (Y : Over q) (f : D.obj V ≅ Y) (W : U.Opens)
            (o : IsOpenImmersion (P₀.obj Y).hom) (h : HEq (P₀.obj Y).hom.opensRange W)
            (u : IsOpenImmersion (Q₀.obj V).hom) (k : HEq (Q₀.obj V).hom.opensRange W)
            (s : L.obj.val.obj (op W)) (x : M.val.obj (op Y)) (y : N.val.obj (op V)),
          (A.choose_spec.choose_spec.2.choose.hom.app (hq.symm ▸ L)).app (op Y)
            ((eqToHom (congrArg (fun T => T.val.obj (op Y))
              (chartTransportModuleObj hq A.choose_spec.choose L))) x) =
              ULift.up (chartNativeFlatOpenSection hq (P₀.obj Y) L W o h s) →
          (B.choose_spec.choose_spec.2.choose.hom.app (hp.symm ▸ L)).app (op V)
            ((eqToHom (congrArg (fun T => T.val.obj (op V))
              (chartTransportModuleObj hp B.choose_spec.choose L))) y) =
              ULift.up (chartNativeFlatOpenSection hp (Q₀.obj V) L W u k s) →
          e.hom.val.app (op V) (M.val.map f.hom.op x) = y) →
        let m := monoidalInternalDualComparison (modulePullback S R φ) M ≫
          (pre (Φ.app M ≪≫ e).inv).app (𝟙_ _)
        ∀ (V : Over p) (ξ : A₀.val.obj (op (D.obj V))),
          b.app (op V.left) (z.val.app (op (D.obj V)) ξ) =
            w.val.app (op V) ((Φ.inv.app A₀ ≫ m).val.app (op V) ξ)))

set_option backward.isDefEq.respectTransparency true in
theorem markedFlatAgreementOfSquare {Base U : Scheme.{0}}
    (F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    [∀ T : Over Base, IsGroupoid (G.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (site' : StackBigFlatSite Base G)
    (q : AsSmall.{1} F.CoGrothendieck) (p : AsSmall.{1} G.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (hp : (AsSmall.down.obj p).base.left = U)
    (E : AsSmall.{1} G.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck) (L : QuasicoherentSheaf U) :
    let P := normalSheafChartTests F q hq
    let Q := normalSheafChartTests G p hp
    let A := flatSlice_vectorModuleRealization F site q
    let B := flatSlice_vectorModuleRealization G site' p
    let S := site.structureSheafAsSmall.{0,1,1}.over q
    let R := site'.structureSheafAsSmall.{0,1,1}.over p
    let H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf S) := hq ▸ A.choose_spec.choose
    let I : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) := hp ▸ B.choose_spec.choose
    let M := H.obj L
    let N := I.obj L
    let A₀ := SheafOfModules.dual.{1} (R := S) M
    let B₀ := SheafOfModules.dual.{1} (R := R) N
    let T := site.structureSheafAsSmall.{0,1,1}
    let T' := site'.structureSheafAsSmall.{0,1,1}
    ∀ (X : SheafOfModules.{1} (ringCatSheaf T)) (Y : SheafOfModules.{1} (ringCatSheaf T'))
      (b : E.op ⋙ X.val.presheaf ⟶ Y.val.presheaf)
      (H₁ : (A₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T) q).obj X) → Prop)
      (H₂ : (B₀ ⟶ (SheafOfModules.overFunctor (ringCatSheaf T') p).obj Y) → Prop),
    MarkedFlatModuleSquare F G site site' q p hq hp E L X Y b H₁ H₂ →
      MarkedFlatArrowsAgree F G site site' q p hq hp E L X Y b H₁ H₂ := by
  refine @fun X Y b H₁ H₂ ha => ?_
  unfold MarkedFlatModuleSquare at ha
  unfold MarkedFlatArrowsAgree
  refine fun z w hz hw => ?_
  refine (ha z w hz hw).elim fun j h => ?_
  refine h.elim fun hc h => h.elim fun hcc h => h.elim fun i h =>
    h.elim fun a h => h.elim fun φ h => h.elim fun ε h => h.elim fun Φ h => ?_
  refine (markedFlatEvaluationIso F G site site' q p hq hp (Over.post (X := p) E ⋙ Over.map j.hom)
    L ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩ i h.2.2.1).elim fun e he => ?_
  refine he.elim fun he hp' => ?_
  refine h.elim fun ha h => h.elim fun hφ h => h.elim fun _ hs => ?_
  refine ⟨j, i, ?_⟩
  intro V x ξ η hξ hη
  have hev := hp' V x ξ η hξ hη
  with_reducible_and_instances have ht := (markedDualTransportMap (site.structureSheafAsSmall.{0,1,1}.over q)
      (site'.structureSheafAsSmall.{0,1,1}.over p) (Over.post (X := p) E ⋙ Over.map j.hom)
      a φ ε Φ ha hφ
      ((hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose :
        QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (site.structureSheafAsSmall.{0,1,1}.over q))).obj L)
      ((hp ▸ (flatSlice_vectorModuleRealization G site' p).choose_spec.choose :
        QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (site'.structureSheafAsSmall.{0,1,1}.over p))).obj L)
      e V ξ η (by with_unfolding_all exact hev))
  with_reducible_and_instances have hs' := hs e he V ξ
  with_reducible_and_instances have hfin := hs'.trans (congrArg (w.val.app (op V)) ht)
  exact hfin

end HodgeAtoms.Stack
