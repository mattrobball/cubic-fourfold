module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_evaluation_iso
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_transport_map
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual.compatibility
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual.compatibility
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Scheme.Modules

open CategoryTheory.Sheaf MonoidalClosed
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency true in
theorem markedSquareAtChart {Base U : Scheme.{0}}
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
    ∀ j : E.obj p ≅ q,
      let D := Over.post (X := p) E ⋙ Over.map j.hom
      let J := ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology).over q
      let K := ((AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _).inducedTopology site'.siteTopology).over p
      ∀ [D.IsEquivalence] [D.IsContinuous K J] [D.IsCocontinuous K J]
        (i : Q ≅ D ⋙ P) (a : D.op ⋙ S.obj ≅ R.obj)
        (φ : RingedToposMorphism S R) (ε : φ.geometric.L ≅ D.sheafPushforwardContinuous (Type 1) K J),
      let t : ringCatSheaf R ⟶ (D.sheafPushforwardContinuous RingCat.{1} K J).obj (ringCatSheaf S) :=
        ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{1})⟩
      let G₀ := SheafOfModules.pushforward.{1} t
      let U₀ := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose J (forget AddCommGrpCat.{1})
      ∀ Φ : modulePullback S R φ ≅ G₀,
      (∀ V x, φ.structureMap.hom.app V x =
        a.hom.app V ((ε.hom.app ((sheafCompose J (forget CommRingCat.{1})).obj S)).hom.app V x)) →
      (∀ (adj : modulePullback S R φ ⊣ moduleDirectImage φ),
        adj = modulePullbackDirectImageAdjunction S R φ → ∀ M,
        HEq (U₀.map (adj.homEquiv M (G₀.obj M) (Φ.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app (G₀.obj M))
          (φ.geometric.adj.homEquiv (U₀.obj M) _ (ε.hom.app (U₀.obj M)))) →
      (∀ V (c : (ringCatSheaf R).obj.obj (op V)), (i.hom.app V).left.appTop.hom
        (A.choose.hom.app (op (D.obj V)) ((t.hom.app (op V)).hom c)).down =
        (B.choose.hom.app (op V) c).down) →
      MarkedFlatDualCompatibility F G site site' q p hq hp E L X Y b H₁ H₂ j a →
      MarkedFlatModuleSquare F G site site' q p hq hp E L X Y b H₁ H₂ := by
  refine @fun X Y b H₁ H₂ j he hc hcc i a φ ε Φ ha hb hr hd => ?_
  unfold MarkedFlatDualCompatibility at hd
  unfold MarkedNativeFlatSectionTransport at hd
  unfold MarkedFlatModuleSquare
  refine @fun z w hz hw => ?_
  with_reducible_and_instances refine ⟨j, hc, hcc, i, a, φ, ε, Φ, ha, hb, hr, ?_⟩
  with_reducible_and_instances exact @hd z w hz hw he hc hcc φ ε Φ ha hb

end HodgeAtoms.Stack
