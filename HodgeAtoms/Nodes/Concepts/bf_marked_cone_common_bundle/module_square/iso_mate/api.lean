module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_evaluation_iso
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_transport_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.open_test_pair
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.open_pair.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.normalized_open.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.mate_value.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.restriction_adj.api
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Scheme.Modules

open CategoryTheory.Sheaf MonoidalClosed
set_option cleanup.letToHave false
attribute [local irreducible] modulePullback moduleDirectImage modulePullbackDirectImageAdjunction
set_option backward.isDefEq.respectTransparency true in
/-- Transport native sections by the normalized mate on direct images. -/
theorem markedChartIsoMateValue {Base U : Scheme.{0}}
    (F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    [∀ T : Over Base, IsGroupoid (G.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (site' : StackBigFlatSite Base G)
    (q : AsSmall.{1} F.CoGrothendieck) (p : AsSmall.{1} G.CoGrothendieck)
    (hq : (AsSmall.down.obj q).base.left = U)
    (hp : (AsSmall.down.obj p).base.left = U)
    (D : Over p ⥤ Over q) (L : QuasicoherentSheaf U) :
    let P := normalSheafChartTests F q hq
    let Q := normalSheafChartTests G p hp
    let A := flatSlice_vectorModuleRealization F site q
    let B := flatSlice_vectorModuleRealization G site' p
    let S := site.structureSheafAsSmall.{0,1,1}.over q
    let S' := site'.structureSheafAsSmall.{0,1,1}.over p
    let H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf S) := hq ▸ A.choose_spec.choose
    let I : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf S') := hp ▸ B.choose_spec.choose
    let M := H.obj L
    let N := I.obj L
    let P₀ := Over.post (X := q) (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q).base
    let Q₀ := Over.post (X := p) (AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget G) ⋙ Over.iteratedSliceForward (AsSmall.down.obj p).base
    let K := ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology).over q
    let K' := ((AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _).inducedTopology site'.siteTopology).over p
    ∀ {C C' : Type 1} [SmallCategory C] [SmallCategory C']
      {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
      [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
      [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
      [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
      [HasSheafify J' AddCommGrpCat.{1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{1}]
      {R : Sheaf J CommRingCat.{1}} {R' : Sheaf J' CommRingCat.{1}}
      (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
      (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
      (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
      [D.IsContinuous K' K] [D.IsCocontinuous K' K]
    (H₁ : C' ⥤ C) [H₁.IsContinuous J' J] [H₁.IsCocontinuous J' J]
    (p₁ : D.op ⋙ S.obj ≅ S'.obj) (q₁ : H₁.op ⋙ R.obj ≅ R'.obj)
    (i : g.geometric.L ≅ D.sheafPushforwardContinuous (Type 1) K' K)
    (j : h.geometric.L ≅ H₁.sheafPushforwardContinuous (Type 1) J' J),
    let u : ringCatSheaf S' ⟶ (D.sheafPushforwardContinuous RingCat.{1} K' K).obj (ringCatSheaf S) :=
      ⟨Functor.whiskerRight p₁.inv (forget₂ CommRingCat RingCat.{1})⟩
    let v : ringCatSheaf R' ⟶ (H₁.sheafPushforwardContinuous RingCat.{1} J' J).obj (ringCatSheaf R) :=
      ⟨Functor.whiskerRight q₁.inv (forget₂ CommRingCat RingCat.{1})⟩
    let L₁ := SheafOfModules.pushforward.{1} u
    let D₀ := SheafOfModules.pushforward.{1} v
    let U₀ := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{1})
    let W₀ := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{1})
    ∀ (β : modulePullback S S' g ≅ L₁) (γ : modulePullback R R' h ≅ D₀),
      (∀ V z, g.structureMap.hom.app V z =
        p₁.hom.app V ((i.hom.app ((sheafCompose K (forget CommRingCat.{1})).obj S)).hom.app V z)) →
      (∀ V z, h.structureMap.hom.app V z =
        q₁.hom.app V ((j.hom.app ((sheafCompose J (forget CommRingCat.{1})).obj R)).hom.app V z)) →
      (∀ (adj : modulePullback S S' g ⊣ moduleDirectImage g),
        adj = modulePullbackDirectImageAdjunction _ _ g → ∀ M,
        HEq (U₀.map (adj.homEquiv M (L₁.obj M) (β.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying g)).hom.app (L₁.obj M))
          (g.geometric.adj.homEquiv (U₀.obj M) _ (i.hom.app (U₀.obj M)))) →
      (∀ (adj : modulePullback R R' h ⊣ moduleDirectImage h),
        adj = modulePullbackDirectImageAdjunction _ _ h → ∀ M,
        HEq (W₀.map (adj.homEquiv M (D₀.obj M) (γ.hom.app M)) ≫
          (eqToIso (moduleDirectImage_comp_underlying h)).hom.app (D₀.obj M))
          (h.geometric.adj.homEquiv (W₀.obj M) _ (j.hom.app (W₀.obj M)))) →
    ∀ (b : L₁.obj M ≅ N) (_i₀ : Q ≅ D ⋙ P),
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
          b.hom.val.app (op V) (M.val.map f.hom.op x) = y) →
    let T := (moduleDirectImage f).obj M
    let ε := (modulePullbackDirectImageAdjunction R S f).counit.app M
    let ε' := (modulePullbackDirectImageAdjunction R' S' f').counit.app N
    ∀ (c : (modulePullback R R' h).obj T ⟶ (moduleDirectImage f').obj N),
      (modulePullbackCompIso f g).inv.app T ≫ (modulePullbackTwoIso e).hom.app T ≫
        (modulePullbackCompIso h f').hom.app T ≫ (modulePullback R' S' f').map c ≫ ε' =
        (modulePullback S S' g).map ε ≫ (β.app M ≪≫ b).hom →
      ∀ (X : C) (X' : C') (l : H₁.obj X' ⟶ X) (W : U.Opens) (s : L.obj.val.obj (op W))
        (x : T.val.obj (op X)) (y : ((moduleDirectImage f').obj N).val.obj (op X')),
      (∃ (Y : Over q) (rel : f.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj X)) ≅
        (presheafToSheaf K (Type 1)).obj (yoneda.obj Y))
        (o : IsOpenImmersion (P₀.obj Y).hom) (ho : HEq (P₀.obj Y).hom.opensRange W),
        let z := chartFlatModuleSection R S f X Y rel M x
        (A.choose_spec.choose_spec.2.choose.hom.app (hq.symm ▸ L)).app (op Y)
          ((eqToHom (congrArg (fun T => T.val.obj (op Y))
            (chartTransportModuleObj hq A.choose_spec.choose L))) z) =
            ULift.up (chartNativeFlatOpenSection hq (P₀.obj Y) L W o ho s)) →
      (∃ (V : Over p) (rel : f'.geometric.L.obj ((presheafToSheaf J' (Type 1)).obj (yoneda.obj X')) ≅
        (presheafToSheaf K' (Type 1)).obj (yoneda.obj V))
        (o : IsOpenImmersion (Q₀.obj V).hom) (ho : HEq (Q₀.obj V).hom.opensRange W),
        let z := chartFlatModuleSection R' S' f' X' V rel N y
        (B.choose_spec.choose_spec.2.choose.hom.app (hp.symm ▸ L)).app (op V)
          ((eqToHom (congrArg (fun T => T.val.obj (op V))
            (chartTransportModuleObj hp B.choose_spec.choose L))) z) =
            ULift.up (chartNativeFlatOpenSection hp (Q₀.obj V) L W o ho s)) →
      (γ.inv.app T ≫ c).val.app (op X') (T.val.map l.op x) = y := by
  intro P Q A B S S' H I M N P₀ Q₀ K K' C C' _ _ J J' _ _ _ _ _ _ R R' f f' h g e _ _
    H₁ _ _ p₁ q₁ i j u v L₁ D₀ U₀ W₀ β γ h₁ h₂ hβ hγ b i₀ hb T ε ε' c hc X X' l W s x y hx hy
  refine markedChartMateValue F G site site' q p hq hp D L f f' h g e H₁ p₁ q₁ i j β γ h₁ h₂
    (markedRestrictionAdjunction D p₁ g i β hβ) (markedRestrictionAdjunction H₁ q₁ h j γ hγ)
    b.hom i₀ hb c ?_ X X' l W s x y hx hy
  rw [Category.assoc, Category.assoc]
  exact hc

end HodgeAtoms.Stack
