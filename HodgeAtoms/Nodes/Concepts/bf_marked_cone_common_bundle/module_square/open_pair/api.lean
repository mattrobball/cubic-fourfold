module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_section_on_chart.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_evaluation_iso
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.dual_transport_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.open_test_pair
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Scheme.Modules

open CategoryTheory.Sheaf MonoidalClosed
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false in
/-- Match two flat representatives of one native section over a common open. -/
theorem markedOpenSectionPair {Base U : Scheme.{0}}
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
    let R := site'.structureSheafAsSmall.{0,1,1}.over p
    let H : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf S) := hq ▸ A.choose_spec.choose
    let I : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) := hp ▸ B.choose_spec.choose
    let M := H.obj L
    let N := I.obj L
    let P₀ := Over.post (X := q) (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙ Over.iteratedSliceForward (AsSmall.down.obj q).base
    let Q₀ := Over.post (X := p) (AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget G) ⋙ Over.iteratedSliceForward (AsSmall.down.obj p).base
    ∀ (_i : Q ≅ D ⋙ P) (b : ∀ V : Over p, M.val.obj (op (D.obj V)) → N.val.obj (op V)),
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
          b V (M.val.map f.hom.op x) = y) →
    ∀ (V : Over p) (Y : Over q) (W : U.Opens)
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
      P.Faithful ∧ Mono (P.obj Y).hom ∧ ∃ f : D.obj V ≅ Y, b V (M.val.map f.hom.op x) = y := by
  intro P Q A B S R H I M N P₀ Q₀ i b hb V Y W o h u k s x y hx hy
  have : P.IsEquivalence := (normalSheafChartTests_site F site q hq).1
  obtain ⟨⟨f⟩,hm⟩ := markedOpenTestPair F G site site' q p hq hp D i V Y W o h u k
  exact ⟨inferInstance,hm,f,hb V Y f W o h u k s x y hx hy⟩

end HodgeAtoms.Stack
