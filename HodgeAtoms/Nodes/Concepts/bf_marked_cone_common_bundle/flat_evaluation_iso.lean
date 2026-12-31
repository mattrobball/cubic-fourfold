module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realization_tests
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.realization_transport
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.scalar_pullback
public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

open Scheme.Modules

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic chart tests over a common scheme induce an isomorphism
of flat realizations identifying point evaluations on every further test. -/
theorem markedFlatEvaluationIso {Base U : Scheme.{0}}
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
    ∀ [D.IsContinuous
      (((AsSmall.down : AsSmall.{1} G.CoGrothendieck ⥤ _).inducedTopology site'.siteTopology).over p)
      (((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology).over q)] (φ : ringCatSheaf R ⟶
        (D.sheafPushforwardContinuous RingCat.{1} _ _).obj (ringCatSheaf S))
      (i : Q ≅ D ⋙ P),
      (∀ V (c : (ringCatSheaf R).obj.obj (op V)), (i.hom.app V).left.appTop.hom
        (A.choose.hom.app (op (D.obj V)) ((φ.hom.app (op V)).hom c)).down =
        (B.choose.hom.app (op V) c).down) →
      ∃ e : (SheafOfModules.pushforward.{1} φ).obj M ≅ N,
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
          e.hom.val.app (op V) (M.val.map f.hom.op x) = y) ∧
        ∀ (V : Over p) (x : P.obj (D.obj V) ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op L)).X)
          (ξ : (SheafOfModules.dual M).val.obj (op (D.obj V)))
          (η : (SheafOfModules.dual N).val.obj (op V)),
          isChartFlatDualPoint F site q hq L (D.obj V) x ξ →
          isChartFlatDualPoint G site' p hp L V (i.hom.app V ≫ x) η →
          ∀ (W : Over p) (f : W ⟶ V) (s : M.val.obj (op (D.obj W))),
            (φ.hom.app (op W)).hom (evaluateSheafDualSection R N W (e.hom.val.app (op W) s)
              ((SheafOfModules.dual N).val.map f.op η)) =
            evaluateSheafDualSection S M (D.obj W) s ((SheafOfModules.dual M).val.map (D.map f).op ξ) := by
  intro P Q A B S R H I M N P₀ Q₀ hD φ i hr
  let r : ∀ V, (ringCatSheaf S).obj.obj (op V) ≃+* Γ((P.obj V).left, ⊤) :=
    fun V => (A.choose.app (op V)).ringCatIsoToRingEquiv.trans ULift.ringEquiv.{0,1}
  let t : ∀ V, (ringCatSheaf R).obj.obj (op V) ≃+* Γ((Q.obj V).left, ⊤) :=
    fun V => (B.choose.app (op V)).ringCatIsoToRingEquiv.trans ULift.ringEquiv.{0,1}
  obtain ⟨a, ha, hs, hu, hv⟩ := markedRealizationTests F site q hq L
  obtain ⟨b, hb, ht, hk, hw⟩ := markedRealizationTests G site' p hp L
  obtain ⟨e, heq, he⟩ := markedRealizationTransport D φ M N i L r t a b hr ha hb hs ht
  refine ⟨e, ?_, ?_⟩
  · intro V Y f W o h u k s x y hx hy
    obtain ⟨o',h',h₁⟩ := hu Y W o h
    obtain ⟨u',k',h₂⟩ := hk V W u k
    let j := i.app V ≪≫ P.mapIso f
    obtain ⟨_,_,hj⟩ := markedNativeTest j L W o' h'
    apply (b V).injective
    refine (heq V (M.val.map f.hom.op x)).trans ?_
    rw [ha, h₁ s x hx, h₂ s y hy]
    exact (bigSectionsRestrict_comp L.obj (i.hom.app V) (P.map f.hom)
      (chartNativeFlatOpenSection rfl (P.obj Y) L W o' h' s)).symm.trans (hj s)
  intro V x ξ η hξ hη W f s
  exact he f x s _ _ (hv _ x ξ hξ _ (D.map f) s) (hw V _ η hη W f _)

end HodgeAtoms.Stack
