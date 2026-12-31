module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.reverse_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.marked_label_presentation

/-! # Labels at a marked point, for a family of invariant maps -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- At a marked point of a presentation of the quotient, each label gives one vertical endomorphism
which covers the translation of the torsor and has every property `D` that holds for the
endomorphisms the invariant maps of a family give to that label. -/
theorem label_at_presentation_family {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (Z : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    [∀ U, IsGroupoid (Z.obj U)]
    (E : Z.CoGrothendieck ⥤ StackActionQuotientTotal
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
      (trivialCoherentAction (yonedaGrp.obj
        (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)) [E.Full] [E.Faithful]
    (hE : E ⋙ stackActionQuotientProjection _ _ = Pseudofunctor.CoGrothendieck.forget Z)
    (U : Over (Spec (CommRingCat.of k))) (x : F.val.obj ⟨op U⟩) (w₀ : Z.obj ⟨op U⟩)
    (hx : ∃ s : (E.obj ⟨U, w₀⟩).base.base ⟶ (E.obj ⟨U, w₀⟩).base.fiber.E,
      s ≫ (E.obj ⟨U, w₀⟩).base.fiber.π = 𝟙 _ ∧
      Nonempty ((eqToHom (congrArg (fun V => F.val.obj ⟨op V⟩)
          (Functor.congr_obj hE ⟨U, w₀⟩))).toFunctor.obj
        (coherentEquivariantMap_at _ _ ((torsorTotalSpace _).obj (E.obj ⟨U, w₀⟩).base)
          (E.obj ⟨U, w₀⟩).base.base s (E.obj ⟨U, w₀⟩).fiber) ≅ x))
    {I : Type*} (q : I → ((trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val).action ⟶
      (trivialCoherentAction (yonedaGrp.obj
        (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) Z).action))
    (D : I → (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj (op U) →
      ((⟨U, w₀⟩ : Z.CoGrothendieck) ⟶ ⟨U, w₀⟩) → Prop)
    (hq : ∀ (i₀ : I),
      ∀ o : SchemeActionLabels (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) ((torsorTotalSpace (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj (E.obj ⟨U, w₀⟩).base),
            ∃ χ : (⟨op U, w₀⟩ : Z.Grothendieck) ⟶
                (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))))) Z).obj ((Pseudofunctor.Grothendieck.map (q i₀)).obj ((E.obj ⟨U, w₀⟩).fiber.val.obj o)),
              HEq χ.base (o.fiber.down.as ≫ (E.obj ⟨U, w₀⟩).base.fiber.π ≫
                eqToHom (Functor.congr_obj hE ⟨U, w₀⟩)).op ∧
              ∀ (m : (⟨U, w₀⟩ : Z.CoGrothendieck) ⟶ ⟨U, w₀⟩)
                (a : o ⟶ (schemeActionLabelsMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) ((torsorTotalSpace (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).map (E.map m).base)).obj o),
                coGrothReverse Z m ≫ χ ≫ (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))))) Z).map ((Pseudofunctor.Grothendieck.map (q i₀)).map
                    ((Functor.Fiber.fiberInclusion.map (E.map m).fiber).app o)) =
                  χ ≫ (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))))) Z).map ((Pseudofunctor.Grothendieck.map (q i₀)).map
                    ((E.obj ⟨U, w₀⟩).fiber.val.map a)))
    (hD : ∀ (i₀ : I) (g : (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).obj (op U))
      (τ : (⟨U, w₀⟩ : Z.CoGrothendieck) ⟶ ⟨U, w₀⟩), (
        let b := (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))).singleObjSection.toFunctor.obj (op U)
        let y := ((q i₀).app ⟨b⟩).toFunctor.obj x
        let L : Z.CoGrothendieck := ⟨U, y⟩
        let l : L ⟶ L := ⟨𝟙 U, (trivialActionLabelIso (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val Z (q i₀) U g x).hom ≫
          (Z.mapId ⟨op U⟩).inv.toNatTrans.app y⟩
        ∀ {Y : Z.CoGrothendieck} (m : Y ⟶ Y) (d : Y ≅ ⟨U, w₀⟩) (c : Y ≅ L),
          (∃ e, d.inv.base = eqToHom e) → (∃ e, c.hom.base = eqToHom e) →
          c.inv ≫ m ≫ c.hom = l → m ≫ d.hom = d.hom ≫ τ) → D i₀ g τ) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    ∃ (s : (E.obj ⟨U, w₀⟩).base.base ⟶ (E.obj ⟨U, w₀⟩).base.fiber.E)
      (hs : s ≫ (E.obj ⟨U, w₀⟩).base.fiber.π = 𝟙 _), ∀ g : (yonedaGrp.obj G).obj (op U),
      ∃ t : (⟨U, w₀⟩ : Z.CoGrothendieck) ⟶ ⟨U, w₀⟩, t.base = 𝟙 U ∧
        (E.map t).base = verticalBaseAt G (E.obj ⟨U, w₀⟩).base.fiber
          (pointedTorsorTranslation G (E.obj ⟨U, w₀⟩).base.fiber s hs
            (eqToHom (Functor.congr_obj hE ⟨U, w₀⟩) ≫ (show U ⟶ G.X from g))) ∧
        ∀ i₀ : I, D i₀ g t := by
  intro G
  obtain ⟨s, hs, H⟩ := label_at_presentation_point F Z E hE U x w₀ hx
  exact ⟨s, hs, fun g => (H g).elim fun t h =>
    ⟨t, h.1, h.2.1, fun i₀ => hD i₀ g t (h.2.2 (q i₀) (hq i₀))⟩⟩

end HodgeAtoms.Stack
