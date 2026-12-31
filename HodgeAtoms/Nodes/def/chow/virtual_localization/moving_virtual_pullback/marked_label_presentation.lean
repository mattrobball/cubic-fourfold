module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.reverse_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.marked_translation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.marked_label_step
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.central_preimage

/-! # Labels at a marked point of a presentation of the quotient

The presentation is a variable, so that the chosen one is never unfolded. -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- At a marked point of a presentation of the quotient, each label gives a vertical endomorphism
which covers the translation of the torsor, and every invariant map with comparison arrows sees
this endomorphism. -/
theorem label_at_presentation_point {k : Type u} [Field k]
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
          (E.obj ⟨U, w₀⟩).base.base s (E.obj ⟨U, w₀⟩).fiber) ≅ x)) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z
    ∃ (s : (E.obj ⟨U, w₀⟩).base.base ⟶ (E.obj ⟨U, w₀⟩).base.fiber.E)
      (hs : s ≫ (E.obj ⟨U, w₀⟩).base.fiber.π = 𝟙 _), ∀ g : (yonedaGrp.obj G).obj (op U),
      ∃ t : (⟨U, w₀⟩ : Z.CoGrothendieck) ⟶ ⟨U, w₀⟩, t.base = 𝟙 U ∧
        (E.map t).base = verticalBaseAt G (E.obj ⟨U, w₀⟩).base.fiber
          (pointedTorsorTranslation G (E.obj ⟨U, w₀⟩).base.fiber s hs
            (eqToHom (Functor.congr_obj hE ⟨U, w₀⟩) ≫ (show U ⟶ G.X from g))) ∧
        ∀ (q : A.action ⟶
            (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.comp Z)
          (_ : ∀ o : SchemeActionLabels G ((torsorTotalSpace G).obj (E.obj ⟨U, w₀⟩).base),
            ∃ χ : (⟨op U, w₀⟩ : Z.Grothendieck) ⟶
                K.obj ((Pseudofunctor.Grothendieck.map q).obj ((E.obj ⟨U, w₀⟩).fiber.val.obj o)),
              HEq χ.base (o.fiber.down.as ≫ (E.obj ⟨U, w₀⟩).base.fiber.π ≫
                eqToHom (Functor.congr_obj hE ⟨U, w₀⟩)).op ∧
              ∀ (m : (⟨U, w₀⟩ : Z.CoGrothendieck) ⟶ ⟨U, w₀⟩)
                (a : o ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (E.map m).base)).obj o),
                coGrothReverse Z m ≫ χ ≫ K.map ((Pseudofunctor.Grothendieck.map q).map
                    ((Functor.Fiber.fiberInclusion.map (E.map m).fiber).app o)) =
                  χ ≫ K.map ((Pseudofunctor.Grothendieck.map q).map
                    ((E.obj ⟨U, w₀⟩).fiber.val.map a))),
        let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
        let y := (q.app ⟨b⟩).toFunctor.obj x
        let L : Z.CoGrothendieck := ⟨U, y⟩
        let l : L ⟶ L := ⟨𝟙 U, (trivialActionLabelIso (yonedaGrp.obj G) F.val Z q U g x).hom ≫
          (Z.mapId ⟨op U⟩).inv.toNatTrans.app y⟩
        ∀ {Y : Z.CoGrothendieck} (m : Y ⟶ Y) (d : Y ≅ ⟨U, w₀⟩) (c : Y ≅ L),
          (∃ e, d.inv.base = eqToHom e) → (∃ e, c.hom.base = eqToHom e) →
          c.inv ≫ m ≫ c.hom = l → m ≫ d.hom = d.hom ≫ t := by
  intro G A K
  obtain ⟨s, hs, hx⟩ := hx
  refine ⟨s, hs, fun g => ?_⟩
  obtain ⟨n, hn, hnb, hnc, i, hi, a, ha⟩ := splitTorus_marked_translation F (E.obj ⟨U, w₀⟩) s hs U
    (Functor.congr_obj hE ⟨U, w₀⟩) x g hx
  obtain ⟨t, rfl, ht₀, ht⟩ := central_preimage_over E (stackActionQuotientProjection G A)
    (Pseudofunctor.CoGrothendieck.forget Z) hE ⟨U, w₀⟩ n hn hnc
  refine ⟨t, ht₀, hnb, fun q hq => ?_⟩
  obtain ⟨χ, hχ, hcomp⟩ := hq
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (E.obj ⟨U, w₀⟩).base.base), ⟨⟨s⟩⟩⟩
  intro b y L l Y m d c hd hc hm
  exact marked_label_intertwines G F Z E hE q U x g w₀ s hs t ht i hi a ha χ hχ (hcomp t a)
    m d c hd hc hm

end HodgeAtoms.Stack
