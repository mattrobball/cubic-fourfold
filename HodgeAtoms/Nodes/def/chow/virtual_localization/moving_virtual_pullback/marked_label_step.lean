module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.reverse_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.cocone_intertwines
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.component_base
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers

/-! # The endomorphism that a label gives at a marked point

Everything is stated for an arbitrary functor `E` into the total category of the quotient, so
that the presentation of the quotient is never unfolded. -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u v w v' w'

set_option backward.isDefEq.respectTransparency false in
/-- A comparison arrow for the image of an object under a functor equal to the identity is a
comparison arrow for the object. -/
theorem comparison_of_eq_id {C : Type*} [Category* C]
    (Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}) [∀ U, IsGroupoid (Z.obj U)]
    (D : Z.CoGrothendieck ⥤ Z.CoGrothendieck) (hD : D = 𝟭 _) (X : Z.CoGrothendieck)
    {W : Z.Grothendieck} {W' : (X ⟶ X) → Z.Grothendieck} {M : (X ⟶ X) → Type*}
    (v₁ : ∀ m, W ⟶ W' m) (v₂ : ∀ m, M m → (W ⟶ W' m)) {T₁ T₂ : Cᵒᵖ} (r : T₁ ⟶ T₂)
    (h : ∃ χ : (⟨op (D.obj X).base, (D.obj X).fiber⟩ : Z.Grothendieck) ⟶ W,
      HEq χ.base r ∧ ∀ (m : X ⟶ X) (a : M m),
        coGrothReverse Z (D.map m) ≫ χ ≫ v₁ m = χ ≫ v₂ m a) :
    ∃ χ : (⟨op X.base, X.fiber⟩ : Z.Grothendieck) ⟶ W,
      HEq χ.base r ∧ ∀ (m : X ⟶ X) (a : M m),
        coGrothReverse Z m ≫ χ ≫ v₁ m = χ ≫ v₂ m a := by
  subst hD
  exact h

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A central endomorphism `t` of a point of a presentation `E` of the quotient, whose image acts
on the value at a section by the label `g`, is the endomorphism that a canonical cocone gives to
`g`. -/
theorem marked_label_intertwines {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)
    (Z : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) [∀ U, IsGroupoid (Z.obj U)]
    (E : Z.CoGrothendieck ⥤ StackActionQuotientTotal G
      (trivialCoherentAction (yonedaGrp.obj G) F.val))
    (hE : E ⋙ stackActionQuotientProjection G (trivialCoherentAction (yonedaGrp.obj G) F.val) =
      Pseudofunctor.CoGrothendieck.forget Z)
    (q : (trivialCoherentAction (yonedaGrp.obj G) F.val).action ⟶
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.comp Z)
    (U : Over S) (x : F.val.obj ⟨op U⟩) (g : (yonedaGrp.obj G).obj (op U)) (w₀ : Z.obj ⟨op U⟩)
    (s : (E.obj ⟨U, w₀⟩).base.base ⟶ (E.obj ⟨U, w₀⟩).base.fiber.E)
    (hs : s ≫ (E.obj ⟨U, w₀⟩).base.fiber.π = 𝟙 _)
    (t : (⟨U, w₀⟩ : Z.CoGrothendieck) ⟶ ⟨U, w₀⟩)
    (ht : ∀ a : (⟨U, w₀⟩ : Z.CoGrothendieck) ⟶ ⟨U, w₀⟩, a.base = 𝟙 _ → t ≫ a = a ≫ t) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let K := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let o : SchemeActionLabels G ((torsorTotalSpace G).obj (E.obj ⟨U, w₀⟩).base) :=
      ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (E.obj ⟨U, w₀⟩).base.base), ⟨⟨s⟩⟩⟩
    let z : A.action.Grothendieck := ⟨b, x⟩
    let l₀ : z ⟶ z := ⟨⟨𝟙 (op U), g⟩, (F.val.mapId ⟨op U⟩).hom.toNatTrans.app x⟩
    ∀ (i : (E.obj ⟨U, w₀⟩).fiber.val.obj o ≅ z), (∃ e, i.hom.base = eqToHom e) →
    ∀ (a : o ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map (E.map t).base)).obj o),
      (E.obj ⟨U, w₀⟩).fiber.val.map a = i.hom ≫ l₀ ≫ i.inv ≫
        (Functor.Fiber.fiberInclusion.map (E.map t).fiber).app o →
    ∀ (χ : (⟨op U, w₀⟩ : Z.Grothendieck) ⟶
        K.obj ((Pseudofunctor.Grothendieck.map q).obj ((E.obj ⟨U, w₀⟩).fiber.val.obj o))),
      HEq χ.base (s ≫ (E.obj ⟨U, w₀⟩).base.fiber.π ≫
        eqToHom (Functor.congr_obj hE ⟨U, w₀⟩)).op →
      coGrothReverse Z t ≫ χ ≫ K.map ((Pseudofunctor.Grothendieck.map q).map
          ((Functor.Fiber.fiberInclusion.map (E.map t).fiber).app o)) =
        χ ≫ K.map ((Pseudofunctor.Grothendieck.map q).map
          ((E.obj ⟨U, w₀⟩).fiber.val.map a)) →
    let y := (q.app ⟨b⟩).toFunctor.obj x
    let L : Z.CoGrothendieck := ⟨U, y⟩
    let l : L ⟶ L := ⟨𝟙 U, (trivialActionLabelIso (yonedaGrp.obj G) F.val Z q U g x).hom ≫
      (Z.mapId ⟨op U⟩).inv.toNatTrans.app y⟩
    ∀ {Y : Z.CoGrothendieck} (m : Y ⟶ Y) (d : Y ≅ ⟨U, w₀⟩) (c : Y ≅ L),
      (∃ e, d.inv.base = eqToHom e) → (∃ e, c.hom.base = eqToHom e) →
      c.inv ≫ m ≫ c.hom = l → m ≫ d.hom = d.hom ≫ t := by
  intro A K b o z l₀ i hi a ha χ hχ hh y L l Y m d c hd hc hm
  rw [ha] at hh
  have hv := coherentMaps_app_base G A _ (E.obj ⟨U, w₀⟩).fiber _ (E.map t).fiber o
  have hb : ∃ e, χ.base = eqToHom e := by
    have eb : ((E.obj ⟨U, w₀⟩).fiber.val.obj o).base = o.base :=
      Functor.congr_obj (E.obj ⟨U, w₀⟩).fiber.property o
    have ec := congrArg (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).obj eb.symm
    have hb := eq_comp_eqToHom_of_heq hχ ec
    rw [← Category.assoc, hs, Category.id_comp, eqToHom_op, eqToHom_trans] at hb
    exact ⟨_, hb⟩
  exact trivialAction_cocone_intertwines (yonedaGrp.obj G) F.val Z q U g x t m d hd ht
    c hc hm i ((Functor.Fiber.fiberInclusion.map (E.map t).fiber).app o) χ hi ⟨_, hv⟩ hb hh

end HodgeAtoms.Stack
