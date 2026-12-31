module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.cell_uniqueness
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.translation_central
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.translation_factor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u w w'

/-- In the total category of a diagram of groupoids, an isomorphism of the transported fibre part
of an object with `x` gives an isomorphism of the object with `⟨b, x⟩` over the equality of the
bases. -/
theorem exists_grothendieck_iso_of_fibre {B : Type*} [Category* B]
    (P : LocallyDiscrete B ⥤ᵖ Cat) [∀ b, IsGroupoid (P.obj b)] (a : Pseudofunctor.Grothendieck P)
    {b : B} (h : a.base = b) (x : P.obj ⟨b⟩)
    (e : (eqToHom (congrArg (fun t => P.obj ⟨t⟩) h)).toFunctor.obj a.fiber ≅ x) :
    ∃ i : a ≅ (⟨b, x⟩ : Pseudofunctor.Grothendieck P), i.hom.base = eqToHom h := by
  subst h
  let f : a ⟶ (⟨a.base, x⟩ : Pseudofunctor.Grothendieck P) :=
    ⟨𝟙 _, (P.mapId ⟨a.base⟩).hom.toNatTrans.app a.fiber ≫ e.hom⟩
  have := groth_isIso_of_vertical P f rfl rfl
  exact ⟨asIso f, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The factorization of the arrow of a label by the translation, for an arrow `n` of the fibre
which is the translation up to transport. -/
theorem translation_factor_of_eq {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F.val) (qMod G q))
    (x : qMod G q ⟶ qMod G q)
    (hx : torsorModHom G q (pointedTorsorTranslation G q s hs g) = x)
    (n : V ⟶ (coherentEquivariantMapsPrecomp G
      (trivialCoherentAction (yonedaGrp.obj G) F.val) x).obj V)
    (hn : trivialActionSectionTranslateMap G F.property.1 q s hs g V ≫
      eqToHom (congrArg (fun y => (coherentEquivariantMapsPrecomp G
        (trivialCoherentAction (yonedaGrp.obj G) F.val) y).obj V) hx) = n) :
    let B := trivialCoherentAction (yonedaGrp.obj G) F.val
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let o : SchemeActionLabels G (qMod G q) := ⟨b, ⟨⟨s⟩⟩⟩
    ∀ (z : F.val.obj ⟨op U⟩) (i : V.val.obj o ≅ ⟨b, z⟩),
      (∃ h, i.hom.base = eqToHom h) →
      let y : B.action.Grothendieck := ⟨b, z⟩
      let l : y ⟶ y := ⟨⟨𝟙 (op U), g⟩, (F.val.mapId ⟨op U⟩).hom.toNatTrans.app z⟩
      ∃ a : o ⟶ (schemeActionLabelsMap G x).obj o,
        V.val.map a = i.hom ≫ l ≫ i.inv ≫ (Functor.Fiber.fiberInclusion.map n).app o := by
  subst hn
  exact translation_factor_at_section G F q s hs g V x hx

set_option backward.isDefEq.respectTransparency false in
/-- The factorization of the arrow of a label by the translation, for an arrow `n` of the total
category over the translation whose fibre part is the translation up to transport. -/
theorem translation_factor_total {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F.val) (qMod G q))
    (n : (⟨⟨U, q⟩, V⟩ : StackActionQuotientTotal G
      (trivialCoherentAction (yonedaGrp.obj G) F.val)) ⟶ ⟨⟨U, q⟩, V⟩)
    (hx : torsorModHom G q (pointedTorsorTranslation G q s hs g) =
      (torsorTotalSpace G).map n.base)
    (hf : HEq (trivialActionSectionTranslateMap G F.property.1 q s hs g V) n.fiber) :
    let B := trivialCoherentAction (yonedaGrp.obj G) F.val
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let o : SchemeActionLabels G (qMod G q) := ⟨b, ⟨⟨s⟩⟩⟩
    ∀ (z : F.val.obj ⟨op U⟩) (i : V.val.obj o ≅ ⟨b, z⟩),
      (∃ h, i.hom.base = eqToHom h) →
      let y : B.action.Grothendieck := ⟨b, z⟩
      let l : y ⟶ y := ⟨⟨𝟙 (op U), g⟩, (F.val.mapId ⟨op U⟩).hom.toNatTrans.app z⟩
      ∃ a : o ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map n.base)).obj o,
        V.val.map a = i.hom ≫ l ≫ i.inv ≫ (Functor.Fiber.fiberInclusion.map n.fiber).app o := by
  have hn := eq_of_heq ((CategoryTheory.comp_eqToHom_heq
    (trivialActionSectionTranslateMap G F.property.1 q s hs g V)
    (congrArg (fun y => (coherentEquivariantMapsPrecomp G
      (trivialCoherentAction (yonedaGrp.obj G) F.val) y).obj V) hx)).trans hf)
  exact translation_factor_of_eq G F q s hs g V _ hx n.fiber hn

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- In the split torus presentation a marked value gives a central lift of each group label. The
lift covers the translation of the torsor by that label. -/
theorem splitTorus_marked_translation {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k))) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    let B := trivialCoherentAction (yonedaGrp.obj G) F.val
    ∀ (Y : StackActionQuotientTotal G B)
      (s : Y.base.base ⟶ Y.base.fiber.E) (hs : s ≫ Y.base.fiber.π = 𝟙 _)
      (U : Over (Spec (CommRingCat.of k))) (h : Y.base.base = U)
      (z : F.val.obj ⟨op U⟩) (g : (yonedaGrp.obj G).obj (op U)),
      Nonempty ((eqToHom (congrArg (fun V => F.val.obj ⟨op V⟩) h)).toFunctor.obj
        (coherentEquivariantMap_at G B ((torsorTotalSpace G).obj Y.base)
          Y.base.base s Y.fiber) ≅ z) →
      let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
      let o : SchemeActionLabels G ((torsorTotalSpace G).obj Y.base) :=
        ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op Y.base.base), ⟨⟨s⟩⟩⟩
      let y : B.action.Grothendieck := ⟨b, z⟩
      let l : y ⟶ y := ⟨⟨𝟙 (op U), g⟩, (F.val.mapId ⟨op U⟩).hom.toNatTrans.app z⟩
      ∃ n : Y ⟶ Y, n.base.base = 𝟙 Y.base.base ∧
        n.base = verticalBaseAt G Y.base.fiber (pointedTorsorTranslation G Y.base.fiber s hs
          (eqToHom h ≫ (show U ⟶ G.X from g))) ∧
        (∀ m : Y ⟶ Y, m.base.base = 𝟙 Y.base.base → n ≫ m = m ≫ n) ∧
        ∃ i : Y.fiber.val.obj o ≅ y, (∃ e, i.hom.base = eqToHom e) ∧
          ∃ a : o ⟶ (schemeActionLabelsMap G ((torsorTotalSpace G).map n.base)).obj o,
            Y.fiber.val.map a = i.hom ≫ l ≫ i.inv ≫
              (Functor.Fiber.fiberInclusion.map n.fiber).app o := by
  intro G B Y
  obtain ⟨⟨U, q⟩, V⟩ := Y
  intro s hs U' h
  change U = U' at h
  subst h
  intro z g hz b o y l
  let : ∀ c, IsGroupoid (B.action.obj c) := fun c => F.property.1 c.as.base
  have hb : (V.val.obj o).base = b := Functor.congr_obj V.property o
  obtain ⟨e₀⟩ := hz
  obtain ⟨i, hi⟩ := exists_grothendieck_iso_of_fibre B.action (V.val.obj o) hb z e₀
  let τ := pointedTorsorTranslation G q s hs g
  let t := trivialActionSectionTranslateMap G F.property.1 q s hs g V
  let X : StackActionQuotientTotal G B := ⟨⟨U, q⟩, V⟩
  let n : X ⟶ X := ⟨verticalBaseAt G q τ,
    t ≫ eqToHom (Functor.congr_obj (total_functor_verticalBase_eq G F q τ).symm V)⟩
  refine ⟨n, rfl, ?_, ?_, i, ⟨_, hi⟩, ?_⟩
  · exact congrArg (fun a => verticalBaseAt G q (pointedTorsorTranslation G q s hs a))
      (Category.id_comp (show U ⟶ G.X from g)).symm
  · exact fun m hm => comp_comm_of_commute (translation_commute_vertical G
      (splitTorusGroupScheme_mul_comm (k := k)) F q s hs V g m hm)
  · have hx : torsorModHom G q τ = (torsorTotalSpace G).map n.base :=
      (torsorTotalSpace_verticalBaseAt G q τ).symm
    have hf : HEq t n.fiber := (CategoryTheory.comp_eqToHom_heq _ _).symm
    clear_value n
    exact translation_factor_total G F q s hs g V n hx hf z i ⟨_, hi⟩

end HodgeAtoms.Stack
