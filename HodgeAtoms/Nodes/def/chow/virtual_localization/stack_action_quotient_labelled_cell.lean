module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_trans
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_canonical
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell.marked_cell

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/--The atlas cell of the trivial quotient action is the quotient-labelled 2-Cartesian cell. -/
@[blueprint "stack_action_quotient_labelled_cell_exists"]
theorem stackActionQuotientLabelledCell_exists {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (p a : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X)
    (hp : p = groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
    (ha : a = (trivialDmStackGroupAction T F).smul) :
    Nonempty (StackActionQuotientLabelledCellWitness G F T e p a hp ha) := by
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  let P := stackActionQuotientSlicePresentation G F A
  have hP := stackActionQuotient_isStack G F A P.1 P.2.val P.2.property
  let j := (stackActionQuotient_unit_marked_exists G F A).choose
  obtain ⟨_, N, mk, hvert, hrel, θ, hθ⟩ := (stackActionQuotient_unit_marked_exists G F A).choose_spec
  obtain ⟨comp, hcomp⟩ :=
    (StackOver.ofSlice_map_exists F.property.1 hP.1 F.property.2 hP.2 j).choose_spec
  let q : A.action ⟶
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))).toPseudofunctor.comp P.1 :=
    markedQuotientTrans G F.property.1 P.2.val j N θ P.2.property hθ
  have hcanon := markedQuotientTrans_canonical G F j N mk hvert hrel θ hθ
  have hrestrict := markedQuotientTrans_restrict_eq G F.property.1 P.2.val j N θ P.2.property hθ
  have hObj : ∀ (U : Over S) (x : F.val.obj ⟨op U⟩),
      (q.app ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.obj ⟨op U⟩)).toFunctor.obj
          x =
        (j.app ⟨op U⟩).toFunctor.obj x := by
    intro U x
    rw [show q = _ from markedQuotientTrans_eq G F.property.1 P.2.val j N θ P.2.property hθ,
      twistedQuotientTrans_app]
    rfl
  obtain ⟨cell, hlab⟩ := exists_marked_labelled_cell G F T e P.1 hP.1 hP.2 p a hp ha
    (stackActionQuotientAtlasMap G F A).left j comp hcomp
    (markedTranslationOnZ G F.property.1 P.2.val j N θ)
    (markedTranslationOnZ_base G F.property.1 P.2.val j N θ P.2.property hθ)
    (markedTranslationOnZ_one G F.property.1 P.2.val j N θ)
    (markedTranslationOnZ_mul G F.property.1 P.2.val j N θ)
    (fun f g' => markedTranslationOnZ_nat G F.property.1 P.2.val j N θ f g')
    q hObj (markedQuotientTrans_labelIso_heq G F.property.1 P.2.val j N θ P.2.property hθ)
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  let t := (stackActionQuotientAtlasMap G F A).left
  let j' : F.val ⟶ P.1 :=
    A.restrict.ndrec (motive := fun X => X ⟶ P.1)
      ((identityLabelProjection G P.1).ndrec (motive := fun Y => J.comp A.action ⟶ Y)
        (J.whiskerLeft q))
  have hbuild : ∀ (j₁ : F.val ⟶ P.1) (_ : j₁ = j')
      (comp₁ : Pseudofunctor.CoGrothendieck.map t ⋙ sliceExtensionTotalComparison P.1 ≅
        sliceExtensionTotalComparison F.val ⋙ Pseudofunctor.CoGrothendieck.map j₁)
      (_ : ∀ x, (Pseudofunctor.CoGrothendieck.forget P.1).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj x).base) (comp₁.hom.app x))
      (_ : ∀ (V : Scheme.{u})
          (x : CategoricalPullback
            ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
            ((OnBase F).toBase.app ⟨op V⟩).toFunctor),
          let z : Pseudofunctor.CoGrothendieck (OnBase F).X.toSchPseudofunctor := ⟨V, x.snd⟩
          let gT := sliceExtensionActionGroupPoint F.property.1 F.property.2 V x
          let g := ((yonedaGrp.map e.hom).app (op x.snd.1.base)).hom gT
          let canonical :
            (groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫ t) ≅
              (trivialDmStackGroupAction T F).smul ≫ t :=
            hp ▸ ha ▸ cell
          let m := ((Pseudofunctor.StrongTrans.isoApp canonical ⟨op V⟩).hom.toNatTrans.app x)
          let m' := m.val
          HEq (comp₁.inv.app z ≫ m' ≫ comp₁.hom.app z).fiber
            ((trivialActionLabelIso (yonedaGrp.obj G) F.val P.1 q
              x.snd.1.base g x.snd.1.fiber).inv ≫
              ((P.1.mapId ⟨op x.snd.1.base⟩).inv.toNatTrans.app _))),
      Nonempty (StackActionQuotientLabelledCellWitness G F T e p a hp ha) := by
    rintro _ rfl comp₁ hcomp₁ hlab₁
    exact ⟨{
      cell := cell
      quotient := q
      quotient_canonical := hcanon
      comparison := comp₁
      comparison_lifts := hcomp₁
      labelled := hlab₁
    }⟩
  exact hbuild j hrestrict.symm comp hcomp hlab

/--The cell field of a given quotient-labelled witness for the trivial-action atlas. -/
@[blueprint "stack_action_quotient_labelled_cell"]
def stackActionQuotientLabelledCell {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl) :
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F) ≫
      (stackActionQuotientAtlasMap
        G F
        (trivialCoherentAction (yonedaGrp.obj
          G) F.val)).left) ≅
      (trivialDmStackGroupAction T F).smul ≫
        (stackActionQuotientAtlasMap
          G F
          (trivialCoherentAction (yonedaGrp.obj
            G) F.val)).left :=
  w.cell

end HodgeAtoms
