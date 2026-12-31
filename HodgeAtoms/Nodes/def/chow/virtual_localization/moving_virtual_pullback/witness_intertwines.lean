module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label

/-! # The cell of a witness and an endomorphism of a marked point -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

attribute [local irreducible] stackActionQuotientSlicePresentation

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- If every endomorphism conjugate to the label `g` is carried to `τ`, then the cell of a witness
at a point with group component `g⁻¹` is carried to `τ`. -/
theorem witness_cell_intertwines {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (V : Scheme.{u}) (x : Limits.CategoricalPullback
      ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor)
    (g : (yonedaGrp.obj G).obj (op x.snd.1.base))
    (hg : (((yonedaGrp.map e.hom).app (op x.snd.1.base)).hom
      (sliceExtensionActionGroupPoint F.property.1 F.property.2 V x))⁻¹ = g)
    (X : (stackActionQuotientSlicePresentation G F
      (trivialCoherentAction (yonedaGrp.obj G) F.val)).1.CoGrothendieck) (τ : X ⟶ X)
    (d : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap G F
          (trivialCoherentAction (yonedaGrp.obj G) F.val)).left ⋙
        sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G F
          (trivialCoherentAction (yonedaGrp.obj G) F.val)).1).obj ⟨V, x.snd⟩ ≅ X)
    (hd : ∃ h, d.inv.base = eqToHom h)
    (ht : ∀ {Y : (stackActionQuotientSlicePresentation G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).1.CoGrothendieck} (m : Y ⟶ Y) (d : Y ≅ X)
        (c : Y ≅ (⟨x.snd.1.base, (w.quotient.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op x.snd.1.base)⟩).toFunctor.obj
          x.snd.1.fiber⟩ :
          (stackActionQuotientSlicePresentation G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).1.CoGrothendieck)),
        (∃ e, d.inv.base = eqToHom e) → (∃ e, c.hom.base = eqToHom e) →
        c.inv ≫ m ≫ c.hom = ⟨𝟙 _, (trivialActionLabelIso (yonedaGrp.obj G) F.val
            (stackActionQuotientSlicePresentation G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).1
            w.quotient x.snd.1.base g x.snd.1.fiber).hom ≫
          ((stackActionQuotientSlicePresentation G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).1.mapId
            ⟨op x.snd.1.base⟩).inv.toNatTrans.app _⟩ → m ≫ d.hom = d.hom ≫ τ) :
    ((Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app x).val ≫ d.hom =
      d.hom ≫ τ := by
  subst hg
  exact (witness_cell_conjugate_label G F T e w V x).elim fun c hc => ht _ d c hd hc.1 hc.2

end HodgeAtoms.Stack
