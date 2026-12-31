module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.label_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.evaluation_identity
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_intertwines

/-! # The labelled cell at one point -/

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
/-- At one point of the stack, with a comparison of its image in the quotient with the marked atlas
point, the cell of every witness is carried to vertical endomorphisms which cover the translations
of the torsor. -/
theorem splitTorus_labelled_cell_at_point {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
    (V : Scheme.{u}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let j := (stackActionQuotient_unit_marked_exists G F A).choose
    let U := b.1.base
    let X : P.1.CoGrothendieck := ⟨U, (j.app ⟨op U⟩).toFunctor.obj b.1.fiber⟩
    let R := P.2.val.functor.obj X
    let p : QuotientStackObj G.X (Over.mk (𝟙 _)) R.base.base := R.base.fiber
    ∀ (d : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap G F A).left ⋙
        sliceExtensionTotalComparison P.1).obj ⟨V, b⟩ ≅ X), (∃ h, d.inv.base = eqToHom h) →
      ∃ (s : R.base.base ⟶ p.E) (hs : s ≫ p.π = 𝟙 _), ∀ g : (yonedaGrp.obj G).obj (op U),
      ∃ τ : X ⟶ X, τ.base = 𝟙 U ∧
        (P.2.val.functor.map τ).base = verticalBaseAt G p (pointedTorsorTranslation G p s hs
          (eqToHom (Functor.congr_obj P.2.property X) ≫ (show U ⟶ G.X from g))) ∧
        ∀ (w : StackActionQuotientLabelledCellWitness G F T e
            (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
            (trivialDmStackGroupAction T F).smul rfl rfl)
          (a) (i : ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
            ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b),
          (((yonedaGrp.map e.hom).app (op U)).hom
            (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨a, b, i⟩))⁻¹ = g →
          ((Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app
            ⟨a, b, i⟩).val ≫ d.hom = d.hom ≫ τ := by
  -- The lemma's conclusion and its two hypotheses are matched one field at a time. Matching any of
  -- them as a whole makes the elaborator unfold the presentation and does not finish.
  refine fun d hd => ?_
  have hP := stackActionQuotient_isStack (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
    (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val) _ _
    (stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.property
  have : ∀ B, IsGroupoid ((stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).1.obj B) :=
    fun B => hP.1 B.as
  have hq := fun (w : StackActionQuotientLabelledCellWitness (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl) =>
    evaluationId_comparison_identity (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
      (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val) hP w.quotient
      (witness_evaluationId (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F T e _ _ _ _ hP w)
      ⟨b.1.base, (((stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val))).choose.app
      ⟨op b.1.base⟩).toFunctor.obj b.1.fiber⟩
  have H := label_at_presentation_family F
    (stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).1
    (stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.val.functor
    (stackActionQuotientSlicePresentation (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val)).2.property
    b.1.base b.1.fiber
    ((((stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val))).choose.app
      ⟨op b.1.base⟩).toFunctor.obj b.1.fiber)
    (((stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val))).choose_spec.1 b.1.base b.1.fiber)
    (fun w : StackActionQuotientLabelledCellWitness (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl => w.quotient)
    (fun w g τ => ∀ (a) (i : ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor.obj a ≅
        ((OnBase F).toBase.app ⟨op V⟩).toFunctor.obj b),
      (((yonedaGrp.map e.hom).app (op b.1.base)).hom
        (sliceExtensionActionGroupPoint F.property.1 F.property.2 V ⟨a, b, i⟩))⁻¹ = g →
      ((Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app
        ⟨a, b, i⟩).val ≫ d.hom = d.hom ≫ τ)
  have H5 := H ?hq ?hD
  case hq =>
    intro w o
    have h0 := hq w o
    refine h0.elim fun χ h => ⟨χ, ?_, ?_⟩
    · with_reducible exact h.1
    · intro m a
      with_reducible exact h.2 m a
  case hD =>
    intro w g τ ht a i hg
    exact witness_cell_intertwines (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F T e w V ⟨a, b, i⟩ g hg
      ⟨b.1.base, (((stackActionQuotient_unit_marked_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))) F.val))).choose.app
          ⟨op b.1.base⟩).toFunctor.obj b.1.fiber⟩ τ d hd ht
  refine H5.elim fun s h => h.elim fun hs h => ⟨s, ?_, fun g => ?_⟩
  · with_reducible exact hs
  · refine (h g).elim fun t ht => ⟨t, ?_, ?_, ?_⟩
    · with_reducible exact ht.1
    · with_reducible exact ht.2.1
    · intro w a i hg
      with_reducible exact ht.2.2 w a i hg

end HodgeAtoms.Stack
