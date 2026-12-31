module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.atlas_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_at_point

/-! # The labelled cell at all points -/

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
/-- At each point of the stack the labelled cell of the trivial split torus action is conjugate to
vertical endomorphisms of the marked atlas point, which cover the translations of its torsor by
the labels. The comparison, the section of the torsor and the endomorphisms do not depend on the
witness of the cell. -/
theorem splitTorus_labelled_cell_translation {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let j := (stackActionQuotient_unit_marked_exists G F A).choose
    let t : StackInGroupoids.Hom (OnBase F).X (stackActionQuotient G F A).X :=
      (stackActionQuotientAtlasMap G F A).left
    ∃ d : Pseudofunctor.CoGrothendieck.map t ⋙ sliceExtensionTotalComparison P.1 ≅
        sliceExtensionTotalComparison F.val ⋙ Pseudofunctor.CoGrothendieck.map j,
      (∀ z, (∃ h, (d.hom.app z).base = eqToHom h) ∧ ∃ h, (d.inv.app z).base = eqToHom h) ∧
      ∀ (V : Scheme.{u}) (b : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩),
        let U := b.1.base
        let X : P.1.CoGrothendieck := ⟨U, (j.app ⟨op U⟩).toFunctor.obj b.1.fiber⟩
        let R := P.2.val.functor.obj X
        let p : QuotientStackObj G.X (Over.mk (𝟙 _)) R.base.base := R.base.fiber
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
              ⟨a, b, i⟩).val ≫ (d.hom.app ⟨V, b⟩) = (d.hom.app ⟨V, b⟩) ≫ τ := by
  intro G A P j t
  exact (atlas_marked_comparison G F A).elim fun d hd => ⟨d, hd, fun V b =>
    splitTorus_labelled_cell_at_point F T e V b (d.app ⟨V, b⟩) (hd ⟨V, b⟩).2⟩

end HodgeAtoms.Stack
