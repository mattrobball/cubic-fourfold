module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.labelled_point
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option backward.isDefEq.respectTransparency false in
/-- The canonical labelled cell for the trivial split torus action is independent of its witness. -/
theorem splitTorus_labelled_cell_unique {k : Type u} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) :
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))
    let W := StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl
    ∀ w w' : W, w.cell = w'.cell := by
  intro G W w w'
  obtain ⟨d, -, H⟩ := splitTorus_labelled_cell_translation F T e
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  rintro ⟨⟨V⟩⟩
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  obtain ⟨s, hs, H⟩ := H V x.snd
  obtain ⟨t, -, -, ht⟩ := H ((((yonedaGrp.map e.hom).app (op x.snd.1.base)).hom
    (sliceExtensionActionGroupPoint F.property.1 F.property.2 V x))⁻¹)
  apply Functor.Fiber.hom_ext
  have h₁ := ht w x.fst x.iso rfl
  have h₂ := ht w' x.fst x.iso rfl
  rw [Pseudofunctor.StrongTrans.isoApp_hom] at h₁ h₂
  exact (cancel_mono (d.hom.app ⟨V, x.snd⟩)).mp (h₁.trans h₂.symm)

end HodgeAtoms.Stack
