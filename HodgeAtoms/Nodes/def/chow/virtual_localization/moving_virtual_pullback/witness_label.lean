module

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_inverse

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell_witness
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.restricted_label
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_conjugation
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support

/-! # What a witness of the labelled quotient cell says at one point -/

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u v w v' w'

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- An isomorphism of a total category over the identity of a base is, with its inverse, an
equality of objects on bases. -/
theorem vertical_iso_base {C : Type*} [Category* C] {Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    {a b : Z.CoGrothendieck} (f : a ≅ b)
    (h : (Pseudofunctor.CoGrothendieck.forget Z).IsHomLift (𝟙 b.base) f.hom) :
    (∃ r, f.hom.base = eqToHom r) ∧ (∃ r, f.inv.base = eqToHom r) := by
  let p := Pseudofunctor.CoGrothendieck.forget Z
  have h₁ : a.base = b.base := IsHomLift.domain_eq p (𝟙 b.base) f.hom
  have h₂ : f.hom.base = eqToHom h₁ ≫ 𝟙 b.base ≫ eqToHom rfl :=
    IsHomLift.fac' p (𝟙 b.base) f.hom
  rw [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂
  have h₃ : f.hom.base ≫ f.inv.base = 𝟙 a.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base f.hom_inv_id
  rw [h₂] at h₃
  exact ⟨⟨_, h₂⟩, ⟨h₁.symm, (cancel_epi (eqToHom h₁)).mp (h₃.trans (eqToHom_trans h₁ h₁.symm).symm)⟩⟩

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The invariant map of a witness is the canonical cocone: the identity of the presentation
satisfies the evaluation property for it. -/
theorem witness_evaluationId {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (a₁ a₂ : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase F)).X (OnBase F).X)
    (h₁ : a₁ = groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
    (h₂ : a₂ = (trivialDmStackGroupAction T F).smul)
    (hP : (∀ U, IsGroupoid ((stackActionQuotientSlicePresentation G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).1.obj ⟨U⟩)) ∧
      (stackActionQuotientSlicePresentation G F
        (trivialCoherentAction (yonedaGrp.obj G) F.val)).1.IsStack (Scheme.fppfTopology.over S))
    (w : StackActionQuotientLabelledCellWitness G F T e a₁ a₂ h₁ h₂) :
    IsTorsorQuotientCoconeEvaluationId G F ⟨_, hP⟩
      (trivialCoherentAction (yonedaGrp.obj G) F.val) w.quotient (𝟙 _) := by
  have hrec : ∀ {α : Type _} {a b : α} {φ : (x : α) → a = x → Type _} (h : a = b)
      (x : φ a rfl), HEq (Eq.rec (motive := φ) x h) x := by
    rintro _ _ _ _ rfl x
    exact HEq.rfl
  refine (IsTorsorQuotientCoconeEvaluationId.iff_evaluation G ?_).mpr w.quotient_canonical
  exact hrec _ _

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The cell of a witness at a point is conjugate, over an equality of bases, to the label of the
invariant map of the witness at the inverse of the group component of the point. -/
theorem witness_cell_conjugate_label {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (T : Grp (Over S)) (e : T ≅ G)
    (w : StackActionQuotientLabelledCellWitness G F T e
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
      (trivialDmStackGroupAction T F).smul rfl rfl)
    (V : Scheme.{u}) (x : Limits.CategoricalPullback
      ((schemeOverStack T.X).toBase.app ⟨op V⟩).toFunctor
      ((OnBase F).toBase.app ⟨op V⟩).toFunctor) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let P := stackActionQuotientSlicePresentation G F A
    let U := x.snd.1.base
    let g := ((yonedaGrp.map e.hom).app (op U)).hom
      (sliceExtensionActionGroupPoint F.property.1 F.property.2 V x)
    let y := (w.quotient.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj
      x.snd.1.fiber
    let L : P.1.CoGrothendieck := ⟨U, y⟩
    let l : L ⟶ L := ⟨𝟙 U,
      (trivialActionLabelIso (yonedaGrp.obj G) F.val P.1 w.quotient U g⁻¹ x.snd.1.fiber).hom ≫
        (P.1.mapId ⟨op U⟩).inv.toNatTrans.app y⟩
    ∃ c : (Pseudofunctor.CoGrothendieck.map (stackActionQuotientAtlasMap G F A).left ⋙
        sliceExtensionTotalComparison P.1).obj ⟨V, x.snd⟩ ≅ L,
      (∃ h, c.hom.base = eqToHom h) ∧
      c.inv ≫ ((Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app x).val ≫
        c.hom = l := by
  intro A P U g y L l
  have hw := w.labelled V x
  dsimp only at hw
  rw [trivialActionLabelIso_inv] at hw
  exact vertical_conjugation_of_fiber_heq
    ((Pseudofunctor.StrongTrans.isoApp w.cell ⟨op V⟩).hom.toNatTrans.app x).val l
    (w.comparison.app ⟨V, x.snd⟩)
    (congrArg (fun a => (⟨U, a⟩ : P.1.CoGrothendieck))
      (restrictedLabel_obj G F P.1 w.quotient U x.snd.1.fiber))
    (vertical_iso_base (w.comparison.app ⟨V, x.snd⟩) (w.comparison_lifts ⟨V, x.snd⟩)).1
    (fiber_hom_base_eq_id _) rfl hw

end HodgeAtoms.Stack
