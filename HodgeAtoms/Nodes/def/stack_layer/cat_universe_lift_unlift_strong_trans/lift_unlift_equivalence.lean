module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u v' u' w₁ v₁ u₁

/-- Given a strong transformation `f : F.comp catULift ⟶ H` and a pointwise equivalence
`e : G.comp catULift ⟶ H`, `f` lifts to a strong transformation `g : F ⟶ G` with
`liftStrongTrans g ≫ e ≅ f`. -/
lemma exists_lift_of_pointwise_equivalence {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {F G H : B ⥤ᵖ Cat}
    (e : G.comp catULift.{w} ⟶ H) [∀ a, (e.app a).toFunctor.IsEquivalence]
    (f : F.comp catULift.{w} ⟶ H) :
    ∃ g : F ⟶ G, Nonempty (liftStrongTrans.{w} g ≫ e ≅ f) := by
  let E : Bicategory.Equivalence (G.comp catULift.{w}) H := e.equivalenceOfIsEquivalence
  have isoLU : ∀ (η : F.comp catULift.{w} ⟶ G.comp catULift.{w}),
      Nonempty (liftStrongTrans.{w} (unliftStrongTrans η) ≅ η) := fun η =>
    ⟨(Pseudofunctor.StrongTrans.isoMk (liftUnliftStrongTransAppIso η)
      (fun {a b} f => liftUnliftStrongTransAppIso_naturality η f)).symm⟩
  refine ⟨unliftStrongTrans (f ≫ E.inv), ?_⟩
  obtain ⟨h1⟩ := isoLU (f ≫ E.inv)
  exact ⟨Bicategory.whiskerRightIso h1 E.hom ≪≫
    Bicategory.associator f E.inv E.hom ≪≫
    Bicategory.whiskerLeftIso f E.counit ≪≫
    Bicategory.rightUnitor f⟩

end HodgeAtoms.Stack
