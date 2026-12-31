module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.classified_torsor_test_arrow
import HodgeAtoms.Nodes.Concepts.mixed_stage_torsor_total_comparison
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local irreducible] stackActionQuotientSlicePresentation

/-- The universal torsor on the mixed stage maps coherently to the good
pair's torsor over the actual map of every test to the good-pair base. -/
@[blueprint "good_pair_torsor_classification_cone"]
theorem goodPairTorsorClassificationCone {k : Type u} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r)))) X.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let c := (a.toQuotient q).left
    let R := map c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    ∃ ρ : R ⟶ (Functor.const _).obj t, ∀ x,
      (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x) := by
  intro S G P H q c R t
  obtain ⟨e, he⟩ := mixedStageTorsorTotalComparison G X A a.classifying
  obtain ⟨mark⟩ := a.classifies
  let h := classifiedTorsorTestArrow G a.pair.torsorObject a.classifying.left mark
  let rB := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left a.classifying.left
  let ρ := e.hom ≫ Functor.whiskerLeft (map rB) h.val
  refine ⟨ρ, ?_⟩
  intro x
  let y := (map rB).obj x
  have h₀ := he x
  have h₁ := h.property y
  exact IsHomLift.comp_lift_id_left (totalProj H) (show x.base ⟶ a.pair.quotient.left from y.fiber.down.as)
    (h.val.app y) (e.hom.app x)

end HodgeAtoms.Stack
