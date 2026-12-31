module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# The point space of an algebraic space as a stack
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For an algebraic space `X`, the identification of field-valued points is a homeomorphism from
the point space `Points X` of the algebraic space to the point space
`dmFiniteTypeProperStacks.points (ofAlgSpace X)` of `X` viewed as a stack (with
`dmFiniteTypeProperStacks.pointsTopology`): it sends the class of a field-valued point `(S, x)`
with `x ∈ X(S)` to the class of the same field point `(S, x)` of the discrete stack. -/
@[blueprint "def.stack_layer.users.dm_realization.child1"]
theorem points_space_agreement_homeomorph (X : AlgSpace.{u}) :
    ∃ e : @Homeomorph (Points X.obj)
        (dmFiniteTypeProperStacks.points (ofAlgSpace X)) inferInstance
        (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace X)),
      ∀ a : FieldPoint X.obj,
        e (Points.mk a) =
          (Quot.mk _ ⟨a.S, a.isSpecOfField,
            (show ULift.{u + 1} (Discrete (X.obj.obj (op a.S))) from ⟨⟨a.x⟩⟩)⟩ :
            StackPoints (ofAlgSpace X)) := by
  let toFun : Points X.obj → StackPoints (ofAlgSpace X) :=
    Points.lift (fun a : FieldPoint X.obj =>
      (Quot.mk _ ⟨a.S, a.isSpecOfField,
        (show ULift.{u + 1} (Discrete (X.obj.obj (op a.S))) from ⟨⟨a.x⟩⟩)⟩ :
        StackPoints (ofAlgSpace X))) (by
      rintro a b ⟨L, hL, i, j, h⟩
      have sub : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} X.obj).obj (.mk (op L))} (p q : M ⟶ N), p = q :=
        fun p q => Subsingleton.elim p q
      exact Quot.sound ⟨L, hL, i, j, ⟨⟨homOfEq X.obj h, homOfEq X.obj h.symm, sub _ _, sub _ _⟩⟩⟩)
  let invFun : StackPoints (ofAlgSpace X) → Points X.obj :=
    Quot.lift (fun a =>
      Points.mk (⟨a.S, a.isSpecOfField, pt X.obj a.x⟩ : FieldPoint X.obj)) (by
      rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
      exact Points.sound ⟨L, hL, i, j, hom_eq X.obj e.hom⟩)
  have hleft : Function.LeftInverse invFun toFun := by
    refine Points.ind fun a => ?_
    cases a
    dsimp only [toFun, invFun]
    erw [Points.lift_mk]; rfl
  have hright : Function.RightInverse invFun toFun := by
    refine Quot.ind fun a => ?_
    rcases a with ⟨S, hS, ⟨⟨x⟩⟩⟩
    dsimp only [toFun, invFun, Quot.lift_mk]
    erw [Points.lift_mk]; rfl
  have hcontTo : @Continuous _ _ inferInstance (StackPoints.instTopologicalSpace (ofAlgSpace X))
      toFun := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
    rw [continuous_coinduced_dom]
    let p : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap u
    have hfun : (toFun ∘ fun y => Points.map u (schemePoint U y)) = StackPoints.ofScheme p := by
      funext y
      simp only [Function.comp_apply, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
      change toFun (Points.mk ⟨Spec (U.residueField y),
        ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        u.app (op (Spec (U.residueField y))) (U.fromSpecResidueField y)⟩) =
        Quot.mk _ ⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          ⟨⟨X.obj.map (U.fromSpecResidueField y).op (u.app (op U) (𝟙 U))⟩⟩⟩
      have hnat := NatTrans.naturality_apply u (U.fromSpecResidueField y).op (𝟙 U)
      have hcomp : (yoneda.obj U).map (U.fromSpecResidueField y).op (𝟙 U) =
          U.fromSpecResidueField y := by
        change U.fromSpecResidueField y ≫ 𝟙 U = U.fromSpecResidueField y
        exact Category.comp_id _
      rw [hcomp] at hnat
      dsimp only [toFun]
      erw [Points.lift_mk, hnat]
    rw [hfun]
    exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := p) continuous_coinduced_rng)
  have hcontInv : @Continuous _ _ (StackPoints.instTopologicalSpace (ofAlgSpace X)) inferInstance
      invFun := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
    rw [continuous_coinduced_dom]
    let u : yoneda.obj U ⟶ X.obj := homOfStrongTrans p
    have hfun : (invFun ∘ StackPoints.ofScheme p) =
        fun y => Points.map u (schemePoint U y) := by
      funext y
      simp only [Function.comp_apply, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
      change Points.mk (⟨Spec (U.residueField y),
        ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        X.obj.map (U.fromSpecResidueField y).op (u.app (op U) (𝟙 U))⟩ : FieldPoint X.obj) =
        Points.mk ⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app (op (Spec (U.residueField y))) (U.fromSpecResidueField y)⟩
      have hnat := NatTrans.naturality_apply u (U.fromSpecResidueField y).op (𝟙 U)
      have hcomp : (yoneda.obj U).map (U.fromSpecResidueField y).op (𝟙 U) =
          U.fromSpecResidueField y := by
        change U.fromSpecResidueField y ≫ 𝟙 U = U.fromSpecResidueField y
        exact Category.comp_id _
      rw [hcomp] at hnat
      rw [hnat]
    rw [hfun]
    exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u) continuous_coinduced_rng)
  let e : @Homeomorph (Points X.obj)
      (dmFiniteTypeProperStacks.points (ofAlgSpace X)) inferInstance
      (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace X)) :=
    @Homeomorph.mk _ _ inferInstance (StackPoints.instTopologicalSpace (ofAlgSpace X))
      ⟨toFun, invFun, hleft, hright⟩ hcontTo hcontInv
  refine ⟨e, ?_⟩
  intro a
  change toFun (Points.mk a) = _
  rw [show toFun (Points.mk a) = toFun (Points.mk a) from rfl]
  exact Points.lift_mk _ _ a

end HodgeAtoms.Stack
