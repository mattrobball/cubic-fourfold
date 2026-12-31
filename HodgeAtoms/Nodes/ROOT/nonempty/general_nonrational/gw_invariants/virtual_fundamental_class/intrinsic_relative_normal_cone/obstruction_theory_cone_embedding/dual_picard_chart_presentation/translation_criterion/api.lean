module

public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.arrows_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation

import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation

public section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonoidalCategory AddMonObj

namespace HodgeAtoms.Stack

universe u

/-- It suffices to compute the arrows on tests over the base, with their product.
The identity law follows by cancellation in the target groupoid. -/
theorem isAddActionGroupoidPresentation_of_translation {U : Scheme.{u}}
    (G C : Over U) [AddGrpObj G] [AddModObj G C]
    (X : TauCeti.AlgebraicGeometry.StackInGroupoids.{u})
    (ξ : X.toSchPseudofunctor.obj (.mk (op C.left))) :
    let a := AddModObj.vadd (M := G) (X := C)
    let s := (snd G C).left
    let F {T : Scheme.{u}} (x : T ⟶ C.left) :=
      (X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj ξ
    (∀ (T : Scheme.{u}) (x y : T ⟶ C.left), (F x ⟶ F y) → x ≫ C.hom = y ≫ C.hom) →
    ∀ (α : F s ⟶ F a.left)
      (θ : ∀ (T : Over U) (x y : T ⟶ C),
        {g : T ⟶ G // g +ᵥ x = y} ≃ (F x.left ⟶ F y.left)),
      (∀ (T : Over U) (x y : T ⟶ C) (g : T ⟶ G) (hg : g +ᵥ x = y),
        pullHom α (lift g x).left x.left y.left
          (congrArg (fun f : T ⟶ C => f.left) (lift_snd g x))
          (congrArg (fun f : T ⟶ C => f.left) hg) = θ T x y ⟨g, hg⟩) →
      (∀ (T : Over U) (x y z : T ⟶ C) (g h : T ⟶ G)
        (hg : g +ᵥ x = y) (hh : h +ᵥ y = z) (he : (h + g) +ᵥ x = z),
        θ T x z ⟨h + g, he⟩ = θ T x y ⟨g, hg⟩ ≫ θ T y z ⟨h, hh⟩) →
      IsAddActionGroupoidPresentation G C X.toSchPseudofunctor ξ := by
  intro a s F hbase α θ hθ hcomp
  unfold IsAddActionGroupoidPresentation
  refine ⟨α, ?_, ?_, ?_⟩
  · intro T x y
    refine actionGroupoidArrowBijective_of_over G C a T x y _ (hbase T x y) ?_
    intro h
    let T' := Over.mk (x ≫ C.hom)
    let x' : T' ⟶ C := Over.homMk x rfl
    let y' : T' ⟶ C := Over.homMk y h
    refine Eq.subst (motive := Function.Bijective) (funext fun g => ?_) (θ T' x' y').bijective
    exact (hθ T' x' y' g.val g.property).symm
  · intro T x
    have hz : (0 : T ⟶ G) +ᵥ x = x := zero_vadd _ _
    have h0 : θ T x x ⟨0, hz⟩ = 𝟙 _ := by
      have := X.isGroupoid T.left
      have he := hcomp T x x x 0 0 hz hz (by rw [zero_add]; exact hz)
      have hsub : (⟨0 + 0, by rw [zero_add]; exact hz⟩ : {g : T ⟶ G // g +ᵥ x = x}) = ⟨0, hz⟩ :=
        Subtype.ext (zero_add (0 : T ⟶ G))
      have he := (congrArg (θ T x x) hsub).symm.trans he
      exact (cancel_epi (θ T x x ⟨0, hz⟩)).mp (he.symm.trans (Category.comp_id _).symm)
    have aux (y : T ⟶ C) (hy : (0 : T ⟶ G) +ᵥ x = y) :
        HEq (θ T x y ⟨0, hy⟩) (𝟙 (F x.left)) := by
      have ey := hz.symm.trans hy
      cases ey
      exact heq_of_eq h0
    exact (heq_of_eq (hθ T x _ 0 rfl)).trans (aux _ rfl)
  · intro T x g h
    have aux (z : T ⟶ C) (hz : (h + g) +ᵥ x = z) :
        HEq (θ T x z ⟨h + g, hz⟩)
          (θ T x (g +ᵥ x) ⟨g, rfl⟩ ≫ θ T (g +ᵥ x) (h +ᵥ g +ᵥ x) ⟨h, rfl⟩) := by
      have ez : h +ᵥ g +ᵥ x = z := (add_vadd h g x).symm.trans hz
      cases ez
      exact heq_of_eq (hcomp T x _ _ g h rfl rfl (add_vadd h g x))
    exact (heq_of_eq (hθ T x _ (h + g) rfl)).trans ((aux _ rfl).trans
      (heq_of_eq (congrArg₂ (fun f k => f ≫ k) (hθ T x _ g rfl).symm
        (hθ T (g +ᵥ x) _ h rfl).symm)))

end HodgeAtoms.Stack
