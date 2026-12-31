module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem scalarAtlas_totalFaithful {F G : SchPseudofunctor.{0}} (κ : F ⟶ G)
    (hκ : ∀ c, (κ.app c).toFunctor.Faithful) :
    (Pseudofunctor.CoGrothendieck.map κ).Faithful := by
  refine ⟨fun {x y} m₁ m₂ h => ?_⟩
  obtain ⟨b₁, φ₁⟩ := m₁
  obtain ⟨b₂, φ₂⟩ := m₂
  have hb : b₁ = b₂ := congrArg (fun k => k.base) h
  subst hb
  have h2 := eq_of_heq (Pseudofunctor.CoGrothendieck.Hom.mk.inj h).2
  have h3 := (cancel_mono _).1 h2
  have := hκ ⟨op x.base⟩
  have h4 := (κ.app ⟨op x.base⟩).toFunctor.map_injective h3
  subst h4
  rfl

variable {S U V : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {h : U ⟶ S} {q : V ⟶ U}

set_option backward.isDefEq.respectTransparency false in
theorem normalActionScaledArrow_vertical
    (B : PointedContractingA1Action (schemeStack U) Z π (schemeStackMap h))
    (T : Scheme.{0}) (s : Γ(T, ⊤)) {x y : Z.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    normalActionScaledArrow B ((ι Z.toSchPseudofunctor T).map f) s =
      (ι Z.toSchPseudofunctor T).map ((B.m T s).map f) := by
  let p := TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) π
  haveI : (Pseudofunctor.CoGrothendieck.map p).Faithful := by
    apply scalarAtlas_totalFaithful
    intro c
    letI : ((schemeStackMap (AffineSpace PUnit.{1} S ↘ S)).app c).toFunctor.Faithful :=
      ⟨fun {x y} _ _ _ => Discrete.hom_eq (X := x.down) (Y := y.down)⟩
    dsimp only [p]
    infer_instance
  obtain ⟨k, hk, he⟩ := normalActionScaledArrow_eq B ((ι Z.toSchPseudofunctor T).map f) s
  let a := (scalarSectionOnTest π (schemeStackMap h) T s).map f
  have ka : k = (ι (actionDomain (schemeStack U) Z π (schemeStackMap h)) T).map a := by
    apply (Pseudofunctor.CoGrothendieck.map p).map_injective
    refine hk.trans (Eq.trans ?_ (coGrothendieckMap_map_ι p T a).symm)
    rfl
  exact he.symm.trans ((congrArg (Pseudofunctor.CoGrothendieck.map B.action).map ka).trans
    (coGrothendieckMap_map_ι B.action T a))


end HodgeAtoms.Stack.CotangentLocal
