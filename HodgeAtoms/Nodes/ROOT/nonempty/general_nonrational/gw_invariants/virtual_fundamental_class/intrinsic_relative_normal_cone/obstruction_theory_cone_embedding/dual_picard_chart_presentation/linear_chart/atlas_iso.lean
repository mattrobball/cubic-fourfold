module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_equivariant

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_pullback

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)

variable {S : Scheme.{u}} {X Y Z W : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πW : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p}
    {h h' : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y W πW pY}

/-- A specified map is equivariant for the pullback action if it is
isomorphic to the lift of a morphism of actions over the base map. -/
theorem exists_equivariantMorphism_of_pullback_iso (P : ActionMorphismOver A h B)
    (hOver : h ≫ p ≅ pY)
    (φ : W.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} π h)
    (i : φ ≅ TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π h P.q πW P.over) :
    ∃ M : EquivariantMorphism B (A.pullback h pY hOver), M.φ = φ := by
  obtain ⟨R, hq, hover⟩ := A.exists_actionMorphismOver_pullback h pY hOver
  obtain ⟨q, over, zeroMod, actMod, r₁, r₂, r₃, r₄, r₅, r₆⟩ := R
  dsimp only at hq hover
  subst hq
  have hov : ∀ (T : Scheme.{u})
      (w : (twoFibreProductStack π h).toSchPseudofunctor.obj ⟨op T⟩),
      onTest(over, T) w = w.iso.hom := fun T w => (hover T w).trans (Category.id_comp _)
  refine exists_equivariantMorphism_of_actionMorphismOver P
    ⟨_, over, zeroMod, actMod, r₁, r₂, r₃, r₄, r₅, r₆⟩
    φ
    (whiskerRightIso i (TauCeti.Stack.twoFiberProduct.fst π h) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst π h P.q πW P.over)
    (whiskerRightIso i (TauCeti.Stack.twoFiberProduct.snd π h) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd π h P.q πW P.over) ?_ ?_ ?_
  · intro T w
    refine Eq.trans ?_ (congrArg (· ≫ _) (hov T _)).symm
    let f := onTest(i, T) w
    change atTest(π, T).map (f.fst ≫ 𝟙 _) ≫ onTest(P.over, T) w =
      _ ≫ atTest(h, T).map (f.snd ≫ 𝟙 _)
    rw [Category.comp_id, Category.comp_id]
    exact f.w
  · intro T a b f g h₁ h₂
    exact CategoricalPullback.hom_ext h₁ h₂
  · intro T a b f₁ f₂ hf
    have hf' : atTest(π, T).map f₁ ≫ b.iso.hom = a.iso.hom ≫ atTest(h, T).map f₂ :=
      (congrArg (_ ≫ ·) (hov T b)).symm.trans (hf.trans (congrArg (· ≫ _) (hov T a)))
    exact ⟨CategoricalPullback.mkIso (@asIso _ _ _ _ f₁ ((Z.isGroupoid T).all_isIso f₁))
      (@asIso _ _ _ _ f₂ ((Y.isGroupoid T).all_isIso f₂)) hf', rfl, rfl⟩

end HodgeAtoms.Cones
