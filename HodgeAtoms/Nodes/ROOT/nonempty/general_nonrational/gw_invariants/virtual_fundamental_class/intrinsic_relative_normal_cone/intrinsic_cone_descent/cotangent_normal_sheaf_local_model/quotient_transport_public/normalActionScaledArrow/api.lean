module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {X N : StackInGroupoids.{u}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {b : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (B : PointedContractingA1Action X N π b)
    {x y : N.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (s : Γ(y.base, ⊤))

/-- The total arrow acts on the fibre and then compares restriction. -/
theorem normalActionScaledArrow_apply :
    normalActionScaledArrow B f s =
      ⟨f.base, (B.m x.base (f.base.appTop s)).map f.fiber ≫
        scalarActionPullbackAt π b B.action f.base s (B.restrictSection f.base s) y.fiber⟩ := by
  simp only [normalActionScaledArrow]

set_option quotPrecheck false in
local notation "pt(" z ", " t ")" =>
  (⟨(z).base, (scalarSectionOnTest π b (z).base t).obj (z).fiber⟩ :
    (actionDomain X N π b).CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
/-- The action on arrows at scalar sections lifts the original arrow on the
second projection and gives exactly the scaled arrow under the action. -/
theorem normalActionScaledArrow_eq :
    ∃ k : pt(x, f.base.appTop s) ⟶ pt(y, s),
      (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{u+1,u}
        (TauCeti.Stack.twoFiberProduct.snd.{u+1,u}
          (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u+1} S ↘ S)) b) π)).map k = f ∧
      (Pseudofunctor.CoGrothendieck.map B.action).map k = normalActionScaledArrow B f s := by
  let k : pt(x, f.base.appTop s) ⟶ pt(y, s) :=
    ⟨f.base, (scalarSectionOnTest π b x.base (f.base.appTop s)).map f.fiber ≫
      (B.restrictSection f.base s).hom.app y.fiber⟩
  refine ⟨k, ?_, ?_⟩
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    change (f.fiber ≫ ((B.restrictSection f.base s).hom.app y.fiber).snd) ≫ 𝟙 _ = f.fiber
    rw [B.coherence.2.2.2.2.2.2.1 f.base s y.fiber, Category.comp_id]
    exact Category.comp_id f.fiber
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    rw [eqToHom_refl, Category.comp_id]
    exact ((congrArg (fun t => t ≫ (B.action.naturality f.base.op.toLoc).hom.toNatTrans.app
        (pt(y, s)).fiber)
      (((B.action.app ⟨op x.base⟩).toFunctor).map_comp
        ((scalarSectionOnTest π b x.base (f.base.appTop s)).map f.fiber)
        ((B.restrictSection f.base s).hom.app y.fiber))).trans
      (Category.assoc _ _ _))

end HodgeAtoms.Stack
