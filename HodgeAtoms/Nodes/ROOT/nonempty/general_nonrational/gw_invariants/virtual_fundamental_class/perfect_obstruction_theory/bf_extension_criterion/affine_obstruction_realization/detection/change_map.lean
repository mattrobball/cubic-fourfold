module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.section_pair
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Obj" f:max t:max => (Pseudofunctor.StrongTrans.app f t).toFunctor
set_option quotPrecheck false in
local notation "Eval" e:max t:max => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e t)


set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- The map induced by a second section matches both endpoints: on the
diagonal it recovers that section, and on a pair where the two sections
agree after the first projection it recovers the tautological section. -/
theorem affineObstruction_change_map {U T S : SchPseudofunctor.{u}}
    {K : SchPseudofunctor.{u}}
    (q : U ⟶ S) (p a : T ⟶ U) (εq : a ≫ q ≅ p ≫ q)
    (d b : K ⟶ T) (c : d ≫ p ≅ b ≫ p)
    (x r : T ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q)) :
    let θ := εq ≪≫ (λ_ (p ≫ q)).symm
    let δ := (α_ d a q) ≪≫ Bicategory.whiskerLeftIso d εq ≪≫
      (α_ d p q).symm ≪≫ Bicategory.whiskerRightIso c q ≪≫ (α_ b p q)
    ∀
    (lx : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ a)
    (rx : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ 𝟙 (T))
    (_hx : lx.hom ▷ q ≫ θ.hom =
      (α_ x (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        x ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ x (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        rx.hom ▷ (p ≫ q))
    (lr : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ p)
    (rr : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ 𝟙 (T))
    (_hr : lr.hom ▷ q ≫ (λ_ (p ≫ q)).inv =
      (α_ r (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        r ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ r (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        rr.hom ▷ (p ≫ q))
    (t : LocallyDiscrete Scheme.{u}ᵒᵖ) (o : T.obj t)
    (thin : ∀ (a b : U.obj t) (f g : a ⟶ b), f = g)
    (z w : T ⟶ K),
    (z ≫ b ≅ 𝟙 (T)) → (w ≫ b ≅ 𝟙 (T)) → (w ≫ d ≅ 𝟙 (T)) →
    ((z ≫ d) ≫ x ≅ (z ≫ d) ≫ r) →
    ∃ (m : K ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} q (p ≫ q))
    (lm : m ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q) ≅ d ≫ a)
    (rm : m ≫ TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q) ≅ b),
    lm.hom ▷ q ≫ δ.hom =
      (α_ m (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} q (p ≫ q)) q).hom ≫
        m ◁ (twoFibreProductComm.{u,u+1} q (p ≫ q)).hom ≫
        (α_ m (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} q (p ≫ q)) (p ≫ q)).inv ≫
        rm.hom ▷ (p ≫ q) ∧
    Nonempty ((Obj (z ≫ m) t).obj o ≅ (Obj r t).obj o) ∧
    Nonempty ((Obj (w ≫ m) t).obj o ≅ (Obj x t).obj o) := by
  intro θ δ lx rx hx lr rr hr t o thin z w ez ew ed h
  obtain ⟨m,lm,rm,hm⟩ := (twoFibreProduct_universal.{u,u+1,u,u+1}
    (C := Scheme.{u}) q (p ≫ q) K).1 (d ≫ a) b δ
  exact ⟨m,lm,rm,hm,affineObstruction_section_pair q p a εq d b c x r m
    lx rx hx lm rm hm lr rr hr t o thin z w ez ew ed h⟩

end HodgeAtoms.Stack
