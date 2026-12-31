module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import TauCeti.AlgebraicGeometry.Stack.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The base-change map `F ×_G I ⟶ F ×_G H` induced by `t : I ⟶ H` over `G`,
as a lift with first component the first projection and second component the
second projection followed by `t`, with projection isomorphisms compatible
with the canonical gluing modifications of the two 2-fibre products. -/
@[blueprint "flat_pullback_phi_lift"]
theorem flatPullbackPhiLift
    {F G H I : SchPseudofunctor.{u}}
    (f : F ⟶ G) (incl : H ⟶ G) (t : I ⟶ H) :
    ∃ φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ incl) ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f incl,
      ∃ α : φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (t ≫ incl),
      ∃ β : φ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl ≅
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ incl)) ≫ t,
        α.hom ▷ f ≫ (twoFibreProductComm.{u, u + 1} f (t ≫ incl)).hom ≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ incl)) t incl).inv =
        (α_ φ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f incl) f).hom ≫
          φ ◁ (twoFibreProductComm.{u, u + 1} f incl).hom ≫
          (α_ φ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f incl) incl).inv ≫ β.hom ▷ incl := by
  let πX := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (t ≫ incl)
  let πT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ incl)
  let θ' : πX ≫ f ≅ (πT ≫ t) ≫ incl :=
    (twoFibreProductComm.{u, u + 1} f (t ≫ incl)) ≪≫ (α_ πT t incl).symm
  refine ⟨twoFibreProductLift.{u, u + 1} f incl πX (πT ≫ t) θ',
    twoFibreProductLift_fstIso.{u, u + 1} f incl πX (πT ≫ t) θ',
    twoFibreProductLift_sndIso.{u, u + 1} f incl πX (πT ≫ t) θ', ?_⟩
  have h := twoFibreProductLift_comm.{u, u + 1} f incl πX (πT ≫ t) θ'
  have hθ : θ'.hom = (twoFibreProductComm.{u, u + 1} f (t ≫ incl)).hom ≫
    (α_ πT t incl).inv := rfl
  rw [hθ] at h
  exact h

end HodgeAtoms.Stack
