module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Stack.StacksBridge
public section
namespace HodgeAtoms.Stack.StacksBridge
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The canonical hom bijection from a strict fibre of `toBigFppfProj`, the projection
functor of the restriction of `𝒳` to the big fppf site over `S`
(`def.stack_layer.stacks_bridge.to_big_fppf_cat`, with objects `ToBigFppfObj B S hS 𝒳`),
into the original pseudofunctor fibre, with the inverse identity constraint inserted
in the inverse direction. -/
@[blueprint "strict_fiber_hom_equiv"]
noncomputable def strictFiberHomEquiv (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))
    (hx : 𝒳.str x = V.hom.hom) (hy : 𝒳.str y = V.hom.hom) :
    ((Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 (⟨⟨V,x⟩,hx⟩ : ToBigFppfObj B S hS 𝒳)) ⟶
        Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 (⟨⟨V,y⟩,hy⟩ : ToBigFppfObj B S hS 𝒳))) ≃ (x ⟶ y)) := by
  let a : ToBigFppfObj B S hS 𝒳 := ⟨⟨V,x⟩,hx⟩
  let b : ToBigFppfObj B S hS 𝒳 := ⟨⟨V,y⟩,hy⟩
  let q := toBigFppfProj B S hS 𝒳
  let A := Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 a)
  let C := Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 b)
  let η := Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))
  have base_eq (f : A ⟶ C) : f.val.base = 𝟙 V := by
    have hf : q.IsHomLift (𝟙 V) f.val := f.property
    have h : q.map f.val = eqToHom (toBigFppfProj_obj B S hS 𝒳 a) ≫
        𝟙 V ≫ eqToHom (toBigFppfProj_obj B S hS 𝒳 b).symm :=
      IsHomLift.fac' q (𝟙 V) f.val
    rw [toBigFppfProj_map] at h
    have h' := (cancel_epi (eqToHom (toBigFppfProj_obj B S hS 𝒳 a))).mp h
    exact (cancel_mono (eqToHom (toBigFppfProj_obj B S hS 𝒳 b).symm)).mp h'
  let forward (f : A ⟶ C) : x ⟶ y :=
    f.val.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V =>
      (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj y) (base_eq f)) ≫ η.hom.app y
  let backward (g : x ⟶ y) : A ⟶ C := by
    let f : a ⟶ b := ⟨𝟙 V, g ≫ η.inv.app y⟩
    have : q.IsHomLift (𝟙 V) f :=
      IsHomLift.of_fac' q (𝟙 V) f
        (toBigFppfProj_obj B S hS 𝒳 a) (toBigFppfProj_obj B S hS 𝒳 b)
        (toBigFppfProj_map B S hS 𝒳 f)
    exact ⟨f, this⟩
  refine { toFun := forward, invFun := backward, left_inv := ?_, right_inv := ?_ }
  · intro f
    apply Subtype.ext
    obtain ⟨⟨k,g⟩, hf⟩ := f
    have hk := base_eq ⟨⟨k,g⟩,hf⟩
    dsimp only at hk
    subst k
    dsimp only [forward, backward]
    apply ToBigFppfHom.ext <;> simp [Category.assoc]
    exact Category.comp_id g
  · intro g
    simp [forward, backward, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The strict fibre hom set of the restricted total category is the hom set of the
original pseudofunctor fibre. The identity comparison is required because the
pseudofunctor need not preserve identities strictly. -/
@[blueprint "strict_fiber_hom_bijection"]
theorem strict_fiber_hom_bijection (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (x y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))
    (hx : 𝒳.str x = V.hom.hom) (hy : 𝒳.str y = V.hom.hom) :
    Nonempty ((Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 (⟨⟨V,x⟩,hx⟩ : ToBigFppfObj B S hS 𝒳)) ⟶
        Functor.Fiber.mk (toBigFppfProj_obj B S hS 𝒳 (⟨⟨V,y⟩,hy⟩ : ToBigFppfObj B S hS 𝒳))) ≃ (x ⟶ y)) := by
  exact ⟨strictFiberHomEquiv B S hS 𝒳 V x y hx hy⟩

end HodgeAtoms.Stack.StacksBridge
