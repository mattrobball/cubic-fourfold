module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_hom_bijection
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack.StacksBridge
universe u
set_option backward.isDefEq.respectTransparency false in
/-- The canonical hom bijection after equality normalization of the site bases
and pullback along a displayed scheme isomorphism. -/
@[blueprint "strict_fiber_scheme_hom_equiv"]
noncomputable def strictFiberSchemeHomEquiv
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (W : Scheme.{u}) (e : W ≅ V.left.obj)
    (A C : (toBigFppfProj B S hS 𝒳).Fiber V) :
    let fa := e.hom ≫ eqToHom (congrArg
      (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj)
      ((toBigFppfProj_obj B S hS 𝒳 A.val).symm.trans A.property).symm)
    let fc := e.hom ≫ eqToHom (congrArg
      (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj)
      ((toBigFppfProj_obj B S hS 𝒳 C.val).symm.trans C.property).symm)
    ((A ⟶ C) ≃
      ((𝒳.X.toSchPseudofunctor.map fa.op.toLoc).toFunctor.obj A.val.fiber ≅
       (𝒳.X.toSchPseudofunctor.map fc.op.toLoc).toFunctor.obj C.val.fiber)) := by
  classical
  obtain ⟨⟨⟨Va, a⟩, ha⟩, hA⟩ := A
  obtain ⟨⟨⟨Vc, c⟩, hc⟩, hC⟩ := C
  have hVa : Va = V := (toBigFppfProj_obj B S hS 𝒳 _).symm.trans hA
  have hVc : Vc = V := (toBigFppfProj_obj B S hS 𝒳 _).symm.trans hC
  subst Va
  subst Vc
  simp only [eqToHom_refl, Category.comp_id]
  let E := strictFiberHomEquiv B S hS 𝒳 V a c ha hc
  let F := (𝒳.X.toSchPseudofunctor.map e.hom.op.toLoc).toFunctor
  have hF : F.IsEquivalence := by
    let G := 𝒳.X.toSchPseudofunctor
    let I := (G.map e.inv.op.toLoc).toFunctor
    let η : 𝟭 (G.obj (.mk (op V.left.obj))) ≅ F ⋙ I :=
      (Cat.Hom.toNatIso (G.mapId (.mk (op V.left.obj)))).symm ≪≫
        Cat.Hom.toNatIso (G.mapComp' e.hom.op.toLoc e.inv.op.toLoc (𝟙 _) (by
          apply Discrete.ext
          exact congrArg Quiver.Hom.op e.inv_hom_id))
    let ε : I ⋙ F ≅ 𝟭 (G.obj (.mk (op W))) :=
      (Cat.Hom.toNatIso (G.mapComp' e.inv.op.toLoc e.hom.op.toLoc (𝟙 _) (by
          apply Discrete.ext
          exact congrArg Quiver.Hom.op e.hom_inv_id))).symm ≪≫
        Cat.Hom.toNatIso (G.mapId (.mk (op W)))
    exact Functor.IsEquivalence.mk' I η ε
  haveI := hF
  haveI : IsGroupoid (𝒳.X.toSchPseudofunctor.obj (.mk (op W))) := 𝒳.X.isGroupoid W
  let H : (F.obj a ⟶ F.obj c) ≃ (F.obj a ≅ F.obj c) :=
    { toFun := fun f => haveI := IsGroupoid.all_isIso f; asIso f
      invFun := fun f => f.hom
      left_inv := fun _ => rfl
      right_inv := fun _ => Iso.ext rfl }
  exact E.trans ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans H)
set_option backward.isDefEq.respectTransparency false in
/-- Normalize objects in a strict fibre and transport its hom set along a scheme
isomorphism to the original pseudofunctor's groupoid fibre. -/
@[blueprint "strict_fiber_scheme_iso_hom_bijection"]
theorem strict_fiber_scheme_iso_hom_bijection
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (W : Scheme.{u}) (e : W ≅ V.left.obj)
    (A C : (toBigFppfProj B S hS 𝒳).Fiber V) :
    let fa := e.hom ≫ eqToHom (congrArg
      (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj)
      ((toBigFppfProj_obj B S hS 𝒳 A.val).symm.trans A.property).symm)
    let fc := e.hom ≫ eqToHom (congrArg
      (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj)
      ((toBigFppfProj_obj B S hS 𝒳 C.val).symm.trans C.property).symm)
    Nonempty ((A ⟶ C) ≃
      ((𝒳.X.toSchPseudofunctor.map fa.op.toLoc).toFunctor.obj A.val.fiber ≅
       (𝒳.X.toSchPseudofunctor.map fc.op.toLoc).toFunctor.obj C.val.fiber)) := by
  exact ⟨strictFiberSchemeHomEquiv B S hS 𝒳 V W e A C⟩

end HodgeAtoms.Stack.StacksBridge
