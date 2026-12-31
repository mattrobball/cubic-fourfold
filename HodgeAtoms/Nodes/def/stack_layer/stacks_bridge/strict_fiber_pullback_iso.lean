module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack.StacksBridge
universe u
set_option backward.isDefEq.respectTransparency false in
/-- For the projection `toBigFppfProj` from the restricted total category `ToBigFppfObj`, a
total-category lift `α` over `r` identifies the normalized source strict-fibre object over
`U` with the pullback along `k` of the normalized target strict-fibre object over `V`. The
normalized objects are obtained by transporting `A.val.fiber` resp. `L.val.fiber` along the
strict-fibre base equalities `A.property` resp. `L.property` (via `toBigFppfProj_obj`) and
pulling back along the vertical scheme isomorphisms `eV.hom` resp. `eU.hom` in the commuting
square `eU.hom ≫ r.left.hom = k ≫ eV.hom`. The fibre component of `α` is invertible since
the fibres of the underlying stack in groupoids are groupoids; the comparison is that
component pulled back along `eU.hom`, followed by the pseudofunctor composition constraints
and transport along the square equality. -/
@[blueprint "strict_fiber_pullback_iso"]
noncomputable def strictFiberPullbackIso
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (Z W : Scheme.{u})
    (eU : Z ≅ U.left.obj) (eV : W ≅ V.left.obj) (k : Z ⟶ W)
    (r : U ⟶ V) (hr : eU.hom ≫ r.left.hom = k ≫ eV.hom)
    (A : (toBigFppfProj B S hS 𝒳).Fiber V)
    (L : (toBigFppfProj B S hS 𝒳).Fiber U)
    (α : L.val ⟶ A.val) (hα : (toBigFppfProj B S hS 𝒳).IsHomLift r α) :
    let fA := eV.hom ≫ eqToHom (congrArg
      (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj)
      ((toBigFppfProj_obj B S hS 𝒳 A.val).symm.trans A.property).symm)
    let fL := eU.hom ≫ eqToHom (congrArg
      (fun T : Stacks.AlgebraicGeometry.BigFppfOver B S hS => T.left.obj)
      ((toBigFppfProj_obj B S hS 𝒳 L.val).symm.trans L.property).symm)
    (𝒳.X.toSchPseudofunctor.map fL.op.toLoc).toFunctor.obj L.val.fiber ≅
      (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj
        ((𝒳.X.toSchPseudofunctor.map fA.op.toLoc).toFunctor.obj A.val.fiber) := by
  obtain ⟨⟨⟨Va, a⟩, ha⟩, hA⟩ := A
  obtain ⟨⟨⟨Ul, l⟩, hl⟩, hL⟩ := L
  have hVa : Va = V := (toBigFppfProj_obj B S hS 𝒳 _).symm.trans hA
  have hUl : Ul = U := (toBigFppfProj_obj B S hS 𝒳 _).symm.trans hL
  subst Va
  subst Ul
  simp only [eqToHom_refl, Category.comp_id]
  have hbase : α.base = r := by
    have := hα
    have h := IsHomLift.fac' (toBigFppfProj B S hS 𝒳) r α
    rw [toBigFppfProj_map] at h
    exact (cancel_mono (eqToHom (toBigFppfProj_obj B S hS 𝒳 _).symm)).mp
      ((cancel_epi (eqToHom (toBigFppfProj_obj B S hS 𝒳 _))).mp h)
  obtain ⟨r', β⟩ := α
  dsimp only at hbase
  subst r'
  let G := 𝒳.X.toSchPseudofunctor
  have : IsGroupoid (G.obj (.mk (op U.left.obj))) := 𝒳.X.isGroupoid U.left.obj
  have : IsIso β := IsGroupoid.all_isIso β
  exact (G.map eU.hom.op.toLoc).toFunctor.mapIso (asIso β) ≪≫
    ((Cat.Hom.toNatIso (G.mapComp r.left.hom.op.toLoc eU.hom.op.toLoc)).app a).symm ≪≫
    eqToIso (congrArg (fun f : Z ⟶ V.left.obj => (G.map f.op.toLoc).toFunctor.obj a) hr) ≪≫
    (Cat.Hom.toNatIso (G.mapComp eV.hom.op.toLoc k.op.toLoc)).app a
end HodgeAtoms.Stack.StacksBridge
