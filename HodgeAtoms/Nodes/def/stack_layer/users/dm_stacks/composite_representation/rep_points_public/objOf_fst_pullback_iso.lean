module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api

/-! # First projection of `SpaceRep.objOf` under pullback from a representing scheme -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a space representation `R` of `f ×_G t` whose representing space is isomorphic to
`yoneda.obj T` via `e`, the first projection of `R.objOf` at `e.hom.app (op L) φ` is isomorphic
to the pullback along `φ` of the first projection of `R.objOf` at `e.hom.app (op T) (𝟙 T)`. -/
theorem SpaceRep.objOf_fst_pullback_iso
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {η : Scheme.{u}} {t : (schemeStack η).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) {T L : Scheme.{u}} (e : yoneda.obj T ≅ R.space) (φ : L ⟶ T) :
    Nonempty ((R.objOf (e.hom.app (op L) φ)).fst ≅
      (F.map φ.op.toLoc).toFunctor.obj (R.objOf (e.hom.app (op T) (𝟙 T))).fst) := by
  let x₀ : R.space.obj (op T) := e.hom.app (op T) (𝟙 T)
  have hnat : R.space.map φ.op x₀ = e.hom.app (op L) φ := by
    have h := CategoryTheory.congr_fun (e.hom.naturality φ.op) (𝟙 T)
    change e.hom.app (op L) (φ ≫ 𝟙 T) = R.space.map φ.op x₀ at h
    rw [Category.comp_id] at h
    exact h.symm
  let niso := (R.naturality φ.op).app (ULift.up (Discrete.mk x₀))
  have hlhs : R.objOf (e.hom.app (op L) φ) =
      (((Pseudofunctor.ofPresheaf.{u + 1} R.space).map φ.op.toLoc).toFunctor ⋙ R.equiv (op L)).obj
        (ULift.up (Discrete.mk x₀)) :=
    (congrArg R.objOf hnat.symm).trans (R.objOf_eq (R.space.map φ.op x₀))
  have hrhs : (R.equiv (op T) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t φ.op).obj
        (ULift.up (Discrete.mk x₀)) =
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t φ.op).obj (R.objOf x₀) :=
    congrArg (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t φ.op).obj (R.objOf_eq x₀).symm
  let iso : R.objOf (e.hom.app (op L) φ) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t φ.op).obj (R.objOf x₀) :=
    eqToIso hlhs ≪≫ niso ≪≫ eqToIso hrhs
  exact ⟨{ hom := iso.hom.fst
           inv := iso.inv.fst
           hom_inv_id := congrArg CategoricalPullback.Hom.fst iso.hom_inv_id
           inv_hom_id := congrArg CategoricalPullback.Hom.fst iso.inv_hom_id }⟩

end HodgeAtoms.Stack
