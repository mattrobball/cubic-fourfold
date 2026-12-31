module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso

/-! # Spaces representing two 2-fibre products with equivalent fibres -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A map of 2-fibre products that is an equivalence on every fibre induces an isomorphism of
the representing algebraic spaces, with the expected value on points. -/
theorem exists_spaceRep_iso_of_fibre_equiv {F G F' G' : SchPseudofunctor.{u}} {T T' : Scheme.{u}}
    {a : F.StrongTrans G} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {a' : F'.StrongTrans G'} {t' : (schemeStack T').toSchPseudofunctor.StrongTrans G'}
    (Φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} a t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} a' t')
    (hΦ : ∀ X, (Φ.app X).toFunctor.IsEquivalence)
    (R : SpaceRep a t) (R' : SpaceRep a' t') :
    ∃ θ : R.space ⟶ R'.space, IsIso θ ∧ ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      θ.app b x = R'.pointOf ((Φ.app ⟨b⟩).toFunctor.obj (R.objOf x)) := by
  classical
  have hR {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : R.space.obj b) :
      Nonempty (R.objOf (R.space.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t v).obj (R.objOf x)) := by
    apply (R.pointOf_eq_iff).1
    rw [R.pointOf_restrict, R.pointOf_objOf, R.pointOf_objOf]
  let θ : R.space ⟶ R'.space :=
    { app := fun b => TypeCat.ofHom fun x =>
        R'.pointOf ((Φ.app ⟨b⟩).toFunctor.obj (R.objOf x))
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro x
        change R'.pointOf ((Φ.app ⟨b'⟩).toFunctor.obj (R.objOf (R.space.map v x))) =
          R'.space.map v (R'.pointOf ((Φ.app ⟨b⟩).toFunctor.obj (R.objOf x)))
        obtain ⟨e⟩ := hR v x
        exact ((R'.pointOf_eq_iff).2 ⟨(Φ.app ⟨b'⟩).toFunctor.mapIso e ≪≫
          (Cat.Hom.toNatIso (Φ.naturality v.toLoc)).app (R.objOf x)⟩).trans
            (R'.pointOf_restrict v _) }
  have hθ : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b),
      θ.app b x = R'.pointOf ((Φ.app ⟨b⟩).toFunctor.obj (R.objOf x)) := fun _ _ => rfl
  refine ⟨θ, ?_, hθ⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro b
  rw [CategoryTheory.isIso_iff_bijective]
  have := hΦ ⟨b⟩
  constructor
  · intro x y hxy
    have h1 := hxy
    rw [hθ, hθ] at h1
    obtain ⟨e⟩ := (R'.pointOf_eq_iff).1 h1
    have h2 := (R.pointOf_eq_iff).2 ⟨(Φ.app ⟨b⟩).toFunctor.preimageIso e⟩
    rwa [R.pointOf_objOf, R.pointOf_objOf] at h2
  · intro y
    let c := (Φ.app ⟨b⟩).toFunctor.objPreimage (R'.objOf y)
    refine ⟨R.pointOf c, ?_⟩
    rw [hθ]
    obtain ⟨e⟩ := R.objOf_pointOf_iso c
    rw [← R'.pointOf_objOf y]
    exact (R'.pointOf_eq_iff).2 ⟨(Φ.app ⟨b⟩).toFunctor.mapIso e ≪≫
      (Φ.app ⟨b⟩).toFunctor.objObjPreimageIso (R'.objOf y)⟩

end HodgeAtoms.Stack
