module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBase
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBaseRestrict
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

@[blueprint "postcomp_space_map"]
theorem exists_spaceRep_postcomp_map {F G H : SchPseudofunctor.{u}}
    (f : F.StrongTrans G) (g : G.StrongTrans H) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (S : SpaceRep g (t.vcomp g)) (R : SpaceRep (f.vcomp g) (t.vcomp g)) :
    ∃ q : R.space ⟶ S.space, ∀ b x,
      q.app b x = S.pointOf ((compFibreToBase f g (t.vcomp g) b).obj (R.objOf x)) := by
  classical
  have hR {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : R.space.obj b) :
      Nonempty (R.objOf (R.space.map v x) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) (t.vcomp g) v).obj (R.objOf x)) := by
    apply (R.pointOf_eq_iff).1
    calc
      R.pointOf (R.objOf (R.space.map v x)) = R.space.map v x := R.pointOf_objOf _
      _ = R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (f.vcomp g) (t.vcomp g) v).obj (R.objOf x)) := by
        rw [R.pointOf_restrict, R.pointOf_objOf]
  let q : R.space ⟶ S.space :=
    { app := fun b => TypeCat.ofHom fun x =>
        S.pointOf ((compFibreToBase f g (t.vcomp g) b).obj (R.objOf x))
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro x
        change S.pointOf ((compFibreToBase f g (t.vcomp g) b').obj
          (R.objOf (R.space.map v x))) =
          S.space.map v (S.pointOf ((compFibreToBase f g (t.vcomp g) b).obj (R.objOf x)))
        rw [← S.pointOf_restrict]
        apply (S.pointOf_eq_iff).2
        obtain ⟨e⟩ := hR v x
        exact ⟨(compFibreToBase f g (t.vcomp g) b').mapIso e ≪≫
          compFibreToBaseRestrict.{u, u + 1} f g (t.vcomp g) v (R.objOf x)⟩ }
  refine ⟨q, ?_⟩
  intro b x
  rfl

end HodgeAtoms.Stack
