module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- A presheaf pullback square of algebraic spaces is 2-Cartesian as a square of stacks. -/
@[blueprint "alg_space_pullback_is_two_cartesian"]
theorem algSpacePullbackIsTwoCartesian
    {A B C D : AlgSpace.{u}}
    {a : A.obj ⟶ B.obj} {b : A.obj ⟶ C.obj}
    {f : B.obj ⟶ D.obj} {g : C.obj ⟶ D.obj}
    (h : IsPullback a b f g) :
    IsTwoCartesian (A := ofAlgSpace A) (B := ofAlgSpace B)
      (C := ofAlgSpace C) (D := ofAlgSpace D)
      (ofPresheafHom a) (ofPresheafHom b) (ofPresheafHom f) (ofPresheafHom g) := by
  let cell : (ofPresheafHom a : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace B).toSchPseudofunctor) ≫
      (ofPresheafHom f : (ofAlgSpace B).toSchPseudofunctor ⟶ (ofAlgSpace D).toSchPseudofunctor) ≅
      (ofPresheafHom b : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace C).toSchPseudofunctor) ≫
      (ofPresheafHom g : (ofAlgSpace C).toSchPseudofunctor ⟶ (ofAlgSpace D).toSchPseudofunctor) :=
    (Pseudofunctor.ofPresheafMapComp a f).symm.trans
      ((eqToIso (congrArg (ofPresheafHom (C := Scheme.{u})) h.w)).trans
        (Pseudofunctor.ofPresheafMapComp b g))
  refine ⟨{
    apex := (ofAlgSpace A).toSchPseudofunctor
    fst := ofPresheafHom a
    snd := ofPresheafHom b
    comm := cell
    isGroupoidValued_source := (ofAlgSpace B).isGroupoid
    isGroupoidValued_target := (ofAlgSpace D).isGroupoid
    isGroupoidValued_base := (ofAlgSpace C).isGroupoid
    isEquivalence := ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  intro V
  have hV := (Types.isPullback_iff _ _ _ _).1 (h.map ((evaluation _ _).obj V))
  refine
    { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
      full := ⟨fun {x y} k => by
        have hx : x.down.as = y.down.as :=
          hV.2.1 _ _ ⟨Discrete.eq_of_hom k.fst, Discrete.eq_of_hom k.snd⟩
        have hxy : x = y := by
          cases x; cases y; exact congrArg ULift.up (Discrete.ext hx)
        exact ⟨eqToHom hxy,
          CategoricalPullback.hom_ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩⟩
      essSurj := ⟨fun z => by
        obtain ⟨w, hw₁, hw₂⟩ := hV.2.2 z.fst.down.as z.snd.down.as (Discrete.eq_of_hom z.iso.hom)
        change a.app V w = z.fst.down.as at hw₁
        change b.app V w = z.snd.down.as at hw₂
        have h1 : ULift.up (Discrete.mk (a.app V w)) = z.fst :=
          congrArg (fun u => ULift.up (Discrete.mk u)) hw₁
        have h2 : ULift.up (Discrete.mk (b.app V w)) = z.snd :=
          congrArg (fun u => ULift.up (Discrete.mk u)) hw₂
        exact ⟨⟨⟨w⟩⟩, ⟨CategoricalPullback.mkIso
          (eqToIso h1) (eqToIso h2) (Subsingleton.elim _ _)⟩⟩⟩ }

end HodgeAtoms.Stack
