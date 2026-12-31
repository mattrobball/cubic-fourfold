module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.CategoryTheory.MorphismProperty.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every object of a stack in groupoids over `T` lifts locally along a morphism
`a : h_P ⟶ X` from a scheme stack whose 2-fibre products with morphisms `h_T ⟶ X`
are represented by scheme morphisms satisfying a morphism property `Q`. -/
@[blueprint "local_lift_of_scheme_rep"]
theorem exists_local_lift_of_scheme_rep
    {X : StackInGroupoids.{u}} {P : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack P) X)
    {Q : MorphismProperty Scheme.{u}}
    {T : Scheme.{u}}
    (ha : ∀ t : StackInGroupoids.Hom (schemeStack T) X,
      ∃ (R : SpaceRep a t) (Z : Scheme.{u}) (ε : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        ε.hom ≫ R.toBase = yoneda.map p ∧ Q p)
    (x : X.toSchPseudofunctor.obj ⟨op T⟩) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ T) (c : Z ⟶ P),
      Q p ∧
      Nonempty ((a.app ⟨op Z⟩).toFunctor.obj
          (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨c⟩⟩) ≅
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) := by
  let tι : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    pointTrans X.toSchPseudofunctor T x
  obtain ⟨R, Z, ε, p, hε, hpQ⟩ := ha tι
  set ξ : R.space.obj (op Z) := ε.hom.app (op Z) (𝟙 Z) with hξdef
  set cZ := R.objOf ξ with hcZdef
  have hsndpt : pt (yoneda.obj T) cZ.snd = p := by
    have h1 : R.toBase.app (op Z) ξ = p := by
      have h2 := congrArg (fun k : yoneda.obj Z ⟶ yoneda.obj T => k.app (op Z) (𝟙 Z)) hε
      simpa [hξdef] using h2
    rw [SpaceRep.toBase_app] at h1
    exact h1
  have hyZ : (tι.app ⟨op Z⟩).toFunctor.obj cZ.snd =
      (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x := by
    have h1 : (tι.app ⟨op Z⟩).toFunctor.obj cZ.snd =
        (X.toSchPseudofunctor.map (pt (yoneda.obj T) cZ.snd).op.toLoc).toFunctor.obj x := rfl
    rw [hsndpt] at h1
    exact h1
  exact ⟨Z, p, pt (yoneda.obj P) cZ.fst, hpQ, ⟨cZ.iso ≪≫ eqToIso hyZ⟩⟩

end HodgeAtoms.Stack
