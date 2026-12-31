module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks in groupoids whose 2-fibre products with morphisms from `h_W`
have space representations whose projections to `h_W` are monomorphisms reflects
isomorphisms over `W`. -/
@[blueprint "reflects_iso_of_mono_rep"]
theorem reflectsIso_of_mono_rep
    {A B : StackInGroupoids.{u}} (o : StackInGroupoids.Hom A B)
    {W : Scheme.{u}}
    (hmono : ∀ t : StackInGroupoids.Hom (schemeStack W) B,
      ∃ R : SpaceRep o t, Mono R.toBase)
    (x y : A.toSchPseudofunctor.obj ⟨op W⟩)
    (hiso : Nonempty (((o.app ⟨op W⟩).toFunctor.obj x) ≅ ((o.app ⟨op W⟩).toFunctor.obj y))) :
    Nonempty (x ≅ y) := by
  obtain ⟨φ⟩ := hiso
  let ty : StackInGroupoids.Hom (schemeStack W) B :=
    pointTrans B.toSchPseudofunctor W ((o.app ⟨op W⟩).toFunctor.obj y)
  obtain ⟨R, hRmono⟩ := hmono ty
  haveI : Mono R.toBase := hRmono
  let idW : (schemeStack W).toSchPseudofunctor.obj ⟨op W⟩ := ULift.up (Discrete.mk (𝟙 W))
  have hty_id : (ty.app ⟨op W⟩).toFunctor.obj idW ≅ (o.app ⟨op W⟩).toFunctor.obj y :=
    (Cat.Hom.toNatIso (B.toSchPseudofunctor.mapId ⟨op W⟩)).app
      ((o.app ⟨op W⟩).toFunctor.obj y)
  let c₁ : CategoricalPullback (o.app ⟨op W⟩).toFunctor (ty.app ⟨op W⟩).toFunctor :=
    ⟨x, idW, φ ≪≫ hty_id.symm⟩
  let c₂ : CategoricalPullback (o.app ⟨op W⟩).toFunctor (ty.app ⟨op W⟩).toFunctor :=
    ⟨y, idW, hty_id.symm⟩
  have htoBase_pt : ∀ (c : CategoricalPullback (o.app ⟨op W⟩).toFunctor
      (ty.app ⟨op W⟩).toFunctor),
      R.toBase.app (op W) (R.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv (op W) c.snd := by
    intro c
    rw [R.toBase_app]
    obtain ⟨e⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj W) e.hom.snd
  have hcomp_eq : yonedaEquiv.symm (R.pointOf c₁) ≫ R.toBase =
      yonedaEquiv.symm (R.pointOf c₂) ≫ R.toBase := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      htoBase_pt c₁, htoBase_pt c₂]
  have hpteq : R.pointOf c₁ = R.pointOf c₂ :=
    yonedaEquiv.symm.injective ((cancel_mono R.toBase).mp hcomp_eq)
  obtain ⟨ec⟩ := R.pointOf_eq_iff.mp hpteq
  exact ⟨{ hom := ec.hom.fst
           inv := ec.inv.fst
           hom_inv_id := congrArg CategoricalPullback.Hom.fst ec.hom_inv_id
           inv_hom_id := congrArg CategoricalPullback.Hom.fst ec.inv_hom_id }⟩

end HodgeAtoms.Stack
