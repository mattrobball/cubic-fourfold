module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

/-! # Comparing a representation of a 2-fibre product with a scheme -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Every representation of a 2-fibre product whose points are matched with those of a scheme `C`
by a relation compatible with restriction is isomorphic to `C`, over the base. -/
@[blueprint "space_rep_iso_of_point_relation"]
theorem SpaceRep.exists_iso_yoneda_of_pointRelation
    {X G : SchPseudofunctor.{0}} {π : X.StrongTrans G} {T : Scheme.{0}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep π t)
    {C : Scheme.{0}} (p : C ⟶ T)
    (Rel : ∀ (W : Scheme.{0}),
      CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor → (W ⟶ C) → Prop)
    (ex : ∀ W z, ∃ l, Rel W z l)
    (uniq : ∀ (W : Scheme.{0}) (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l l' : W ⟶ C), Rel W z l → Rel W z l' → l = l')
    (congr : ∀ (W : Scheme.{0})
      (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), (z ⟶ z') → Rel W z l → Rel W z' l)
    (inj : ∀ (W : Scheme.{0})
      (z z' : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), Rel W z l → Rel W z' l → Nonempty (z ≅ z'))
    (res : ∀ (W V : Scheme.{0}) (v : V ⟶ W)
      (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), Rel W z l →
      Rel V ((TauCeti.Stack.twoFiberProduct.map.{1, 0} π t v.op).obj z) (v ≫ l))
    (surj : ∀ W (l : W ⟶ C), ∃ z, Rel W z l)
    (over : ∀ (W : Scheme.{0}) (z : CategoricalPullback (π.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (l : W ⟶ C), Rel W z l → l ≫ p = z.snd.down.as) :
    ∃ e : R.space ≅ yoneda.obj C, e.hom ≫ yoneda.map p = R.toBase ∧
      ∀ (W : Scheme.{0}) (r : R.space.obj (op W)), Rel W (R.objOf r) (e.hom.app (op W) r) := by
  choose inv hinv using ex
  have hres : ∀ {b b' : Scheme.{0}ᵒᵖ} (v : b ⟶ b') (r : R.space.obj b),
      inv b'.unop (R.objOf (R.space.map v r)) = v.unop ≫ inv b.unop (R.objOf r) := by
    intro b b' v r
    have h : R.pointOf ((TauCeti.Stack.twoFiberProduct.map.{1, 0} π t v).obj (R.objOf r)) =
        R.space.map v r := by
      rw [R.pointOf_restrict v, R.pointOf_objOf]
    obtain ⟨e⟩ := R.objOf_pointOf_iso
      ((TauCeti.Stack.twoFiberProduct.map.{1, 0} π t v).obj (R.objOf r))
    rw [h] at e
    exact uniq _ _ _ _ (hinv _ _)
      (congr _ _ _ _ e.inv (res _ _ v.unop _ _ (hinv _ _)))
  let e : R.space ⟶ yoneda.obj C :=
    { app := fun b => TypeCat.ofHom (fun r => inv b.unop (R.objOf r))
      naturality := fun b b' v => by
        ext r
        exact hres v r }
  have he : ∀ b, Function.Bijective (fun r : R.space.obj b => inv b.unop (R.objOf r)) := by
    intro b
    refine ⟨fun r s h => ?_, fun l => ?_⟩
    · have hr := hinv b.unop (R.objOf r)
      have hs := hinv b.unop (R.objOf s)
      rw [show inv b.unop (R.objOf r) = inv b.unop (R.objOf s) from h] at hr
      have := (R.pointOf_eq_iff).2 (inj _ _ _ _ hr hs)
      rwa [R.pointOf_objOf, R.pointOf_objOf] at this
    · obtain ⟨z, hz⟩ := surj b.unop l
      refine ⟨R.pointOf z, ?_⟩
      obtain ⟨i⟩ := R.objOf_pointOf_iso z
      exact uniq _ _ _ _ (hinv _ _) (congr _ _ _ _ i.inv hz)
  have : ∀ b, IsIso (e.app b) := fun b => (isIso_iff_bijective (e.app b)).2 (he b)
  have : IsIso e := NatIso.isIso_of_isIso_app e
  refine ⟨asIso e, ?_, fun W r => hinv _ _⟩
  apply NatTrans.ext
  funext b
  ext r
  change inv b.unop (R.objOf r) ≫ p = R.toBase.app b r
  rw [over _ _ _ (hinv _ _), R.toBase_app]
  rfl

end HodgeAtoms.Stack
