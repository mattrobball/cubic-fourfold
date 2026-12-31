module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import all HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

/-! # The section functor of a trivial action with the labels forgotten -/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe w z v u r

namespace HodgeAtoms

private theorem cast_obj_of_heq {C : Type*} [Category* C] {E : Type*} [Category* E]
    {Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (h : Q = Q') (H : Q.CoGrothendieckᵒᵖ ⥤ E)
    (x : Q.CoGrothendieck) (y : Q'.CoGrothendieck) (e : HEq x y) :
    (cast (congrArg (fun P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z} => P.CoGrothendieckᵒᵖ ⥤ E) h)
      H).obj (op y) = H.obj (op x) := by
  subst h
  rw [eq_of_heq e, cast_eq]

private theorem cast_map_of_heq {C : Type*} [Category* C] {E : Type*} [Category* E]
    {Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}} (h : Q = Q') (H : Q.CoGrothendieckᵒᵖ ⥤ E)
    (b b' : C) (g : b ⟶ b') (x : Q.obj ⟨op b⟩) (x' : Q.obj ⟨op b'⟩) (y : Q'.obj ⟨op b⟩)
    (y' : Q'.obj ⟨op b'⟩) (φ : x ⟶ (Q.map g.op.toLoc).toFunctor.obj x')
    (ψ : y ⟶ (Q'.map g.op.toLoc).toFunctor.obj y') (e : HEq x y) (e' : HEq x' y')
    (eφ : HEq φ ψ) :
    HEq ((cast (congrArg (fun P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z} => P.CoGrothendieckᵒᵖ ⥤ E) h)
        H).map (Quiver.Hom.op (⟨g, ψ⟩ : (⟨b, y⟩ : Q'.CoGrothendieck) ⟶ ⟨b', y'⟩)))
      (H.map (Quiver.Hom.op (⟨g, φ⟩ : (⟨b, x⟩ : Q.CoGrothendieck) ⟶ ⟨b', x'⟩))) := by
  subst h
  obtain rfl := eq_of_heq e
  obtain rfl := eq_of_heq e'
  obtain rfl := eq_of_heq eφ
  rw [cast_eq]

private theorem map_heq_of_heq {A B : Type*} [Category* A] [Category* B] (H : A ⥤ B)
    {x y x' y' : A} (a : x ⟶ y) (b : x' ⟶ y') (hx : x = x') (hy : y = y') (h : HEq a b) :
    HEq (H.map a) (H.map b) := by
  subst hx hy
  rw [eq_of_heq h]

/-- For the trivial action, the section functor with the labels forgotten sends a point to itself
and an arrow to its inverse. -/
@[blueprint "action_section_functor_trivial_forget_labels"]
theorem actionSectionFunctor_trivial_forgetLabels {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r}) (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∃ h : ∀ y : F.CoGrothendieck,
        (Stack.grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) F).obj
          ((actionSectionFunctor (trivialCoherentAction P F) hF).obj (op y)) = ⟨op y.base, y.fiber⟩,
      ∀ {y y' : F.CoGrothendieck} (f : y ⟶ y') [IsIso f.fiber],
        eqToHom (h y').symm ≫
            (Stack.grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) F).map
              ((actionSectionFunctor (trivialCoherentAction P F) hF).map f.op) ≫
          eqToHom (h y) =
          (⟨f.base.op, inv f.fiber⟩ :
            (⟨op y'.base, y'.fiber⟩ : F.Grothendieck) ⟶ ⟨op y.base, y.fiber⟩) := by
  let A := trivialCoherentAction P F
  haveI : ∀ b, IsGroupoid (A.action.obj b) := fun b => action_fiber_isGroupoid A hF b.as
  let H := Stack.grothSectionFunctor A.action P.singleObjSection.toFunctor
  have hobj : ∀ y : F.CoGrothendieck,
      (actionSectionFunctor A hF).obj (op y) = H.obj (op ⟨y.base, y.fiber⟩) := fun y =>
    cast_obj_of_heq A.restrict H ⟨y.base, y.fiber⟩ y (by
      have aux : ∀ (Q Q' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) (e : Q = Q') (b : C)
          (x : Q.obj ⟨op b⟩) (x' : Q'.obj ⟨op b⟩), HEq x x' →
          HEq (⟨b, x⟩ : Q.CoGrothendieck) (⟨b, x'⟩ : Q'.CoGrothendieck) := by
        intro Q Q' e b x x' ex
        subst e
        rw [eq_of_heq ex]
      exact aux _ _ A.restrict y.base y.fiber y.fiber HEq.rfl)
  have h : ∀ y : F.CoGrothendieck,
      (Stack.grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) F).obj
        ((actionSectionFunctor A hF).obj (op y)) = ⟨op y.base, y.fiber⟩ := fun y => by
    rw [hobj y]
    rfl
  refine ⟨h, fun {y y'} f _ => ?_⟩
  have hmap : HEq ((actionSectionFunctor A hF).map f.op)
      (H.map (Quiver.Hom.op (⟨f.base, f.fiber⟩ :
        (⟨y.base, y.fiber⟩ : (P.singleObjSection.toFunctor.toPseudofunctor.comp
          A.action).CoGrothendieck) ⟶ ⟨y'.base, y'.fiber⟩))) :=
    cast_map_of_heq A.restrict H y.base y'.base f.base y.fiber y'.fiber y.fiber y'.fiber f.fiber
      f.fiber HEq.rfl HEq.rfl HEq.rfl
  have k := map_heq_of_heq (Stack.grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) F)
    _ _ (hobj y') (hobj y) hmap
  apply eq_of_heq
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans (k.trans (heq_of_eq ?_)))
  rfl

end HodgeAtoms
