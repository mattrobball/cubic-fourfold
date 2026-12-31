module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_components
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  (q : K ⟶ totalStack P)
  (r : ∀ T, K.obj T → R.obj T.as)
  (rMap : ∀ T {x y : K.obj T}, (x ⟶ y) → r T x = r T y)
  (rPull : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (x : K.obj a),
    R.map f.as (r a x) = r b ((K.map f).toFunctor.obj x))

/-- On total categories, a scalar-domain lift followed by the projection to the second factor is
the map which was lifted. -/
theorem scalarDomainLift_snd_map {x y : K.CoGrothendieck} (k : x ⟶ y) :
    (map (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
        (totalStackProj P))).map ((map (scalarDomainLift q r rMap rPull)).map k) =
      (map q).map k := by
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · rfl

/-- On total categories, inserting the unit or zero scalar and projecting back to the total stack
does nothing. -/
theorem scalarSection_snd_map (b : Bool) {x y : (totalStack P).CoGrothendieck} (k : x ⟶ y) :
    (map (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
        (totalStackProj P))).map ((map (scalarSection (R := R) (P := P) b)).map k) = k := by
  refine (scalarDomainLift_snd_map (𝟙 (totalStack P)) _ _ _ k).trans ?_
  fapply Pseudofunctor.CoGrothendieck.Hom.ext
  · rfl
  · simp
    erw [Category.comp_id]

/-- Inserting the unit scalar at an object of the total stack gives the pair of the scalar one and
that object. -/
theorem scalarSection_app_obj (T : LocallyDiscrete Cᵒᵖ) (x : (totalStack P).obj T) :
    ((scalarSection (R := R) (P := P) true).app T).toFunctor.obj x =
      CategoricalPullback.mk (Discrete.mk (1 : R.obj T.as), x.base) x (Iso.refl _) := rfl

/-- Inserting the zero scalar at an object of the total stack gives the pair of the scalar zero and
that object. -/
theorem scalarSection_false_app_obj (T : LocallyDiscrete Cᵒᵖ) (x : (totalStack P).obj T) :
    ((scalarSection (R := R) (P := P) false).app T).toFunctor.obj x =
      CategoricalPullback.mk (Discrete.mk (0 : R.obj T.as), x.base) x (Iso.refl _) := rfl

set_option quotPrecheck false

set_option hygiene false in
local notation "D" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" =>
  TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "D₂" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

set_option hygiene false in
local notation "prD" =>
  TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

/-- The multiplication map of scalars sends the point with scalars `s` and `t` to the point with
scalar `s * t`. -/
theorem scalarMultiply_app_obj (T : LocallyDiscrete Cᵒᵖ) (s t : R.obj T.as)
    (x : (totalStack P).obj T) :
    ((scalarMultiply (R := R) (P := P)).app T).toFunctor.obj
        (CategoricalPullback.mk (Discrete.mk s, ((prE ≫ totalStackProj P).app T).toFunctor.obj
            (CategoricalPullback.mk (Discrete.mk t, x.base) x (Iso.refl _)))
          (CategoricalPullback.mk (Discrete.mk t, x.base) x (Iso.refl _)) (Iso.refl _)) =
      CategoricalPullback.mk (Discrete.mk (s * t), x.base) x (Iso.refl _) := rfl

/-- The iterated-action map sends the point with scalars `s` and `t` to the point with scalar `s`
over the action of `t`. -/
theorem scalarIterate_app_obj (action : D ⟶ totalStack P) (T : LocallyDiscrete Cᵒᵖ)
    (s t : R.obj T.as) (x : (totalStack P).obj T) :
    ((scalarIterate (R := R) (P := P) action).app T).toFunctor.obj
        (CategoricalPullback.mk (Discrete.mk s, ((prE ≫ totalStackProj P).app T).toFunctor.obj
            (CategoricalPullback.mk (Discrete.mk t, x.base) x (Iso.refl _)))
          (CategoricalPullback.mk (Discrete.mk t, x.base) x (Iso.refl _)) (Iso.refl _)) =
      CategoricalPullback.mk (Discrete.mk s,
          ((action.app T).toFunctor.obj
            (CategoricalPullback.mk (Discrete.mk t, x.base) x (Iso.refl _))).base)
        ((action.app T).toFunctor.obj
          (CategoricalPullback.mk (Discrete.mk t, x.base) x (Iso.refl _))) (Iso.refl _) := rfl

/-- On total categories, the multiplication map and the projection have the same underlying arrow
of the total stack. -/
theorem scalarMultiply_snd_map {x y : (D₂).CoGrothendieck} (k : x ⟶ y) :
    (map prE).map ((map (scalarMultiply (R := R) (P := P))).map k) =
      (map prE).map ((map prD).map k) := by
  unfold scalarMultiply
  refine Eq.trans (scalarDomainLift_snd_map (prD ≫ prE) (fun _ a => a.fst.1.as * a.snd.fst.1.as)
    (fun _ {_ _} k => congrArg₂ (· * ·) (Discrete.eq_of_hom k.fst.1)
      (Discrete.eq_of_hom k.snd.fst.1))
    (fun f a => map_mul (R.map f.as).hom a.fst.1.as a.snd.fst.1.as) k) ?_
  exact (CategoryTheory.Functor.congr_hom
    (Pseudofunctor.CoGrothendieck.map_comp_eq prD prE) k).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- On total categories, the underlying arrow of the iterated-action map is the action applied to
the inner arrow. -/
theorem scalarIterate_snd_map (action : D ⟶ totalStack P) {x y : (D₂).CoGrothendieck}
    (k : x ⟶ y) :
    (map prE).map ((map (scalarIterate (R := R) (P := P) action)).map k) =
      (map action).map ((map prD).map k) := by
  unfold scalarIterate
  refine Eq.trans (scalarDomainLift_snd_map (prD ≫ action) (fun _ a => a.fst.1.as)
    (fun _ {_ _} k => Discrete.eq_of_hom k.fst.1) (fun _ _ => rfl) k) ?_
  exact (CategoryTheory.Functor.congr_hom
    (Pseudofunctor.CoGrothendieck.map_comp_eq prD action) k).trans
      ((Category.id_comp _).trans (Category.comp_id _))

/-- The value of `scalarMultiply` on total categories at the point with two scalars. -/
theorem scalarMultiply_map_obj (x : (totalStack P).CoGrothendieck)
    (s t : R.obj (op x.base)) :
    (map (scalarMultiply (R := R) (P := P))).obj
        (⟨x.base, CategoricalPullback.mk (Discrete.mk s,
            ((prE ≫ totalStackProj P).app ⟨op x.base⟩).toFunctor.obj
              (CategoricalPullback.mk (Discrete.mk t, x.fiber.base) x.fiber (Iso.refl _)))
          (CategoricalPullback.mk (Discrete.mk t, x.fiber.base) x.fiber (Iso.refl _))
          (Iso.refl _)⟩ : (D₂).CoGrothendieck) =
      (⟨x.base, CategoricalPullback.mk (Discrete.mk (s * t), x.fiber.base) x.fiber (Iso.refl _)⟩ : (D).CoGrothendieck) :=
  congrArg (fun z => (⟨x.base, z⟩ : (D).CoGrothendieck))
    (scalarMultiply_app_obj ⟨op x.base⟩ s t x.fiber)

/-- The value of the iterated-action map on total categories at the point with two scalars. -/
theorem scalarIterate_map_obj (action : D ⟶ totalStack P) (x : (totalStack P).CoGrothendieck)
    (s t : R.obj (op x.base)) :
    (map (scalarIterate (R := R) (P := P) action)).obj
        (⟨x.base, CategoricalPullback.mk (Discrete.mk s,
            ((prE ≫ totalStackProj P).app ⟨op x.base⟩).toFunctor.obj
              (CategoricalPullback.mk (Discrete.mk t, x.fiber.base) x.fiber (Iso.refl _)))
          (CategoricalPullback.mk (Discrete.mk t, x.fiber.base) x.fiber (Iso.refl _))
          (Iso.refl _)⟩ : (D₂).CoGrothendieck) =
      (⟨x.base, CategoricalPullback.mk (Discrete.mk s,
          ((map action).obj ⟨x.base, CategoricalPullback.mk (Discrete.mk t, x.fiber.base)
            x.fiber (Iso.refl _)⟩).fiber.base)
        ((map action).obj ⟨x.base, CategoricalPullback.mk (Discrete.mk t, x.fiber.base)
            x.fiber (Iso.refl _)⟩).fiber (Iso.refl _)⟩ : (D).CoGrothendieck) :=
  congrArg (fun z => (⟨x.base, z⟩ : (D).CoGrothendieck))
    (scalarIterate_app_obj action ⟨op x.base⟩ s t x.fiber)

end HodgeAtoms.Stack
