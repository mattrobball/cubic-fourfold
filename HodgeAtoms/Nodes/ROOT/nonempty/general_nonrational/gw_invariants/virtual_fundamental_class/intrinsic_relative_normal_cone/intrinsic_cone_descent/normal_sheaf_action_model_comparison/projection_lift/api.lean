module

public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components

public section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe vc uc v u

variable {C : Type uc} [Category.{vc} C]
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, u}}
  (P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{v, u})

/-- Objectwise lifting of isomorphisms along the functor on contravariant Grothendieck categories
induced by the total-stack projection `totalStackProj P`. -/
theorem totalStackProjectionLift
    (b : (totalStack P).CoGrothendieck) (c : X.CoGrothendieck)
    (e : c ≅ (Pseudofunctor.CoGrothendieck.map (totalStackProj P)).obj b) :
    ∃ b' : (totalStack P).CoGrothendieck,
      ∃ h : (Pseudofunctor.CoGrothendieck.map (totalStackProj P)).obj b' = c,
      ∃ j : b' ≅ b,
        (Pseudofunctor.CoGrothendieck.map (totalStackProj P)).map j.hom = eqToHom h ≫ e.hom := by
  let Q := Pseudofunctor.CoGrothendieck.map (totalStackProj P)
  let T := totalStackComparison P
  have : T.IsEquivalence := totalStackComparison_isEquivalence P
  let b' : (totalStack P).CoGrothendieck :=
    ⟨c.base, ⟨c.fiber, (P.map e.hom.op.toLoc).toFunctor.obj (T.obj b).fiber⟩⟩
  let f : T.obj b' ⟶ T.obj b :=
    { base := e.hom
      fiber := 𝟙 ((P.map e.hom.op.toLoc).toFunctor.obj (T.obj b).fiber) }
  have : IsIso f.base := inferInstanceAs (IsIso e.hom)
  have : IsIso f.fiber := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso f := coGrothendieck_hom_isIso_of_components f
  let j : b' ≅ b := T.preimageIso (asIso f)
  have h : Q.obj b' = c := rfl
  refine ⟨b', h, j, ?_⟩
  have hfun : Q = T ⋙ Pseudofunctor.CoGrothendieck.forget P := (totalStackComparison_over P).symm
  have hmap : Q.map j.hom =
      eqToHom (Functor.congr_obj hfun b') ≫
        (T ⋙ Pseudofunctor.CoGrothendieck.forget P).map j.hom ≫
        eqToHom (Functor.congr_obj hfun b).symm :=
    Functor.congr_hom hfun j.hom
  have hTj : T.map j.hom = f := Functor.map_preimage T f
  have hmid : (T ⋙ Pseudofunctor.CoGrothendieck.forget P).map j.hom =
      (Pseudofunctor.CoGrothendieck.forget P).map f :=
    congrArg (Pseudofunctor.CoGrothendieck.forget P).map hTj
  have hcancel : ∀ {x y : X.CoGrothendieck} (p r : x = x) (q : y = y) (u : x ⟶ y),
      eqToHom p ≫ u ≫ eqToHom q = eqToHom r ≫ u := by
    intro x y p r q u
    simp
  calc
    Q.map j.hom
      = eqToHom (Functor.congr_obj hfun b') ≫
          (T ⋙ Pseudofunctor.CoGrothendieck.forget P).map j.hom ≫
          eqToHom (Functor.congr_obj hfun b).symm := hmap
    _ = eqToHom (Functor.congr_obj hfun b') ≫
          (Pseudofunctor.CoGrothendieck.forget P).map f ≫
          eqToHom (Functor.congr_obj hfun b).symm := by rw [hmid]
    _ = eqToHom h ≫ e.hom :=
        hcancel (Functor.congr_obj hfun b') h (Functor.congr_obj hfun b).symm e.hom

end HodgeAtoms.Stack
