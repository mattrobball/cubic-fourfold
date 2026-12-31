module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The point of `w` followed by `g` is `g` applied to the point of `w`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_chart_map_point"]
theorem glue_wellNighAffine_coarseSpaces_chartMapPoint
    {I : Type u} {W : I → StackInGroupoids.{u}}
    (U : I → Scheme.{u})
    (w : ∀ i, StackInGroupoids.Hom (W i) (schemeStack (U i)))
    (M' : AlgSpace.{u})
    (g : ∀ i, AlgSpace.ofScheme.obj (U i) ⟶ M') :
    ∀ (i : I) (T : Scheme.{u}) (z : (W i).toSchPseudofunctor.obj ⟨op T⟩),
      pt M'.obj ((((w i).vcomp (HodgeAtoms.Stack.ofPresheafHom (g i).hom)).app
          ⟨op T⟩).toFunctor.obj z) =
        (g i).hom.app (op T)
          (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z)) := by
  intro i T z
  have hpoint :
      pt M'.obj
          (((HodgeAtoms.Stack.ofPresheafHom (g i).hom).app ⟨op T⟩).toFunctor.obj
            (((w i).app ⟨op T⟩).toFunctor.obj z)) =
        (g i).hom.app (op T)
          (pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z)) := by
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (g i).hom (((w i).app ⟨op T⟩).toFunctor.obj z)
  change pt M'.obj
      (((w i).app ⟨op T⟩ ≫
          (HodgeAtoms.Stack.ofPresheafHom (g i).hom).app ⟨op T⟩).toFunctor.obj z) = _
  exact hpoint

end HodgeAtoms.Stack
