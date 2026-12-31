module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_point
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry Opposite
  CartesianMonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Any morphism between the fibres of the translation-quotient pseudofunctor at two maps
`x, y` to `V(F₁)` has the same composite with the structure map `π : V(F₁) ⟶ U` at its
source and target. -/
theorem vectorBundleTranslationQuotient_arrow_base {U : Scheme.{u}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁) {T : Scheme.{u}}
    (x y : T ⟶ ((vectorBundleTranslationAction d).2.X).left)
    (φ : ((vectorBundleTranslationQuotient d).X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
      (vectorBundleTranslationQuotientTrivialPoint d) ⟶
      ((vectorBundleTranslationQuotient d).X.toSchPseudofunctor.map y.op.toLoc).toFunctor.obj
      (vectorBundleTranslationQuotientTrivialPoint d)) :
    x ≫ ((vectorBundleTranslationAction d).2.X).hom =
      y ≫ ((vectorBundleTranslationAction d).2.X).hom := by
  rw [vectorBundleTranslationQuotient_fibreObject_eq d x,
    vectorBundleTranslationQuotient_fibreObject_eq d y] at φ
  have hg := SliceExtension.g_eq_of_hom φ
  have hg_mk : ∀ {W : Scheme.{u}} (k : W ⟶ U)
      (u : (quotientSlice ((vectorBundleTranslationAction d).1.X)
        ((vectorBundleTranslationAction d).2.X)).obj ⟨op (Over.mk k)⟩),
      SliceExtension.g (SliceExtension.mk k u) = k := by
    intro W k u
    have h : Over.mk k = Over.mk (SliceExtension.g (SliceExtension.mk k u)) :=
      SliceExtension.base_eq (SliceExtension.mk k u)
    injection h with h2
  simpa only [hg_mk] using hg

end HodgeAtoms.Stack
