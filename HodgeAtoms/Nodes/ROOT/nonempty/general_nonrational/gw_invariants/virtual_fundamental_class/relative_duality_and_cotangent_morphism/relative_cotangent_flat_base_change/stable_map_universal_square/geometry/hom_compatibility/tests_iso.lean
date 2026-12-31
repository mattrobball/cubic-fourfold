module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.ladder

/-! # Presheaves over a representable presheaf are determined by their points over the base -/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- Two morphisms of presheaves over `h_T` agree when they agree on all points over `T`. -/
theorem over_hom_ext_of_tests {C : Type*} [Category* C] {T : C} {R H : Over (yoneda.obj T)}
    {f g : R ⟶ H} (h : ∀ (V : Over T) (x : (Over.post (X := T) (yoneda : C ⥤ _)).obj V ⟶ R),
      x ≫ f = x ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro r
  have hr : yonedaEquiv.symm r ≫ R.hom = yoneda.map (show W.unop ⟶ T from R.hom.app W r) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
  have h1 := congrArg (fun m => m.left)
    (h (Over.mk (show W.unop ⟶ T from R.hom.app W r)) (Over.homMk (yonedaEquiv.symm r) hr))
  have h2 : yonedaEquiv.symm r ≫ f.left = yonedaEquiv.symm r ≫ g.left := h1
  have h3 := congrArg yonedaEquiv h2
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h3
  exact h3

/-- Two presheaves over `h_T` with naturally isomorphic sets of points over `T` are isomorphic
over `h_T`. -/
theorem nonempty_iso_of_tests {C : Type*} [Category* C] {T : C} {R H : Over (yoneda.obj T)}
    (i : (Over.post (X := T) (yoneda : C ⥤ _)).op ⋙ yoneda.obj R ≅
      (Over.post (X := T) (yoneda : C ⥤ _)).op ⋙ yoneda.obj H) : Nonempty (R ≅ H) := by
  obtain ⟨j, hj⟩ := exists_over_hom_of_tests R H i.hom
  obtain ⟨j', hj'⟩ := exists_over_hom_of_tests H R i.inv
  refine ⟨⟨j, j', over_hom_ext_of_tests fun V x => ?_, over_hom_ext_of_tests fun V x => ?_⟩⟩
  · refine (Category.assoc _ _ _).symm.trans ((hj' V _).trans ?_)
    refine (congrArg (i.inv.app (op V)) (hj V x)).trans ?_
    exact (Iso.hom_inv_id_apply (i.app (op V)) x).trans (Category.comp_id x).symm
  · refine (Category.assoc _ _ _).symm.trans ((hj V _).trans ?_)
    refine (congrArg (i.hom.app (op V)) (hj' V x)).trans ?_
    exact (Iso.inv_hom_id_apply (i.app (op V)) x).trans (Category.comp_id x).symm

end HodgeAtoms.Stack
