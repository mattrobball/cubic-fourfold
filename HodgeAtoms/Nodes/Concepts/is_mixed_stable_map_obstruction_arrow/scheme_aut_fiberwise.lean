module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u



set_option backward.isDefEq.respectTransparency false
theorem isFiberwiseEquiv_schemeStackMap_of_iso {Y : Scheme.{u}} (α : Y ≅ Y) :
    (schemeStackMap α.hom).IsFiberwiseEquiv := by
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
  let F := ((schemeStackMap α.hom).app ⟨op T⟩).toFunctor
  let G := ((schemeStackMap α.inv).app ⟨op T⟩).toFunctor
  have hFG : F ⋙ G ≅ 𝟭 _ := NatIso.ofComponents
    (fun x => eqToIso (by
      rcases x with ⟨⟨f⟩⟩
      change ((schemeStackMap α.inv).app ⟨op T⟩).toFunctor.obj
        (((schemeStackMap α.hom).app ⟨op T⟩).toFunctor.obj ⟨⟨f⟩⟩) = ⟨⟨f⟩⟩
      rw [schemeStackMap_def, schemeStackMap_def]
      apply ULift.ext; apply Discrete.ext
      change (f ≫ α.hom) ≫ α.inv = f
      rw [Category.assoc, α.hom_inv_id, Category.comp_id]))
    (fun {x y} _ =>
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (T := T) (F := yoneda.obj Y) _ _).elim _ _)
  have hGF : G ⋙ F ≅ 𝟭 _ := NatIso.ofComponents
    (fun x => eqToIso (by
      rcases x with ⟨⟨f⟩⟩
      change ((schemeStackMap α.hom).app ⟨op T⟩).toFunctor.obj
        (((schemeStackMap α.inv).app ⟨op T⟩).toFunctor.obj ⟨⟨f⟩⟩) = ⟨⟨f⟩⟩
      rw [schemeStackMap_def, schemeStackMap_def]
      apply ULift.ext; apply Discrete.ext
      change (f ≫ α.inv) ≫ α.hom = f
      rw [Category.assoc, α.inv_hom_id, Category.comp_id]))
    (fun {x y} _ =>
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (T := T) (F := yoneda.obj Y) _ _).elim _ _)
  exact CategoryTheory.Functor.IsEquivalence.mk' G hFG.symm hGF


end HodgeAtoms.Stack
