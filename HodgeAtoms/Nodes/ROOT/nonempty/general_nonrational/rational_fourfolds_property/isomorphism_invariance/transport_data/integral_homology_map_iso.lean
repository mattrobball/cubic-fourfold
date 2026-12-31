module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api

noncomputable section

public section

open CategoryTheory
open AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

namespace IntegralKronecker

/-- L1 (functoriality): the integral homology pushforward along a composite of continuous maps
is the composite of the two pushforwards. -/
theorem integralHomologyMap_comp {X Z W : TopCat} (f : X ⟶ Z) (g : Z ⟶ W) :
    integralHomologyMap 2 (f ≫ g) =
      (integralHomologyMap 2 g).comp (integralHomologyMap 2 f) := by
  rw [integralHomologyMap_def, integralHomologyMap_def, integralHomologyMap_def]
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- The integral homology pushforward along an identity is the identity. -/
theorem integralHomologyMap_id (X : TopCat) :
    integralHomologyMap 2 (𝟙 X) = AddMonoidHom.id _ := by
  rw [integralHomologyMap_def, CategoryTheory.Functor.map_id]
  rfl

/-- L2: the integral homology pushforward along an isomorphism of topological spaces is bijective. -/
theorem integralHomologyMap_bijective_of_isIso {X Y : TopCat} (f : X ≅ Y) :
    Function.Bijective (integralHomologyMap 2 f.hom) := by
  haveI : IsIso f.hom := f.isIso_hom
  haveI hIso : IsIso
      (((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat 2).obj
        (AddCommGrpCat.of ℤ)).map f.hom) :=
    CategoryTheory.Functor.map_isIso _ f.hom
  rw [integralHomologyMap_def]
  exact ConcreteCategory.bijective_of_isIso _

/-- L2: the inverse pushforward of an isomorphism is the composite inverse. -/
theorem integralHomologyMap_hom_inv_apply {X Y : TopCat} (f : X ≅ Y)
    (z : IntegralSingularHomology 2 Y) :
    integralHomologyMap 2 f.hom (integralHomologyMap 2 f.inv z) = z := by
  rw [← AddMonoidHom.comp_apply, ← integralHomologyMap_comp, f.inv_hom_id,
    integralHomologyMap_id]
  rfl

/-- L2: the inverse pushforward of an isomorphism is the composite inverse. -/
theorem integralHomologyMap_inv_hom_apply {X Y : TopCat} (f : X ≅ Y)
    (z : IntegralSingularHomology 2 X) :
    integralHomologyMap 2 f.inv (integralHomologyMap 2 f.hom z) = z := by
  rw [← AddMonoidHom.comp_apply, ← integralHomologyMap_comp, f.hom_inv_id,
    integralHomologyMap_id]
  rfl

end IntegralKronecker

end HodgeAtoms
