module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_spaces

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open MarkedCurveSections
theorem contact_shrink_inverse {n : ℕ} {T : Scheme.{0}} :
    let C := (markedCurveFamilies n).obj ⟨op T⟩
    let F : C ⥤ Family n T := ShrinkHoms.functor C
    ∀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) [IsIso (F.map f ≫ F.map g)],
      (familyHom (n := n) (T := T) (inv (F.map f ≫ F.map g))).left.hom =
      g.hom.iso.inv.1.left.hom ≫ f.hom.iso.inv.1.left.hom := by
  intro C F x y z f g h
  let i : z ⟶ x := ObjectProperty.homMk (CoreHom.mk (g.hom.iso.symm ≪≫ f.hom.iso.symm))
  have hi : (F.map f ≫ F.map g) ≫ F.map i = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_id]
    apply congrArg F.map
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    change (f.hom.iso.hom ≫ g.hom.iso.hom) ≫ g.hom.iso.inv ≫ f.hom.iso.inv = 𝟙 _
    simp
  rw [IsIso.inv_eq_of_hom_inv_id hi]
  change ((ShrinkHoms.inverse C).map (F.map i)).hom.iso.hom.1.left.hom = _
  rw [shrinkHoms_inverse_map_functor_map]
  rfl

end HodgeAtoms.Stack
