module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Adjunction.Mates

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
namespace HodgeAtoms

/-- Tensor compatibility of a right-adjoint square transposes to the oplax tensor
square of its mate. Only the two specified objects are needed. -/
theorem tensorOfRightMateSquare
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] [MonoidalCategory D]
    {L : A ⥤ B} {R : B ⥤ A} {P : C ⥤ D} {S : D ⥤ C}
    (a : L ⊣ R) (b : P ⊣ S) [R.LaxMonoidal] [S.LaxMonoidal]
    {G : A ⥤ C} {H : B ⥤ D} [G.LaxMonoidal] [H.LaxMonoidal]
    (β : R ⋙ G ⟶ H ⋙ S) (X Y : A)
    (h : μ G (R.obj (L.obj X)) (R.obj (L.obj Y)) ≫
      G.map (μ R (L.obj X) (L.obj Y)) ≫ β.app (L.obj X ⊗ L.obj Y) =
      (β.app (L.obj X) ⊗ₘ β.app (L.obj Y)) ≫
        μ S (H.obj (L.obj X)) (H.obj (L.obj Y)) ≫ S.map (μ H (L.obj X) (L.obj Y))) :
    letI := a.leftAdjointOplaxMonoidal
    letI := b.leftAdjointOplaxMonoidal
    let t := (mateEquiv a b).symm β
    P.map (μ G X Y) ≫ t.app (X ⊗ Y) ≫ H.map (δ L X Y) =
      δ P (G.obj X) (G.obj Y) ≫ (t.app X ⊗ₘ t.app Y) ≫ μ H (L.obj X) (L.obj Y) := by
  let := a.leftAdjointOplaxMonoidal
  let := b.leftAdjointOplaxMonoidal
  let t := (mateEquiv a b).symm β
  have ht (Z : A) : b.homEquiv _ _ (t.app Z) = G.map (a.unit.app Z) ≫ β.app (L.obj Z) := by
    rw [Adjunction.homEquiv_unit]
    exact (unit_mateEquiv_symm a b β Z).symm
  have hd : a.unit.app (X ⊗ Y) ≫ R.map (δ L X Y) =
      (a.unit.app X ⊗ₘ a.unit.app Y) ≫ μ R (L.obj X) (L.obj Y) := by
    rw [← a.homEquiv_unit _ _ (δ L X Y), a.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply]
  have hn := β.naturality (δ L X Y)
  simp only [Functor.comp_map] at hn
  apply (b.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, ht,
    Adjunction.homEquiv_naturality_right, b.leftAdjointOplaxMonoidal_δ,
    Equiv.apply_symm_apply]
  simp only [Category.assoc, Functor.map_comp]
  rw [← hn, ← G.map_comp_assoc, hd, G.map_comp, Category.assoc, ← μ_natural_assoc]
  simp only [Functor.comp_obj]
  erw [h, ← μ_natural_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  have ht' (Z : A) : b.unit.app (G.obj Z) ≫ S.map (t.app Z) =
      G.map (a.unit.app Z) ≫ β.app (L.obj Z) := (unit_mateEquiv_symm a b β Z).symm
  erw [ht', ht']

end HodgeAtoms
