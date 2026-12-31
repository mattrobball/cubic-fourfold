module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Double
import StacksFrontier.Homology.DoubleMappingCone

public section
open CategoryTheory CategoryTheory.Pretriangulated
namespace HodgeAtoms

/-- Rotating the cone triangle of a map of modules in degree zero gives the
distinguished triangle of the double complex in degrees minus one and zero. -/
theorem twoTermDouble_triangle {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {A B : C} (f : A ⟶ B) :
    let F := DerivedCategory.singleFunctor C 0
    let K := DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
      (i₀ := -1) (i₁ := 0) f (by decide))
    ∃ (u : F.obj B ⟶ K) (v : K ⟶ (F.obj A)⟦(1 : ℤ)⟧)
      (d : (F.obj A)⟦(1 : ℤ)⟧ ⟶ (F.obj B)⟦(1 : ℤ)⟧),
      Triangle.mk u v d ∈ distTriang _ := by
  intro F K
  let g := Stacks.HomologicalComplex.singleMap f
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle g)
  let a : F.obj A ≅ T.obj₁ := (DerivedCategory.singleFunctorIsoCompQ C 0).app A
  let b : F.obj B ≅ T.obj₂ := (DerivedCategory.singleFunctorIsoCompQ C 0).app B
  let c : K ≅ T.obj₃ := DerivedCategory.Q.mapIso (Stacks.HomologicalComplex.singleConeDoubleIso f)
  let U := Triangle.mk (a.hom ≫ T.mor₁ ≫ b.inv) (b.hom ≫ T.mor₂ ≫ c.inv)
    (c.hom ≫ T.mor₃ ≫ a.inv⟦(1 : ℤ)⟧')
  have hU : U ∈ distTriang _ := by
    refine isomorphic_distinguished T (DerivedCategory.mappingCone_triangle_distinguished g) U
      (Triangle.isoMk _ _ a b c ?_ ?_ ?_)
    · simp [U]
    · simp [U]
    · simp [U]
  exact ⟨U.rotate.mor₁, U.rotate.mor₂, U.rotate.mor₃, rot_of_distTriang U hU⟩

end HodgeAtoms
