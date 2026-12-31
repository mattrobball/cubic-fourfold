module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Homology.CochainComplex.AlternatingDifferential
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.CochainComplexOpposite

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- Internal sheaf Hom from a cochain complex into the unit sheaf in degree zero. The
opposite cochain equivalence reverses degrees, and the sign is the Hom differential
`(-1)^(i+1)` in degree `i`. -/
@[blueprint "sheaf_cochain_dual"]
def sheafCochainDual {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{u}) :
    (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)ᵒᵖ ⥤
      CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let dualHom : Aᵒᵖ ⥤ A := (MonoidalClosed.internalHom.flip).obj (𝟙_ A)
  letI : dualHom.PreservesZeroMorphisms :=
    { map_zero := fun X Y => by
        change (MonoidalClosed.pre (0 : Y.unop ⟶ X.unop)).app (𝟙_ A) = 0
        apply MonoidalClosed.uncurry_injective
        simp [MonoidalClosed.pre] }
  exact (CochainComplex.opEquivalence A).functor ⋙
    dualHom.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      (CochainComplex.scaleDifferentialFunctor A fun i ↦ (i + 1).negOnePow)

end HodgeAtoms
