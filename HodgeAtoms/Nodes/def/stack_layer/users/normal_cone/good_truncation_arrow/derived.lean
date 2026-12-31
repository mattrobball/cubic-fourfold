module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.transported
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# The cokernel of the good truncation and homology in the derived category

The cokernel of the truncated arrow of a complex is the homology in degree one of the image of the
complex in the derived category, naturally in the complex.
-/

public section

set_option autoImplicit false

universe v u w

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A : Type u} [Category.{v} A] [hA : Abelian A] [HasDerivedCategory.{w} A]

/-- The zero morphisms of an abelian category. -/
local notation "z₀" => @Preadditive.preadditiveHasZeroMorphisms _ _ (Abelian.toPreadditive (C := A))

/-- Two commuting squares with a common side form a commuting rectangle. -/
private theorem comp_squares {E : Type*} [Category* E] {a b c a' b' c' : E} {m : a ⟶ a'}
    {n : b ⟶ b'} {k : c ⟶ c'} {i : a ⟶ b} {i' : a' ⟶ b'} {j : b ⟶ c} {j' : b' ⟶ c'}
    (h₁ : m ≫ i' = i ≫ n) (h₂ : n ≫ j' = j ≫ k) : m ≫ i' ≫ j' = (i ≫ j) ≫ k := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- The cokernel of the truncated arrow of a complex, formed with any zero morphisms, is the
homology in degree one of its image in the derived category. -/
noncomputable def truncationCokernelIso [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    (K : @CochainComplex A _ z₀ ℤ _ _) :
    cokernel ((transportedGoodTruncationArrow (A := A) z₀).obj K).hom ≅
      (DerivedCategory.homologyFunctor A 1).obj (DerivedCategory.Q.obj K) :=
  transportedCokernelIso K ≪≫ ((DerivedCategory.homologyFunctorFactors A 1).app K).symm

/-- The identification of the cokernel of the truncated arrow with the homology in degree one in
the derived category is natural for maps of complexes. -/
theorem truncationCokernelIso_naturality [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    {K L : @CochainComplex A _ z₀ ℤ _ _} (f : K ⟶ L) :
    cokernel.map ((transportedGoodTruncationArrow (A := A) z₀).obj K).hom
        ((transportedGoodTruncationArrow (A := A) z₀).obj L).hom
        ((transportedGoodTruncationArrow (A := A) z₀).map f).left
        ((transportedGoodTruncationArrow (A := A) z₀).map f).right
        ((transportedGoodTruncationArrow (A := A) z₀).map f).w ≫ (truncationCokernelIso L).hom =
      (truncationCokernelIso K).hom ≫
        (DerivedCategory.homologyFunctor A 1).map (DerivedCategory.Q.map f) :=
  comp_squares (transportedCokernelIso_naturality f)
    ((DerivedCategory.homologyFunctorFactors A 1).inv.naturality f)

/-- The projection to the cokernel of the truncated arrow followed by the identification with the
homology in degree one in the derived category sends a cycle to its class. -/
theorem cokernel_π_truncationCokernelIso (K : CochainComplex A ℤ) :
    cokernel.π ((goodTruncationArrow A).obj K).hom ≫ (truncationCokernelIso K).hom =
      derivedCycleClass K (kernel.ι (K.d 1 2)) (kernel.condition (K.d 1 2)) :=
  ((Category.assoc _ (transportedCokernelIso K).hom
    ((DerivedCategory.homologyFunctorFactors A 1).inv.app K)).symm.trans
      (congrArg (· ≫ (DerivedCategory.homologyFunctorFactors A 1).inv.app K)
        ((cokernel_π_transportedCokernelIso K).trans (cycleClass_eq K _ _).symm))).trans
    (derivedCycleClass_eq K _ _).symm

/-- For a complex `K` representing an object `P` of the derived category, the map from the cokernel
of the truncated arrow of `K`, formed with any zero morphisms, to the homology of `P` in degree
one. -/
noncomputable def truncationCokernelMap [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    (K : @CochainComplex A _ z₀ ℤ _ _) {P : DerivedCategory A}
    (m : DerivedCategory.Q.obj K ≅ P) :
    cokernel ((transportedGoodTruncationArrow (A := A) z₀).obj K).hom ⟶
      (DerivedCategory.homologyFunctor A 1).obj P :=
  (truncationCokernelIso K).hom ≫ (DerivedCategory.homologyFunctor A 1).map m.hom

/-- The map from the cokernel of the truncated arrow of a complex representing `P` is the
identification with the homology in degree one followed by that of the representation. -/
theorem truncationCokernelMap_eq [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    (K : @CochainComplex A _ z₀ ℤ _ _) {P : DerivedCategory A}
    (m : DerivedCategory.Q.obj K ≅ P) :
    truncationCokernelMap K m =
      (truncationCokernelIso K).hom ≫ (DerivedCategory.homologyFunctor A 1).map m.hom := by
  rfl

end HodgeAtoms.Stack
