module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.api

/-!
# The cokernel of the transported good truncation

The cokernel of the truncated arrow of a complex, formed with any zero morphisms, is the homology of
the complex in degree one, naturally in the complex.
-/

public section

set_option autoImplicit false

universe v u

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {A : Type u} [Category.{v} A] [hA : Abelian A]

/-- The zero morphisms of an abelian category. -/
local notation "z₀" => @Preadditive.preadditiveHasZeroMorphisms _ _ (Abelian.toPreadditive (C := A))

/-- For the truncated arrow of a complex in an abelian category, formed with a second structure of
zero morphisms, the cokernel is the homology of the complex in degree one. -/
noncomputable def transportedCokernelIso [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    (K : @CochainComplex A _ z₀ ℤ _ _) :
    cokernel ((transportedGoodTruncationArrow (A := A) z₀).obj K).hom ≅
      @HomologicalComplex.homology A _ z₀ _ _ K 1
        (@CategoryWithHomology.hasHomology A _ z₀ _ _) := by
  obtain rfl : z' = z₀ := Subsingleton.elim _ _
  exact @asIso _ _ _ _ (goodTruncationCokernelToHomology K)
    (goodTruncationCokernelToHomology_isIso K)

/-- The identification of the cokernel of the truncated arrow with the homology in degree one is
natural for maps of complexes. -/
theorem transportedCokernelIso_naturality [z' : HasZeroMorphisms A] [HasKernels A] [HasCokernels A]
    {K L : @CochainComplex A _ z₀ ℤ _ _} (f : K ⟶ L) :
    cokernel.map ((transportedGoodTruncationArrow (A := A) z₀).obj K).hom
        ((transportedGoodTruncationArrow (A := A) z₀).obj L).hom
        ((transportedGoodTruncationArrow (A := A) z₀).map f).left
        ((transportedGoodTruncationArrow (A := A) z₀).map f).right
        ((transportedGoodTruncationArrow (A := A) z₀).map f).w ≫ (transportedCokernelIso L).hom =
      (transportedCokernelIso K).hom ≫ @HomologicalComplex.homologyMap A _ z₀ _ _ K L f 1
        (@CategoryWithHomology.hasHomology A _ z₀ _ _)
        (@CategoryWithHomology.hasHomology A _ z₀ _ _) := by
  obtain rfl : z' = z₀ := Subsingleton.elim _ _
  exact goodTruncationCokernelToHomology_naturality f

/-- The projection to the cokernel of the truncated arrow followed by the identification with the
homology in degree one sends a cycle to its class. -/
theorem cokernel_π_transportedCokernelIso (K : CochainComplex A ℤ) :
    cokernel.π ((goodTruncationArrow A).obj K).hom ≫ (transportedCokernelIso K).hom =
      K.liftCycles (kernel.ι (K.d 1 2)) 2 (by simp) (kernel.condition (K.d 1 2)) ≫
        K.homologyπ 1 :=
  cokernel_π_goodTruncationCokernelToHomology K

end HodgeAtoms.Stack
