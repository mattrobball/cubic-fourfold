module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.Topology.KrullDimension

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A finite function-field extension preserves transcendence degree over the base field.
For integral schemes locally of finite type over the field, this gives equality of
their topological Krull dimensions. -/
@[blueprint "dominant_dimension_eq_of_finite_function_field"]
theorem topologicalKrullDim_eq_of_dominant_finite_functionField
    {K : Type u} [Field K] {A B : Scheme.{u}} [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (sA : A ⟶ Spec (CommRingCat.of K)) (sB : B ⟶ Spec (CommRingCat.of K))
    (hsA : LocallyOfFiniteType sA) (hsB : LocallyOfFiniteType sB)
    (g : A ⟶ B) (hgdom : IsDominant g) (hg : g ≫ sB = sA)
    (hfin : letI : Algebra B.functionField A.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
      FiniteDimensional B.functionField A.functionField) :
    topologicalKrullDim A = topologicalKrullDim B := by
  letI : A.Over (Spec (CommRingCat.of K)) := ⟨sA⟩
  letI : B.Over (Spec (CommRingCat.of K)) := ⟨sB⟩
  haveI : g.IsOver (Spec (CommRingCat.of K)) := ⟨hg⟩
  haveI : IsDominant g := hgdom
  haveI : LocallyOfFiniteType (A ↘ Spec (CommRingCat.of K)) := hsA
  haveI : LocallyOfFiniteType (B ↘ Spec (CommRingCat.of K)) := hsB
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K (X := A),
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K (X := B)]
  congr 1
  letI : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  have hfin' : FiniteDimensional B.functionField A.functionField := hfin
  haveI : IsScalarTower K B.functionField A.functionField :=
    IsScalarTower.of_algebraMap_eq (fun r => (g.functionFieldMap_algebraMap K r).symm)
  have h0 : Algebra.trdeg B.functionField A.functionField = 0 :=
    trdeg_eq_zero_iff.mpr inferInstance
  have htr := lift_trdeg_add_eq K B.functionField A.functionField
  rw [h0] at htr
  simp at htr
  exact congrArg Cardinal.toNat htr.symm

end HodgeAtoms.Stack
