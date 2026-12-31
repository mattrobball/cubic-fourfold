module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Double

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Place an arrow and a commutative square in two consecutive cochain degrees. -/
@[blueprint "cochain_double_functor"]
def cochainDoubleFunctor (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
    (n : ℤ) : Arrow C ⥤ CochainComplex C ℤ where
  obj f := HomologicalComplex.double f.hom (c := ComplexShape.up ℤ)
    (i₀ := n) (i₁ := n + 1) rfl
  map {f g} s :=
    let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    let hn : n ≠ n + 1 := by omega
    mkHomFromDouble h hn
      (s.left ≫ (doubleXIso₀ g.hom h).inv)
      (s.right ≫ (doubleXIso₁ g.hom h hn).inv)
      (by simp [double_d g.hom h hn])
      (by
        intro j hj
        have hz : (double g.hom h).d (n + 1) j = 0 :=
          double_d_eq_zero₀ g.hom h (n + 1) j hn.symm
        rw [hz, comp_zero])
  map_id f := by
    apply from_double_hom_ext (i₀ := n) (i₁ := n + 1) <;> simp
  map_comp s t := by
    apply from_double_hom_ext (i₀ := n) (i₁ := n + 1) <;> simp

end HodgeAtoms
