module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.SmallObject.Basic
public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution

@[expose] public section

universe u

open CategoryTheory MorphismProperty

/-- A small class of monomorphic quasi-isomorphisms of complexes of sheaves of modules
has the same right lifting property as every monomorphic quasi-isomorphism, and permits
Quillen's small object argument. -/
@[blueprint "sheafMod_monoQuasiIso_smallObject"]
theorem sheafMod_monoQuasiIso_smallObject
    (C : Type u) [SmallCategory C] (J : GrothendieckTopology C)
    (R : Sheaf J RingCat.{u}) :
    ∃ I : MorphismProperty (CochainComplex (SheafOfModules R) ℤ),
      I ≤ monomorphisms (CochainComplex (SheafOfModules R) ℤ) ⊓
          HomologicalComplex.quasiIso (SheafOfModules R) (ComplexShape.up ℤ) ∧
      I.rlp = (monomorphisms (CochainComplex (SheafOfModules R) ℤ) ⊓
          HomologicalComplex.quasiIso (SheafOfModules R) (ComplexShape.up ℤ)).rlp ∧
      HasSmallObjectArgument.{u} I := by
  obtain ⟨I, hsoa, hle, hrlp⟩ :=
    CochainComplex.exists_hasSmallObjectArgument_le_monomorphisms_inf_quasiIso_and_rlp_eq.{u}
      (C := SheafOfModules R)
  exact ⟨I, hle, hrlp, hsoa⟩

end
