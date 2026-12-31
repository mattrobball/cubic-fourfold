module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Maps to homology in degree one given by cycles

A map from an object to the term in degree one of a complex which is killed by the differential
gives a map to the homology in degree one, of the complex and of its image in the derived category.
-/

public section

set_option autoImplicit false

universe v u w

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The map to the homology in degree one given by a map to the cycles in degree one. -/
noncomputable def cycleClass (K : CochainComplex A ℤ) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) : T ⟶ K.homology 1 :=
  K.liftCycles x 2 (by simp) hx ≫ K.homologyπ 1

/-- The map to homology given by a cycle is its lift to the cycles followed by the projection. -/
theorem cycleClass_eq (K : CochainComplex A ℤ) {T : A} (x : T ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) :
    cycleClass K x hx = K.liftCycles x 2 (by simp) hx ≫ K.homologyπ 1 := by
  rfl

/-- Equal cycles give equal maps to homology. -/
theorem cycleClass_congr (K : CochainComplex A ℤ) {T : A} {x y : T ⟶ K.X 1} (h : x = y)
    (hx : x ≫ K.d 1 2 = 0) : cycleClass K x hx = cycleClass K y (h ▸ hx) := by
  subst h
  rfl

/-- Maps of complexes act on the maps to homology given by cycles. -/
theorem cycleClass_map {K L : CochainComplex A ℤ} (f : K ⟶ L) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    cycleClass K x hx ≫ HomologicalComplex.homologyMap f 1 =
      cycleClass L (x ≫ f.f 1) (by rw [Category.assoc, f.comm, ← Category.assoc, hx, zero_comp]) := by
  rw [cycleClass_eq, cycleClass_eq, Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap]

/-- The map to homology given by a cycle, preceded by a map. -/
theorem comp_cycleClass (K : CochainComplex A ℤ) {T T' : A} (t : T' ⟶ T) (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    t ≫ cycleClass K x hx = cycleClass K (t ≫ x) (by rw [Category.assoc, hx, comp_zero]) := by
  rw [cycleClass_eq, cycleClass_eq, ← Category.assoc, HomologicalComplex.comp_liftCycles]

variable [HasDerivedCategory.{w} A]

/-- The map to the homology in degree one of the image of a complex in the derived category given
by a map to the cycles in degree one. -/
noncomputable def derivedCycleClass (K : CochainComplex A ℤ) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    T ⟶ (DerivedCategory.homologyFunctor A 1).obj (DerivedCategory.Q.obj K) :=
  cycleClass K x hx ≫ (DerivedCategory.homologyFunctorFactors A 1).inv.app K

/-- The map to homology in the derived category given by a cycle is the one to the homology of the
complex followed by the comparison. -/
theorem derivedCycleClass_eq (K : CochainComplex A ℤ) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    derivedCycleClass K x hx =
      cycleClass K x hx ≫ (DerivedCategory.homologyFunctorFactors A 1).inv.app K := by
  rfl

/-- Maps of complexes act on the maps to homology in the derived category given by cycles. -/
theorem derivedCycleClass_map {K L : CochainComplex A ℤ} (f : K ⟶ L) {T : A} (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) {y : T ⟶ L.X 1} (hy : y ≫ L.d 1 2 = 0) (h : x ≫ f.f 1 = y) :
    derivedCycleClass K x hx ≫
        (DerivedCategory.homologyFunctor A 1).map (DerivedCategory.Q.map f) =
      derivedCycleClass L y hy := by
  subst h
  rw [derivedCycleClass_eq, derivedCycleClass_eq, ← cycleClass_map f x hx, Category.assoc,
    Category.assoc]
  exact congrArg (cycleClass K x hx ≫ ·)
    ((DerivedCategory.homologyFunctorFactors A 1).inv.naturality f).symm

/-- The map to homology in the derived category given by a cycle, preceded by a map. -/
theorem comp_derivedCycleClass (K : CochainComplex A ℤ) {T T' : A} (t : T' ⟶ T) (x : T ⟶ K.X 1)
    (hx : x ≫ K.d 1 2 = 0) :
    t ≫ derivedCycleClass K x hx =
      derivedCycleClass K (t ≫ x) (by rw [Category.assoc, hx, comp_zero]) := by
  rw [derivedCycleClass_eq, derivedCycleClass_eq, ← Category.assoc, comp_cycleClass]

end HodgeAtoms
