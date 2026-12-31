module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public section
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms

/-- The three maps arise together from a zigzag of homotopy commutative
squares, with each backwards step invertible in the derived category. -/
inductive CoherentConeMap {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B] :
    {K L X Y : CochainComplex B ℤ} → (f : K ⟶ L) → (d : X ⟶ Y) →
    (Q.obj K ⟶ Q.obj X) → (Q.obj L ⟶ Q.obj Y) →
    (Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d)) → Prop where
  | ofHomotopy {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
      {a : K ⟶ X} {b : L ⟶ Y} (H : Homotopy (f ≫ b) (a ≫ d)) :
      CoherentConeMap f d (Q.map a) (Q.map b) (Q.map (mappingCone.mapOfHomotopy H))
  | comp {K L X Y U V : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y} {g : U ⟶ V}
      {a b c e i j} (h : CoherentConeMap f d a b c) (k : CoherentConeMap d g e i j) :
      CoherentConeMap f g (a ≫ e) (b ≫ i) (c ≫ j)
  | inv {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y} {a b c}
      (h : CoherentConeMap f d a b c) [IsIso a] [IsIso b] [IsIso c] :
      CoherentConeMap d f (CategoryTheory.inv a) (CategoryTheory.inv b) (CategoryTheory.inv c)

end HodgeAtoms
