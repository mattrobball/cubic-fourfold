module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe u w

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- In universe `u`, on a small site `(C, J)` satisfying the three sheafification and
composition hypotheses, let `R` be a sheaf of commutative rings. For arbitrary
`ℤ`-indexed cochain complexes of sheaves of `R`-modules, the totalized sheaf braiding
with Koszul interchange is natural in each variable, satisfies both hexagon identities
for the native cochain associator, and has composite with the swapped braiding equal to
the identity. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.total_tensor_symmetry_axioms"]
theorem sheafTotalTensorSymmetry_axioms :
    (∀ (X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
      {Y Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (f : Y ⟶ Z),
      X ◁ f ≫ (β_ X Z).hom =
        (β_ X Y).hom ≫ f ▷ X) ∧
    (∀ {X Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
      (f : X ⟶ Y) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
      f ▷ Z ≫ (β_ Y Z).hom =
        (β_ X Z).hom ≫ Z ◁ f) ∧
    (∀ X Y Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
      (α_ X Y Z).hom ≫ (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
        ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom ≫
          (Y ◁ (β_ X Z).hom)) ∧
    (∀ X Y Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
      (α_ X Y Z).inv ≫ (β_ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
        (X ◁ (β_ Y Z).hom) ≫ (α_ X Z Y).inv ≫
          ((β_ X Z).hom ▷ Y)) ∧
    (∀ X Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
      (β_ X Y).hom ≫ (β_ Y X).hom =
        𝟙 (X ⊗ Y)) :=
  ⟨fun X _ _ f => BraidedCategory.braiding_naturality_right X f,
   fun f Z => BraidedCategory.braiding_naturality_left f Z,
   fun X Y Z => BraidedCategory.hexagon_forward X Y Z,
   fun X Y Z => BraidedCategory.hexagon_reverse X Y Z,
   fun X Y => SymmetricCategory.symmetry X Y⟩
