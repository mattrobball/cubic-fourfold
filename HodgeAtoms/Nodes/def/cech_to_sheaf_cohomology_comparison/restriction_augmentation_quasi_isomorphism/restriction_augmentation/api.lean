module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.restriction_augmentation
import all HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.restriction_augmentation_quasi_isomorphism.restriction_augmentation

public section

open CategoryTheory Category Limits Opposite TopologicalSpace

universe u v w

namespace HodgeAtoms

/-- The degree-`q` component of `restrictionAugmentation` is the product lift of the
restrictions to the onefold intersections `∏ᶜ fun j : Fin 1 => U (t j)`, followed by the
`(0, q)` summand inclusion into the total complex of the flipped Čech-resolution
bicomplex. -/
theorem restrictionAugmentation_f (X : TopCat.{u}) (A : Type v)
    (U : A → TopologicalSpace.Opens X)
    (I : CochainComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{max v w}) ℕ) (q : ℕ) :
    letI : TotalComplexShape (ComplexShape.up ℕ) (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) := {
      π := fun ⟨p, q⟩ => p + q
      ε₁ := fun _ => 1
      ε₂ := fun ⟨p, _⟩ => (-1 : ℤˣ) ^ p
      rel₁ := by
        intro p p' h q
        change p + 1 = p' at h
        change p + q + 1 = p' + q
        omega
      rel₂ := by
        intro p q q' h
        change q + 1 = q' at h
        change p + q + 1 = p + q'
        omega
      ε₂_ε₁ h₁ _ := by
        dsimp [ComplexShape.up] at h₁
        subst_vars
        simp [pow_succ] }
    let P := CategoryTheory.sheafToPresheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{max v w}
    letI : (P ⋙ CategoryTheory.cechComplexFunctor U).PreservesZeroMorphisms := {
      map_zero F G := by
        change (CategoryTheory.cechComplexFunctor U).map
          (P.map (0 : F ⟶ G)) = 0
        apply HomologicalComplex.hom_ext
        intro n
        apply Limits.Pi.hom_ext
        intro t
        simp only [CategoryTheory.cechComplexFunctor,
          CategoryTheory.Limits.FormalCoproduct.cochainComplexFunctor]
        change (Limits.Pi.map (fun i => (0 : _ ⟶ _)) ≫ Limits.Pi.π _ t) = _
        rw [Limits.Pi.map_π]
        simp
        exact zero_comp.symm }
    let K₀ : HomologicalComplex₂ AddCommGrpCat.{max v w} (ComplexShape.up ℕ)
        (ComplexShape.up ℕ) :=
      ((P ⋙ CategoryTheory.cechComplexFunctor U).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj I
    (restrictionAugmentation X A U I).f q =
      ((Limits.Pi.lift fun t : Fin 1 → A =>
        (P.obj (I.X q)).map
          (homOfLE (show (∏ᶜ fun j : Fin 1 => U (t j)) ≤ ⊤ from le_top)).op :
        (P.obj (I.X q)).obj (op ⊤) ⟶ (K₀.flip.X 0).X q) ≫
        (K₀.flip).ιTotal (ComplexShape.up ℕ) 0 q q (by
          change 0 + q = q
          exact Nat.zero_add q)) := by
  rfl

end HodgeAtoms
