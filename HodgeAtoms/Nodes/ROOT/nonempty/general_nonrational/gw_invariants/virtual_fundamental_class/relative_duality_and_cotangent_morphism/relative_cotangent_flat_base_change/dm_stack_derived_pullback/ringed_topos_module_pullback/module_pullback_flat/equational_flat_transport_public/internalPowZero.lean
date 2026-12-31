module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow

/-!
# Finite powers in cartesian categories and their transport along a monoidal functor

Used to carry the equational criterion for flatness along the inverse image of a geometric
morphism: every operation below is built from finite products, so a finite-limit-preserving
functor carries it to the same operation on the image.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory BraidedCategory Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

section MonoidalUnitExt

variable {𝒞 : Type u₁} [Category.{v₁, u₁} 𝒞] [MonoidalCategory 𝒞]
  {𝒟 : Type u₂} [Category.{v₂, u₂} 𝒟] [SemiCartesianMonoidalCategory 𝒟]


end MonoidalUnitExt

variable {𝒞 : Type u₁} [Category.{v₁, u₁} 𝒞] [CartesianMonoidalCategory 𝒞]
  {𝒟 : Type u₂} [Category.{v₂, u₂} 𝒟] [CartesianMonoidalCategory 𝒟]

/-- Componentwise zero morphism into an iterated cartesian power. -/
noncomputable def internalPowZero (A : 𝒞) (z : 𝟙_ 𝒞 ⟶ A) (n : ℕ) :
    𝟙_ 𝒞 ⟶ TauCeti.tensorPow A n :=
  (TauCeti.tensorPowUnitIso n).inv ≫ TauCeti.tensorPowMap z n

/-- Componentwise binary operation on an iterated cartesian power. -/
noncomputable def internalPowAdd (A : 𝒞) (add : A ⊗ A ⟶ A) (n : ℕ) :
    TauCeti.tensorPow A n ⊗ TauCeti.tensorPow A n ⟶ TauCeti.tensorPow A n :=
  letI : BraidedCategory 𝒞 := .ofCartesianMonoidalCategory
  (TauCeti.tensorPowTensorIso A A n).inv ≫ TauCeti.tensorPowMap add n

/-- Componentwise application of a binary morphism across the left cartesian power. -/
noncomputable def internalMapPowLeft {A B C : 𝒞} (g : A ⊗ B ⟶ C) :
    (n : ℕ) → (TauCeti.tensorPow A n ⊗ B ⟶ TauCeti.tensorPow C n)
  | 0 => toUnit _
  | n + 1 => lift
      (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ g)
      (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ internalMapPowLeft g n)

/-- Componentwise scalar action on an iterated cartesian power. -/
noncomputable def internalPowAct (R A : 𝒞) (act : R ⊗ A ⟶ A) (n : ℕ) :
    R ⊗ TauCeti.tensorPow A n ⟶ TauCeti.tensorPow A n :=
  letI : BraidedCategory 𝒞 := .ofCartesianMonoidalCategory
  (β_ R (TauCeti.tensorPow A n)).hom ≫ internalMapPowLeft ((β_ A R).hom ≫ act) n

/-- Internal `n`-fold dot product in a cartesian monoidal category. -/
noncomputable def internalDot {A B C : 𝒞} (z : 𝟙_ 𝒞 ⟶ C) (add : C ⊗ C ⟶ C) (mul : A ⊗ B ⟶ C) :
    (n : ℕ) → (TauCeti.tensorPow A n ⊗ TauCeti.tensorPow B n ⟶ C)
  | 0 => toUnit _ ≫ z
  | n + 1 => lift
      (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ mul)
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ internalDot z add mul n) ≫ add

















end CategoryTheory.Sheaf
