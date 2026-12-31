module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import StacksFrontier.Algebra.Homology.DoubleProjectionSign
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import StacksFrontier.Algebra.Homology.DoubleMappingConeNaturality
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.double_correction

public section

open CategoryTheory HomologicalComplex CategoryTheory.Pretriangulated
open Stacks.CochainComplex

namespace HodgeAtoms.Stack

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {A B M N : C}
local notation "hrel" => Stacks.ComplexShape.upIntRelNegOneZero

/-- A representative of the projection to the conormal term extends to
a representative of the full derived arrow with that exact negative component. -/
theorem regularSpecialization_strictComparison (δ : A ⟶ B) (d : M ⟶ N)
    (ψ : DerivedCategory.Q.obj (double δ hrel) ⟶ DerivedCategory.Q.obj (double d hrel))
    (u : A ⟶ M)
    (hu : ψ ≫ DerivedCategory.Q.map (doubleToSingleNegOne d (𝟙 M)) =
      DerivedCategory.Q.map (doubleToSingleNegOne δ u)) :
    ∃ (v : B ⟶ N) (h : u ≫ d = δ ≫ v),
      DerivedCategory.Q.map (doubleMap hrel (by decide) u v h) = ψ := by
  let S := DerivedCategory.singleFunctor C 0
  have hproj : doubleProjQ δ hrel ≫ (S.map u)⟦(1 : ℤ)⟧' = ψ ≫ doubleProjQ d hrel := by
    have hh := congrArg (· ≫ ((DerivedCategory.singleFunctors C).shiftIso
      (1 : ℤ) (-1) 0 (by decide)).inv.app M) hu
    rw [Category.assoc, Q_map_doubleToSingleNegOne_comp_shiftIso_inv,
      Q_map_doubleToSingleNegOne_comp_shiftIso_inv] at hh
    simpa [S] using hh.symm
  have hδ := doubleTriangleQ_distinguished δ hrel
  have hd := doubleTriangleQ_distinguished d hrel
  obtain ⟨b, hb, _⟩ := complete_distinguished_triangle_morphism₂ _ _ hδ hd (S.map u) ψ hproj
  obtain ⟨v, hv⟩ := S.map_surjective (show S.obj B ⟶ S.obj N from b)
  have h : u ≫ d = δ ≫ v := by
    apply S.map_injective
    rw [Functor.map_comp, Functor.map_comp, hv]
    exact hb.symm
  let F := doubleMap hrel (by decide) u v h
  have hz : (ψ - DerivedCategory.Q.map F) ≫ doubleProjQ d hrel = 0 := by
    rw [Preadditive.sub_comp, doubleProjQ_naturality δ d hrel (by decide) u v F
      (doubleMap_f₀ ..) (doubleMap_f₁ ..), hproj, sub_self]
  obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₃ _ hd _ hz
  obtain ⟨w, hw, hw'⟩ := regularSpecialization_doubleCorrection δ d k
  have hw0 : δ ≫ w = 0 := by simpa using hw.symm
  have hh : u ≫ d = δ ≫ (v + w) := by rw [Preadditive.comp_add, hw0, add_zero, h]
  refine ⟨v + w, hh, ?_⟩
  have he : doubleMap hrel (by decide) u (v + w) hh =
      F + doubleMap hrel (by decide) 0 w hw := by
    apply from_double_hom_ext <;> simp [F, add_f_apply, Preadditive.comp_add, Preadditive.add_comp]
  rw [he, Functor.map_add, hw']
  change ψ - DerivedCategory.Q.map F = k ≫ doubleInclQ d hrel at hk
  rw [← hk, add_sub_cancel]

end HodgeAtoms.Stack
