module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_dual
public import Mathlib.Data.Fin.Rev
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Sheaf MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack


attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Mod[" X "]" => DifferentialStackModules X

local notation "Vec[" X "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

open TauCeti.SheafOfModules
set_option quotPrecheck false in
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)


open scoped ZeroObject

/-- The selected smoothing terms have forward order, dual line weights, and
amplitude concentrated in degree minus one. -/
theorem bigJFixed_series_smoothing {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    {n : ℕ} (C B : Fin n → StackFiniteLocallyFreeModule Q)
    (hc : ∀ j x t, ((C j).pullback x).rank t = 1)
    (hb : ∀ j x t, ((B j).pullback x).rank t = 1)
    (κ : Fin n → Fin 1 →₀ ℤ) (i : Fin 1 →₀ ℤ) :
    let S := fun j => if i = κ j then stackFiniteLocallyFree_dual
      (stackFiniteLocallyFree_tensor (C j) (B j)) else stackFiniteLocallyFree_zero Q
    let P := fun j => if i = κ j then EtaleOf (C j) ⊗ EtaleOf (B j) else (0 : Mod[Q])
    let L := fun j => ((singleFunctor Mod[Q] 0).obj (P (Fin.revPerm j)))⟦(1 : ℤ)⟧
    (∀ j, Vec[Q] (P j)) ∧ (∀ j, Nonempty (EtaleOf (S j) ≅ (P j).dual)) ∧
      (∀ j, Nonempty (L (Fin.revPerm j) ≅ ((singleFunctor _ 0).obj (P j))⟦(1 : ℤ)⟧)) ∧
      ∀ A ∈ (List.ofFn L).reverse, ∃ M : Mod[Q], Vec[Q] M ∧
        Nonempty ((singleFunctor _ (-1)).obj M ≅ A) := by
  intro S P L
  have h (j : Fin n) := bigJFixed_smoothing_dual hQ (C j) (B j) (hc j) (hb j) (κ j) i
  refine ⟨fun j => (h j).1,fun j => (h j).2,?_,?_⟩
  · intro j
    simp only [L, Fin.revPerm_apply, Fin.rev_rev]
    exact ⟨Iso.refl _⟩
  · intro A hA
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hA)
    refine ⟨P (Fin.revPerm j),(h _).1,?_⟩
    exact ⟨(((DerivedCategory.singleFunctors Mod[Q]).shiftIso 1 (-1) 0 (by decide)).app _).symm⟩

end HodgeAtoms.Stack
