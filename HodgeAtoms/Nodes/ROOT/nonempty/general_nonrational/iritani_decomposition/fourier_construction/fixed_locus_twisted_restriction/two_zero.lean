module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_two
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))

/-- An absent weight has a two-term presentation with both dual bundles zero. -/
theorem bigJFixed_two_zero (D : StackInGroupoids.{0}) :
    ∃ K : CochainComplex (DifferentialStackModules D) ℤ,
      Two[K,stackFiniteLocallyFree_zero D,stackFiniteLocallyFree_zero D] ∧
      IsZero (DerivedCategory.Q.obj K) := by
  let K : Fin 0 → CochainComplex (DifferentialStackModules D) ℤ := Fin.elim0
  let B : Fin 0 → StackFiniteLocallyFreeModule D := Fin.elim0
  obtain ⟨C,h,⟨e⟩⟩ := bigJFixed_sum_two K B B (fun j => Fin.elim0 j)
  rw [List.ofFn_zero, List.foldr_nil] at h
  exact ⟨C,h,(TauCeti.isZero_biproduct_of_isEmpty _).of_iso e⟩

end HodgeAtoms.Stack
