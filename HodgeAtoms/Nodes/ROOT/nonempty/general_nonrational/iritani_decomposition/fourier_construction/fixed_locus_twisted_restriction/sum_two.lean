module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_sum_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_support
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sum_dual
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

local notation "Tot[" B "]" => (List.ofFn B).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

/-- The finite sum of two-term presentations realizes the derived sum
with both dual bundles given by the ordered sums, including for no terms. -/
theorem bigJFixed_sum_two {D : StackInGroupoids.{0}} {n : ℕ}
    (K : Fin n → CochainComplex (DifferentialStackModules D) ℤ)
    (B₁ B₀ : Fin n → StackFiniteLocallyFreeModule D)
    (h : ∀ j, Two[K j,B₁ j,B₀ j]) :
    ∃ C : CochainComplex (DifferentialStackModules D) ℤ, Two[C,Tot[B₁],Tot[B₀]] ∧
      Nonempty (DerivedCategory.Q.obj C ≅ ⨁ fun j => DerivedCategory.Q.obj (K j)) := by
  obtain ⟨C,hl,hr,ev,q⟩ := bigJFixed_sum_support K (fun j => (h j).1) (fun j => (h j).2.1)
  have term (i : ℤ) (B : Fin n → StackFiniteLocallyFreeModule D)
      (hf : ∀ j, FLF[(K j).X i]) (he : ∀ j, Nonempty (EtaleOf (B j) ≅ ((K j).X i).dual)) :
      FLF[C.X i] ∧ Nonempty (EtaleOf (Tot[B]) ≅ (C.X i).dual) := by
    obtain ⟨f,⟨e⟩⟩ := bigJFixed_sum_dual (fun j => (K j).X i) B hf he
    obtain ⟨v⟩ := ev i
    exact ⟨(SheafOfModules.isFiniteLocallyFree.{1,1,1} (ringCatSheaf (structureSheafCommRing D.toSchPseudofunctor))).prop_of_iso v.symm f,
      ⟨e ≪≫ SheafOfModules.dualIso.{1} (R := structureSheafCommRing D.toSchPseudofunctor) v.symm⟩⟩
  obtain ⟨f₁,e₁⟩ := term (-1) B₁ (fun j => (h j).2.2.1) (fun j => (h j).2.2.2.2.1)
  obtain ⟨f₀,e₀⟩ := term 0 B₀ (fun j => (h j).2.2.2.1) (fun j => (h j).2.2.2.2.2)
  exact ⟨C, ⟨hl,hr,f₁,f₀,e₁,e₀⟩, q⟩

end HodgeAtoms.Stack
