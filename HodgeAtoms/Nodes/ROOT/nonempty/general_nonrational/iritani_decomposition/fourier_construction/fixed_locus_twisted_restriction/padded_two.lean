module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_two
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.biproduct_last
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
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "SumB" => stackFiniteLocallyFree_biprod
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped ZeroObject
local notation "Idx" => (Fin 1 →₀ ℤ)

/-- Read a moving presentation on the new character lattice. Outside the
image the same complex presents the zero summand. -/
theorem bigJFixed_paddedTwo {D : StackInGroupoids.{0}}
    (s : Idx ↪ Idx) (hs : s 0 = 0)
    (B : ℤ → Idx → StackFiniteLocallyFreeModule D)
    (A : Idx → DerivedCategory (DifferentialStackModules D)) :
    let C := fun l => Function.extend s (B l) (fun _ => stackFiniteLocallyFree_zero _)
    (∃ K : Idx → CochainComplex (DifferentialStackModules D) ℤ,
      (∀ i ≠ 0, Two[K i,C (-1) i,C 0 i]) ∧
      (∀ i ≠ 0, Nonempty (A i ≅ DerivedCategory.Q.obj (K (s i)))) ∧
      (∀ i ∉ Set.range s, IsZero (DerivedCategory.Q.obj (K i)))) →
    ∀ i ≠ 0, ∃ L : CochainComplex (DifferentialStackModules D) ℤ,
      Two[L,C (-1) i,C 0 i] ∧
        Nonempty (DerivedCategory.Q.obj L ≅ Function.extend s A (fun _ => 0) i) := by
  rintro C ⟨K, hK, link, hz⟩ i hi
  refine ⟨K i, hK i hi, ?_⟩
  by_cases h : i ∈ Set.range s
  · obtain ⟨j,rfl⟩ := h
    rw [s.injective.extend_apply]
    exact ⟨(link j (by rintro rfl; exact hi hs)).some.symm⟩
  · rw [Function.extend_apply' _ _ _ h]
    exact ⟨(hz i h).isoZero⟩

end HodgeAtoms.Stack
