module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_etale

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Extend a dual bundle realization by the empty sum away from the support. -/
theorem bigJFixed_extend_bundle (Z : StackInGroupoids.{0})
    {I : Type} (a : I → Fin 1 →₀ ℤ) (ha : Function.Injective a)
    (C : I → StackFiniteLocallyFreeModule Z)
    (U : (Fin 1 →₀ ℤ) → DifferentialStackModules Z)
    (h : ∀ j, (SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale (C j)) ≅ (U (a j)).dual)
    (b : Fin 1 →₀ ℤ) (hb : b ∉ Set.range a → IsZero (U b)) :
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
      (stackFiniteLocallyFree_toEtale
        (Function.extend a C (fun _ => stackFiniteLocallyFree_zero Z) b)) ≅ (U b).dual) := by
  by_cases hmem : b ∈ Set.range a
  · obtain ⟨j, rfl⟩ := hmem
    rw [ha.extend_apply]
    exact ⟨h j⟩
  · rw [Function.extend_apply' _ _ _ hmem]
    have hd : IsZero (U b).dual :=
      isZero_ihom_of_isZero (hb hmem) (SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    exact ⟨(bigJFixed_zero_etale Z).2.iso hd⟩

end HodgeAtoms
