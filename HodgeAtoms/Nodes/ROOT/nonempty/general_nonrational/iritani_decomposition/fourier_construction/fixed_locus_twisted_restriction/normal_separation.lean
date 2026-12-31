module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.surjective_endomorphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public section

open CategoryTheory CategoryTheory.Preadditive CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

/-- On a finite type quasi-coherent module the factorization of the
complement through the action difference gives an invertible endomorphism
after restoring the identity on the fixed summand. -/
theorem bigJFixed_normal_separation {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z)
    {M N : DifferentialStackModules Z}
    (hq : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) M)
    (hf : M.IsFiniteType) (d : M ⟶ N) (s : N ⟶ M) (Φ : M ⟶ M)
    (hs : s ≫ d = 𝟙 N) (hi : s ≫ Φ = s)
    (hc : ∃ C, 𝟙 M - d ≫ s = C ≫ (Φ - 𝟙 M)) :
    IsIso (Φ - 𝟙 M + d ≫ s) := by
  obtain ⟨C,hC⟩ := hc
  have he : s ≫ (Φ - 𝟙 M + d ≫ s) = s := by
    rw [comp_add, comp_sub, hi, Category.comp_id, sub_self, zero_add,
      ← Category.assoc, hs, Category.id_comp]
  have h : (C ≫ (𝟙 M - d ≫ s) + d ≫ s) ≫ (Φ - 𝟙 M + d ≫ s) = 𝟙 M := by
    rw [add_comp, Category.assoc, sub_comp, Category.id_comp, Category.assoc, he,
      add_sub_cancel_right, ← hC, sub_add_cancel]
  have := epi_of_epi_fac h
  exact isIso_of_epi_finiteType_of_isDeligneMumford hZ M hq hf _

end HodgeAtoms.Stack
