module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_bundle_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_dual_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_native
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_realization

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- Identify the dual of a bundle after evaluation using the given identity fibre. -/
theorem bigJFixed_dual_bundle_eval {Z : StackInGroupoids.{0}} {D : Scheme.{0}}
    (w : StackInGroupoids.Hom (schemeStack D) Z) (hZ : IsDeligneMumford Z)
    (C : StackFiniteLocallyFreeModule Z) (V : FiniteLocallyFreeSheaf D)
    (hv : Nonempty (((stackFiniteLocallyFree_pullback w C).pullback
      ⟨D, ⟨⟨𝟙 D⟩⟩⟩).obj ≅ V.obj)) :
    Nonempty ((dmModulePullback w hZ (schemeStack_isDeligneMumford D)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison Z).hom).obj
        (stackFiniteLocallyFree_toEtale C)).dual ≅
      (normalChartEtaleModule D).obj (SheafOfModules.dual (R := D.sheaf) V.obj)) := by
  obtain ⟨v⟩ := hv
  obtain ⟨e⟩ := bigJFixed_etale_dual_pullback w hZ (schemeStack_isDeligneMumford D) C
  obtain ⟨a⟩ := bigJFixed_etale_bundle_pullback w hZ (schemeStack_isDeligneMumford D) C
  obtain ⟨b⟩ := bigJFixed_bundle_native D (stackFiniteLocallyFree_pullback w C)
  obtain ⟨t⟩ := bigJFixed_dual_realization D V
  exact ⟨e ≪≫ SheafOfModules.dualIso
    (R := structureSheafCommRing (schemeStack D).toSchPseudofunctor)
    (a ≪≫ b ≪≫ (normalChartEtaleModule D).mapIso v) ≪≫ t.symm⟩

end HodgeAtoms
