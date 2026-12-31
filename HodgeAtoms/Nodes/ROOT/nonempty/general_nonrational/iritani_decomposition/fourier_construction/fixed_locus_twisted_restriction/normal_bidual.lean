module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_bidual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- **The dual of the dual normal bundle.** For a finite locally free sheaf V on a scheme D
whose small étale realization is finite locally free, the dual of the degree zero complex of
the realization of the dual of V is the degree zero complex of the realization of V. -/
theorem bigJFixed_normal_bidual (D : Scheme.{0}) (V : FiniteLocallyFreeSheaf D)
    (hT : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack D])
      ((normalChartEtaleModule D).obj V.obj)) :
    let L := DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack D)) 0
    Nonempty (complexDual (L.obj ((normalChartEtaleModule D).obj V.dual.obj)) ≅
      L.obj ((normalChartEtaleModule D).obj V.obj)) := by
  intro L
  obtain ⟨r⟩ := bigJFixed_dual_realization D V
  obtain ⟨s⟩ := bigJFixed_single_transpose ((normalChartEtaleModule D).obj V.obj) hT
  have hA : IsBundleComplex (L.obj ((normalChartEtaleModule D).obj V.obj)) :=
    ⟨_, hT, ⟨Iso.refl _⟩⟩
  let e : L.obj ((normalChartEtaleModule D).obj V.dual.obj) ≅
      complexDual (L.obj ((normalChartEtaleModule D).obj V.obj)) := L.mapIso r ≪≫ s.symm
  let d : complexDual (L.obj ((normalChartEtaleModule D).obj V.dual.obj)) ≅
      complexDual (complexDual (L.obj ((normalChartEtaleModule D).obj V.obj))) :=
    { hom := complexDualMap e.inv
      inv := complexDualMap e.hom
      hom_inv_id := by rw [← complexDualMap_comp, Iso.hom_inv_id, complexDualMap_id]
      inv_hom_id := by rw [← complexDualMap_comp, Iso.inv_hom_id, complexDualMap_id] }
  let := derivedSheafMonoidalClosedData Ret[schemeStack D]
  have := bigJFixed_bundle_bidual hA
  exact ⟨d ≪≫ (asIso (TauCeti.doubleDualMap
    (L.obj ((normalChartEtaleModule D).obj V.obj)))).symm⟩

end HodgeAtoms.Stack
