module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_components
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_degree_zero.ext_zero_via_resolution
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_degree_zero.equiv_zero_on_mk0
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.sheaf_cohomology_derived_sections.comparison_degree_zero.on_mk0

@[expose] public section

open CategoryTheory CategoryTheory.Abelian TopologicalSpace

universe u

namespace HodgeAtoms

/-- The comparison has the prescribed normalization in degree zero. -/
@[blueprint "sheaf_cohomology_derived_sections.comparison_degree_zero"]
theorem sheafCohomologyComparisonComponents_degreeZero (X : TopCat.{u})
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).Additive]
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (x : (Sheaf.functorH (Opens.grothendieckTopology X) 0).obj F) :
    ((((sheafCohomologyComparisonComponents X 0 F).hom ≫
          (Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}).rightDerivedZeroIsoSelf.hom.app F) ≫
        (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}
          (T := (⊤ : Opens X)) Limits.isTerminalTop).hom.app F).hom x) =
      Sheaf.H.equiv₀ F (T := (⊤ : Opens X)) Limits.isTerminalTop x := by
  let φ := Ext.addEquiv₀ x
  have hx : Ext.mk₀ φ = x := Ext.mk₀_addEquiv₀_apply x
  have hExt :
      (injectiveResolution F).extMk (φ ≫ (injectiveResolution F).ι₀) 1
          (by norm_num) (by simp) = Ext.mk₀ φ :=
    HodgeAtoms.extZero_via_resolution (R := injectiveResolution F) φ
  rw [← hx]
  rw [HodgeAtoms.equiv_zero_on_mk0 X F φ]
  exact HodgeAtoms.comparisonDegreeZero_on_mk0 X F φ hExt

end HodgeAtoms
