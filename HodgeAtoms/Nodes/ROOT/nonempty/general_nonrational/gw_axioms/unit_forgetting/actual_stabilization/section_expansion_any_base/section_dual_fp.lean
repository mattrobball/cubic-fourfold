module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_sheaf_fp
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import StacksFrontier.AlgebraicGeometry.Descent.Modules.FpqcFinitePresentation
import StacksFrontier.AlgebraicGeometry.Topologies.Fpqc.Coverings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_ideal_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_ideal_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.cartier_dual_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_dual_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open MonoidalCategory MonoidalClosed

/-- The dual ideal of a closed section of a nodal relative curve is finitely presented. -/
theorem sectionDual_isFinitePresentation {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) [IsClosedImmersion δ] :
    ((ihom δ.ker.sheaf).obj (𝟙_ C.Modules)).IsFinitePresentation := by
  have hI := sectionIdeal_isFinitePresentation hf hδ
  obtain ⟨E, hE⟩ := exists_sectionIdeal_etaleCover hf hδ
  let F : C.Cover Scheme.fpqcPrecoverage :=
    { E with mem₀ := Stacks.AlgebraicGeometry.Scheme.etalePrecoverage_le_fpqcPrecoverage _ E.mem₀ }
  let M := (ihom δ.ker.sheaf).obj (𝟙_ C.Modules)
  refine Stacks.AlgebraicGeometry.isFinitePresentation_of_pullback_fpqcCover M F ?_
  intro i
  have ht : Etale (E.f i) := E.map_prop i
  refine (SheafOfModules.isFinitePresentation (E.X i).ringCatSheaf).prop_of_iso
    (idealDualPullbackIso (E.f i) δ.ker).symm ?_
  rcases hE i with he | ⟨A, inst, a, b, g, hg, he⟩
  · rw [he]
    exact cartierDual_isFinitePresentation (Scheme.IdealSheafData.isEffectiveCartier_top _)
  · rw [he]
    have hσ := nodeSectionIdeal_isFinitePresentation A a b
    have hd := nodeSectionDual_isFinitePresentation A a b
    exact (SheafOfModules.isFinitePresentation (E.X i).ringCatSheaf).prop_of_iso
      (idealDualPullbackIso g (nodeAlgebraSectionSpec A a b).ker)
      (Scheme.Modules.isFinitePresentation_pullback g
        ((ihom (nodeAlgebraSectionSpec A a b).ker.sheaf).obj (𝟙_ _)))

end HodgeAtoms.Stack
