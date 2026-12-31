module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UnitFinitePresentationSite
import StacksFrontier.AlgebraicGeometry.Descent.Modules.FpqcFinitePresentation
import StacksFrontier.AlgebraicGeometry.Topologies.Fpqc.Coverings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.section_ideal_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_sheaf_fp

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A closed section of a nodal curve has finitely presented ideal, even over
a non-Noetherian base and even where the section passes through a node. -/
theorem sectionIdeal_isFinitePresentation {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) [IsClosedImmersion δ] :
    δ.ker.sheaf.IsFinitePresentation := by
  obtain ⟨E, hE⟩ := exists_sectionIdeal_etaleCover hf hδ
  let F : C.Cover Scheme.fpqcPrecoverage :=
    { E with mem₀ := Stacks.AlgebraicGeometry.Scheme.etalePrecoverage_le_fpqcPrecoverage _ E.mem₀ }
  refine Stacks.AlgebraicGeometry.isFinitePresentation_of_pullback_fpqcCover δ.ker.sheaf F ?_
  intro i
  have ht : Etale (E.f i) := E.map_prop i
  refine (SheafOfModules.isFinitePresentation (E.X i).ringCatSheaf).prop_of_iso
    (asIso (δ.ker.pullbackSheafHom (E.f i))).symm ?_
  rcases hE i with he | ⟨A, inst, a, b, g, hg, he⟩
  · rw [he]
    exact (SheafOfModules.isFinitePresentation (E.X i).ringCatSheaf).prop_of_iso
      (asIso (⊤ : (E.X i).IdealSheafData).sheafι).symm
      (Stacks.SheafOfModules.Site.unit_isFinitePresentation (R := (E.X i).ringCatSheaf))
  · rw [he]
    have hσ := nodeSectionIdeal_isFinitePresentation A a b
    exact (SheafOfModules.isFinitePresentation (E.X i).ringCatSheaf).prop_of_iso
      (asIso (C := (E.X i).Modules) ((nodeAlgebraSectionSpec A a b).ker.pullbackSheafHom g))
      (Scheme.Modules.isFinitePresentation_pullback g (nodeAlgebraSectionSpec A a b).ker.sheaf)

end HodgeAtoms.Stack
