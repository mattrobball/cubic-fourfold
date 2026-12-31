module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import StacksFrontier.AlgebraicGeometry.Topologies.Fpqc.Coverings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_section_sheaf_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_residue_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.pullback_ideal_cokernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.ideal_residue_section

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti.AlgebraicGeometry

/-- The dual ideal modulo its canonical section restricts to a line bundle
along any closed section of a nodal family. -/
theorem sectionResidue_isInvertible {C S : Scheme.{u}} {f : C ⟶ S}
    (hf : AtWorstNodalOfRelativeDimensionOne f)
    {δ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) [hclosed : IsClosedImmersion δ]
    [δ.ker.sheaf.IsFinitePresentation] :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible S
      ((Scheme.Modules.pullback δ).obj (cokernel (C := C.Modules) (idealDualSection δ.ker))) := by
  let M := (Scheme.Modules.pullback δ).obj (cokernel (C := C.Modules) (idealDualSection δ.ker))
  have localIso (s : S) : ∃ (T : Scheme.{u}) (base : T ⟶ S), Etale base ∧
      s ∈ Set.range base ∧ Nonempty ((Scheme.Modules.pullback base).obj M ≅
        Scheme.Modules.unit T) := by
    obtain ⟨A, inst, base, hb, a, b, hit, U, t, g, lift, ht, hg, _, _, hw, sq, sq'⟩ :=
      exists_etale_nodalChart_section hf hδ hclosed s
    let σ := nodeAlgebraSectionSpec A a b
    have hσ : σ.ker.sheaf.IsFinitePresentation := nodeSectionIdeal_isFinitePresentation A a b
    have hi : δ.ker.comap t = σ.ker.comap g :=
      (δ.ker_eq_comap_of_isPullback_of_flat sq.flip).symm.trans
        (σ.ker_eq_comap_of_isPullback_of_flat sq'.flip)
    obtain ⟨e⟩ := idealResidue_section_pullbackIso δ σ base lift t g hw
      (sq'.w.trans (Category.id_comp σ)) hi
    obtain ⟨c⟩ := nodeSectionResidue_iso A a b
    obtain ⟨d⟩ := pullback_idealCokernel_iso σ σ.ker le_rfl
    exact ⟨_, base, hb, hit, ⟨e ≪≫ (Scheme.Modules.pullback σ).mapIso c ≪≫ d⟩⟩
  choose T b hb hit hi using localIso
  let E : S.Cover.{u} Scheme.etalePrecoverage :=
    Scheme.Cover.mkOfCovers S T b (fun s => ⟨s, hit s⟩) hb
  have hcov : Sieve.ofArrows T b ∈ Scheme.fpqcTopology S :=
    Precoverage.generate_mem_toGrothendieck
      (Stacks.AlgebraicGeometry.Scheme.etalePrecoverage_le_fpqcPrecoverage _ E.mem₀)
  apply (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_forall_pullback_of_mem_fpqcTopology
    b hcov M).mpr
  intro s
  obtain ⟨e⟩ := hi s
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (T s)).prop_of_iso
    e.symm inferInstance

end HodgeAtoms.Stack
