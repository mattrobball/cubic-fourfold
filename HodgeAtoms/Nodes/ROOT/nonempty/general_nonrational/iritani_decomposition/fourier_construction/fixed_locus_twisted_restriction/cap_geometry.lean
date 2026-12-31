module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_positive_witness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_zero_witness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_stages
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_series_holds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_zero_witness

public section
namespace HodgeAtoms.BigJAssembly

/-- Given the construction of the stages, the complete cap comparison holds for the tower with no
arms and for the towers with any positive number of arms. -/
theorem capGeometry (stages : StageConstruction) :
    (∀ q : ℕ, PositiveWitness q (@Split.CapData)) ∧ ZeroWitness (@Split.CapData) :=
  ⟨fun q => positiveCap stages positiveSeries q, capZeroWitness stages⟩

end HodgeAtoms.BigJAssembly
