module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Algebra.Projectivization
public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

@[expose] public section

open Set Topology

/-- The common projective zero locus of a family of homogeneous polynomials of arbitrary
degrees is closed, so its canonical inclusion is a closed embedding. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.smooth_assembly_closed_embedding"]
theorem smoothAssembly_closedEmbedding {N : ℕ} {ι : Type*}
    (p : ι → MvPolynomial (Fin N) ℂ) (d : ι → ℕ)
    (_hhom : ∀ i, (p i).IsHomogeneous (d i)) :
    Topology.IsClosedEmbedding
      (Subtype.val : ↥(TauCeti.complexProjectiveZeroLocus p) → Projectivization ℂ (Fin N → ℂ)) :=
  (TauCeti.isClosed_complexProjectiveZeroLocus p).isClosedEmbedding_subtypeVal
