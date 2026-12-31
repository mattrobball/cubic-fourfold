module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.Orientation.Basic

@[expose] public section

open Bundle

namespace HodgeAtoms

universe u v w

/-- A real vector bundle whose fibers all have rank `card ι`, with a continuous orientation on each
fiber in the sense of Tau Ceti (`TauCeti.VectorBundleOrientation`): near each point `b`, the fiber
orientations read in the preferred trivialization at `b` agree with that of the fiber over `b`.
Equivalently, the orientation transported to the model fiber is locally constant in every bundle
chart (`HodgeAtoms.orientedRealVectorBundleEquiv`). -/
@[blueprint "def.concept.oriented_real_vector_bundle"]
structure OrientedRealVectorBundle
    (B : Type u) (F : Type v) (E : B → Type w) (ι : Type*) [Fintype ι]
    [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiniteDimensional ℝ F] [∀ b, FiniteDimensional ℝ (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] extends TauCeti.VectorBundleOrientation F E ι where
  /-- The fibers have the finite rank indexed by `ι`. -/
  fiberRank : ∀ b, Module.finrank ℝ (E b) = Fintype.card ι

end HodgeAtoms
