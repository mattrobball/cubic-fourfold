module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Hironaka.Scheme.Snc.TotalTransformOnCentre

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

@[blueprint "finite_type_complex_point_in_component"]
theorem finiteTypeComplexPointInComponent
    {K : Type} [Field K] [IsAlgClosed K]
    (S : Over (Spec (.of K))) [LocallyOfFiniteType S.hom]
    (t : S.left) :
    ∃ s : AlgebraicGeometry.Point K S, s.underlying ∈ connectedComponent t := by
  let _ : JacobsonSpace S.left := LocallyOfFiniteType.jacobsonSpace S.hom
  obtain ⟨t₀, hspec, hclosed⟩ := AlgebraicGeometry.exists_closedPoint_specializes t
  have hclosure : t₀ ∈ closure ({t} : Set S.left) := specializes_iff_mem_closure.mp hspec
  have htcomp : t₀ ∈ connectedComponent t := by
    have hsubset : closure ({t} : Set S.left) ⊆ connectedComponent t :=
      closure_minimal (by simpa using (mem_connectedComponent : t ∈ connectedComponent t))
        isClosed_connectedComponent
    exact hsubset hclosure
  let p := AlgebraicGeometry.pointOfClosedPoint S.hom t₀ hclosed
  let s : AlgebraicGeometry.Point K S := Over.homMk p (AlgebraicGeometry.pointOfClosedPoint_comp S.hom t₀ hclosed)
  refine ⟨s, ?_⟩
  have hs : s.underlying = t₀ := by
    change p (IsLocalRing.closedPoint K) = t₀
    exact AlgebraicGeometry.pointOfClosedPoint_apply S.hom t₀ hclosed _
  rw [hs]
  exact htcomp

end HodgeAtoms
