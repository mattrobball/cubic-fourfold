module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A relative-dimension smoothness condition that holds on affine neighborhoods of every
closed point extends to the whole source when every nonempty closed subset contains a closed
point. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.closed_point_glue"]
theorem smoothOfRelativeDimension_of_closedPoints
    {X Y : Scheme.{u}} {f : X ⟶ Y} (n : ℕ)
    (hClosed : ∀ Z : Set X, IsClosed Z → Z.Nonempty →
      ∃ x : X, x ∈ Z ∧ IsClosed ({x} : Set X))
    (hLocal : ∀ x : X, IsClosed ({x} : Set X) →
      ∃ (U : Y.Opens) (_ : IsAffineOpen U)
        (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
        (e : V ≤ f ⁻¹ᵁ U),
        RingHom.IsStandardSmoothOfRelativeDimension n (f.appLE U V e).hom) :
    SmoothOfRelativeDimension n f := by
  refine ⟨?_⟩
  intro x
  have hxcl : x ∈ closure ({x} : Set X) := subset_closure (by simp)
  obtain ⟨c, hccl, hcc⟩ :=
    hClosed (closure ({x} : Set X)) isClosed_closure ⟨x, hxcl⟩
  obtain ⟨U, hU, V, hV, hcV, e, hstd⟩ := hLocal c hcc
  have hxV : x ∈ V := by
    have hne := (mem_closure_iff.mp hccl) (V : Set X) V.isOpen hcV
    simpa using hne
  exact ⟨U, hU, V, hV, hxV, e, hstd⟩

end HodgeAtoms
