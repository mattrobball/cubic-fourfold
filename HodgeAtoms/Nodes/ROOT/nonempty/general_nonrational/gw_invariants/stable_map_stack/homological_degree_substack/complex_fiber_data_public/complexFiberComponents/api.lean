module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberComponents
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberComponents

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

/-- Every irreducible component of the fiber occurs as the closure of the image of a
normalized component indexed by the parametrization. -/
theorem ComplexFiberParametrization.exists_closure_image_eq
    {Y S : Over B} {n : ℕ} {ξ : Stack.MarkedMapObject Y.hom S.hom n} {s : ComplexPoint S}
    (p : ComplexFiberParametrization Y n ξ s)
    {E : Set (pullback ξ.of.obj.curve.toBase s.left : Scheme)}
    (hE : E ∈ irreducibleComponents (pullback ξ.of.obj.curve.toBase s.left : Scheme)) :
    ∃ v : complexFiberComponents Y n ξ s, closure
      ((pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.fromNormalization ''
        p.component v) = E := by
  let v : complexFiberComponents Y n ξ s := ⟨E, hE⟩
  exact ⟨v, p.closure_image v⟩

end HodgeAtoms
