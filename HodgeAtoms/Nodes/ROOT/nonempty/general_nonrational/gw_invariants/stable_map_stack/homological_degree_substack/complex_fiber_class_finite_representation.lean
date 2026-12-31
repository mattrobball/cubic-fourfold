module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_of_parametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_reparametrization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data
public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)
/-- A fiber class is represented by a finite tuple of maps from the projective line. -/
@[blueprint "complex_fiber_class_finite_representation"]
theorem complexFiberClass_finite_representation
    (Y S : Over B)
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (b₀ : ComplexPoint S) :
    ∃ (K : ℕ) (ψ : Fin K → ContinuousMap (ComplexPoint P) (ComplexPoint Y)),
      complexFiberClass Y S n ξ b₀ = stableMapHomologyClass Y (Fin K) ψ := by
  classical
  obtain ⟨p⟩ := complexFiberParametrization_nonempty Y n ξ b₀
  refine ⟨Fintype.card (complexFiberComponents Y n ξ b₀),
    fun i => Point.continuousMap (complexFiberFamilyOf Y n ξ b₀ p
      ((Fintype.equivFin (complexFiberComponents Y n ξ b₀)).symm i)), ?_⟩
  rw [complexFiberClass_eq_of_parametrization Y S n ξ b₀ p]
  exact stableMapHomologyClass_reparametrization Y _ _
    (Fintype.equivFin (complexFiberComponents Y n ξ b₀))
    (fun _ => Iso.refl _) (fun v => by simp)
end HodgeAtoms
