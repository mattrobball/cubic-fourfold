module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_curve_family_class_locally_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_finite_representation
@[expose] public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)
/-- Near a point the fiber class is given by a jointly continuous projective-line family. -/
@[blueprint "smooth_curve_family_continuity"]
theorem smooth_curve_family_continuity
    (Y S : Over B)
    [Smooth Y.hom] [IsProjective Y.hom] [ConnectedSpace Y.left]
    [AlgebraicGeometry.IsIntegral S.left] [QuasiCompact S.hom] [SmoothOfRelativeDimension 1 S.hom]
    (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (b₀ : ComplexPoint S) :
    ∃ (K : ℕ) (U : Set (ComplexPoint S)), IsOpen U ∧ b₀ ∈ U ∧
      ∃ Ψ : (b : U) → Fin K → ContinuousMap (ComplexPoint P) (ComplexPoint Y),
        (∀ i, Continuous (fun q : U × ComplexPoint P => ⇑(Ψ q.1 i) q.2)) ∧
        ∀ (b : U), complexFiberClass Y S n ξ b.val =
          stableMapHomologyClass Y (Fin K) (Ψ b) := by
  obtain ⟨U, hU, hb₀U, hconstant⟩ :=
    smoothCurveFamily_class_locally_constant Y S n ξ b₀
  obtain ⟨K, ψ, hrepresentative⟩ :=
    complexFiberClass_finite_representation Y S n ξ b₀
  refine ⟨K, U, hU, hb₀U, fun _ => ψ, ?_, ?_⟩
  · intro i
    exact (ψ i).continuous.comp continuous_snd
  · intro b
    exact (hconstant b.val b.property).trans hrepresentative
end HodgeAtoms
