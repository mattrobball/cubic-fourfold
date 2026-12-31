module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.fiber_homology_equality.relative_line_fiber_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.fiber_homology_equality.projective_line_fiber_class

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- For the relative-line family, the fibre has a single component and its
normalization parametrization is the fibre map `g` up to automorphism of `P^1`; hence
the fibre class equals the stable class of `g`. Stated for an arbitrary scheme `Y`
over `Spec ℂ`; no smoothness or projectivity of `Y` is used. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_eq_stable_class.fiber_homology_equality"]
theorem fiberHomologyEquality
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    (T : Scheme.{0}) (q : T ⟶ Spec (.of ℂ))
    (F : ℙ(Fin 2; T) ⟶ Y)
    (hF : F ≫ sY = ProjectiveSpace.toBase (Fin 2) T ≫ q)
    (ξ : Stack.MarkedMapObject sY q 0)
    (e : ξ.of.obj.curve.total ≅ ℙ(Fin 2; T))
    (heToBase : e.hom ≫ ProjectiveSpace.toBase (Fin 2) T = ξ.of.obj.curve.toBase)
    (heMapFst : e.inv ≫ ξ.of.obj.map ≫ pullback.fst sY q = F) :
    ∀ (t' : ComplexPoint (Over.mk q))
      (g : Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))) ⟶ Over.mk sY),
      g.left = pullback.map (terminal.from (Spec (.of ℂ))) (terminal.from _)
          (terminal.from T) (terminal.from _) t'.left (𝟙 _) (𝟙 _)
          (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ F →
      complexFiberClass (Over.mk sY) (Over.mk q) 0 ξ t' =
        stableMapHomologyClass (Over.mk sY) Unit (fun _ => Point.continuousMap g) := by
  intro t' g hgf
  obtain ⟨e', heBase, heMap⟩ :=
    relativeLineFiberModel sY T q F hF ξ e heToBase heMapFst (Over.mk (𝟙 _)) t' g.left hgf
  exact projectiveLineFiberClass (Over.mk sY) (Over.mk q) 0 ξ t' g e' heBase heMap

end HodgeAtoms
