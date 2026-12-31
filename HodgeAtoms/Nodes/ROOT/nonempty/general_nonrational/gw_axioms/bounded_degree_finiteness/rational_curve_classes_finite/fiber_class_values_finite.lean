module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.finite_type_class_constancy
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The fibre classes of a genus-zero marked family over a finite-type base take only finitely
many values on complex points: they are constant on each Zariski connected component, and there
are finitely many components. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.fiber_class_values_finite"]
theorem fiberClassValuesFinite
    (Y : SmoothProjectiveComplexVariety)
    (T : Scheme.{0}) (q : T ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType q] [QuasiCompact q]
    (ξ : Stack.MarkedMapObject Y.over.hom q 0) :
    (Set.range (complexFiberClass Y.over (Over.mk q) 0 ξ)).Finite := by
  let T' : Over (Spec (CommRingCat.of ℂ)) := Over.mk q
  haveI : LocallyOfFiniteType T'.hom := ‹LocallyOfFiniteType q›
  haveI : QuasiCompact T'.hom := ‹QuasiCompact q›
  have hconstancy := finiteTypeClassConstancy Y.over T' 0 ξ
  rcases hconstancy with ⟨hfinite, hclopen, hconst, hloc⟩
  classical
  let s : Setoid (ComplexPoint T') :=
    ⟨fun a b => connectedComponent a.underlying = connectedComponent b.underlying,
      ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩
  let g : Quotient s → ConnectedComponents T'.left :=
    Quotient.lift (fun a => (a.underlying : ConnectedComponents T'.left))
      (by
        intro a b hab
        exact ConnectedComponents.coe_eq_coe.mpr hab)
  have hg : Function.Injective g := by
    intro a b hab
    revert hab
    refine Quotient.inductionOn₂ a b ?_
    intro x y hxy
    apply Quotient.sound
    exact ConnectedComponents.coe_eq_coe.mp (by simpa [g] using hxy)
  letI : Finite (Quotient s) := Finite.of_injective g hg
  let f : Quotient s → _ :=
    Quotient.lift (fun a => complexFiberClass Y.over T' 0 ξ a)
      (by
        intro a b hab
        exact hconst a b hab)
  apply (Set.finite_range f).subset
  rintro value ⟨p, hp⟩
  exact ⟨Quotient.mk s p, by simpa [f] using hp⟩

end HodgeAtoms
