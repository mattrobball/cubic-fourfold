module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_neighborhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A point of a fiber with exactly `e` points has an étale neighbourhood: counting the total
local degree against the function field degree forces local length one. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale"]
theorem fiber_etale_of_cardinality
    (k : ℕ)
    (A B : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral A.left] [AlgebraicGeometry.IsIntegral B.left]
    [SmoothOfRelativeDimension k A.hom] [SmoothOfRelativeDimension k B.hom]
    [IsProjective A.hom] [IsProjective B.hom]
    (g : A ⟶ B) [IsDominant g.left] (e : ℕ)
    (he : finiteFunctionFieldExtensionAlongMorphism ℂ g.left = some e)
    (y : ComplexPoint B)
    (hcard : Nat.card {x : ComplexPoint A // Point.map g x = y} = e)
    (x : ComplexPoint A) (hx : Point.map g x = y) :
    ∃ U : A.left.Opens, x.underlying ∈ U ∧ Etale (U.ι ≫ g.left) := by
  have he_pos : 0 < e := by
    let : Algebra B.left.functionField A.left.functionField :=
      (g.left.functionFieldAlgHom ℂ).toRingHom.toAlgebra
    unfold finiteFunctionFieldExtensionAlongMorphism at he
    split at he
    · rename_i hfinite
      let : Module.Finite B.left.functionField A.left.functionField := hfinite
      rw [← Option.some.inj he]
      exact Module.finrank_pos
    · contradiction
  have hfin : Finite {x : ComplexPoint A // Point.map g x = y} := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]
    exact he_pos.ne'
  obtain ⟨V, hyV, hfinite, hflat, hrank⟩ :=
    fiber_etale_finite_flat_neighborhood k A B g e he y hfin
  have hlfp : LocallyOfFinitePresentation (g.left ∣_ V) := by
    have : LocallyOfFiniteType (g.left ≫ B.hom) := by
      rw [Over.w g]; infer_instance
    have : LocallyOfFiniteType g.left := locallyOfFiniteType_of_comp g.left B.hom
    have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
    have : LocallyOfFinitePresentation g.left := inferInstance
    infer_instance
  exact fiber_etale_finite_flat_case A B g e y hcard V hyV hfinite hflat hlfp hrank x hx

end HodgeAtoms
