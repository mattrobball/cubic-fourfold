module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.graded_ring_structure
public import Mathlib.Algebra.DirectSum.Algebra

@[expose] public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

/-- Install the scalar-sequence algebra map on the existing inverse-limit components. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.graded_algebra_structure", instance_reducible]
noncomputable def sequenceGAlgebra (d : QuotientComponentProductData G K J alg_mem hmul) :
    letI : ∀ w : ℤ, AddCommGroup ↥((d.quotientTower w).lim) :=
      fun _ => Module.addCommMonoidToAddCommGroup R
    letI : DirectSum.GRing (fun w => ↥((d.quotientTower w).lim)) := d.sequenceGRing
    DirectSum.GAlgebra R (fun w => ↥((d.quotientTower w).lim)) := by
  letI : ∀ w : ℤ, AddCommGroup ↥((d.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : DirectSum.GRing (fun w => ↥((d.quotientTower w).lim)) := d.sequenceGRing
  have gradedEqOfCast : ∀ {a b : ℤ} (h : a = b)
      (x : (d.quotientTower a).lim) (y : (d.quotientTower b).lim),
      cast (congrArg (fun w => ↥((d.quotientTower w).lim)) h) x = y →
        GradedMonoid.mk (A := fun w => ↥((d.quotientTower w).lim)) a x =
          GradedMonoid.mk (A := fun w => ↥((d.quotientTower w).lim)) b y := by
    intro a b h x y hx
    cases h
    cases hx
    rfl
  exact
    { toFun := d.scalarSequence.toAddMonoidHom
      map_one := rfl
      map_mul := fun a b =>
        gradedEqOfCast rfl _ _ (d.coordinatewise_laws.2.2.2.1 a b)
      commutes := by
        intro a x
        rcases x with ⟨w, x⟩
        calc
          _ = GradedMonoid.mk w (a • x) :=
            gradedEqOfCast (zero_add w) _ _
              (d.coordinatewise_laws.2.2.2.2.1 w a x)
          _ = _ :=
            (gradedEqOfCast (add_zero w) _ _
              (d.coordinatewise_laws.2.2.2.2.2.1 w a x)).symm
      smul_def := by
        intro a x
        rcases x with ⟨w, x⟩
        exact (gradedEqOfCast (zero_add w) _ _
          (d.coordinatewise_laws.2.2.2.2.1 w a x)).symm }

end HodgeAtoms.QuotientComponentProductData
