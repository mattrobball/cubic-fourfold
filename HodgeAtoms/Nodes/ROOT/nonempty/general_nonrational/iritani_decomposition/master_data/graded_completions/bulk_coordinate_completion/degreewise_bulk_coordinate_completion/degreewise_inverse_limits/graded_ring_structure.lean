module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_laws
public import Mathlib.Algebra.DirectSum.Ring

@[expose] public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
  (d : QuotientComponentProductData G K J alg_mem hmul)

/-- The actual inverse-limit components carry their coordinatewise graded ring structure. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.graded_ring_structure", instance_reducible]
noncomputable def sequenceGRing :
    letI : ∀ w : ℤ, AddCommGroup ↥((d.quotientTower w).lim) :=
      fun _ => Module.addCommMonoidToAddCommGroup R
    DirectSum.GRing (fun w => ↥((d.quotientTower w).lim)) := by
  letI : ∀ w : ℤ, AddCommGroup ↥((d.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : GradedMonoid.GOne (fun w => ↥((d.quotientTower w).lim)) :=
    ⟨d.scalarSequence 1⟩
  letI : GradedMonoid.GMul (fun w => ↥((d.quotientTower w).lim)) :=
    ⟨fun {a b} x y => d.coordinatewiseProduct a b x y⟩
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
    { mul := fun {a b} x y => d.coordinatewiseProduct a b x y
      one := d.scalarSequence 1
      mul_zero := fun x => map_zero (d.coordinatewiseProduct _ _ x)
      zero_mul := fun y => by
        change (d.coordinatewiseProduct _ _ 0) y = 0
        rw [map_zero]
        rfl
      mul_add := fun x y z => map_add (d.coordinatewiseProduct _ _ x) y z
      add_mul := fun x y z => LinearMap.congr_fun (map_add (d.coordinatewiseProduct _ _) x y) z
      one_mul := fun ⟨w, x⟩ =>
        gradedEqOfCast (zero_add w) _ _ (d.coordinatewise_laws.2.1 w x)
      mul_one := fun ⟨w, x⟩ =>
        gradedEqOfCast (add_zero w) _ _ (d.coordinatewise_laws.2.2.1 w x)
      mul_assoc := fun ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩ =>
        gradedEqOfCast (add_assoc a b c) _ _ (d.coordinatewise_laws.1 a b c x y z)
      gnpow := GradedMonoid.GMonoid.gnpowRec
      gnpow_zero' := GradedMonoid.GMonoid.gnpowRec_zero
      gnpow_succ' := GradedMonoid.GMonoid.gnpowRec_succ
      natCast := fun n => d.scalarSequence (n : R)
      natCast_zero := by simpa only [Nat.cast_zero] using map_zero d.scalarSequence
      natCast_succ := by
        intro n
        simpa only [Nat.cast_add, Nat.cast_one] using
          map_add d.scalarSequence (n : R) 1
      intCast := fun n => d.scalarSequence (n : R)
      intCast_ofNat := by intro n; simp only [Int.cast_natCast]
      intCast_negSucc_ofNat := by
        intro n
        simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using
          map_neg d.scalarSequence ((n : R) + 1) }

end HodgeAtoms.QuotientComponentProductData
