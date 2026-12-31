module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.graded_algebra_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api

@[expose] public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}

/-- Assemble the existing quotient-component products, inverse-limit modules of the quotient
towers, coordinatewise laws and direct-sum structures on the given component-product data. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits"]
theorem degreewise_inverse_limits (d : QuotientComponentProductData G K J alg_mem hmul) :
    letI : ∀ w : ℤ, AddCommGroup ↥((d.quotientTower w).lim) :=
      fun _ => Module.addCommMonoidToAddCommGroup R
    letI : DirectSum.GRing (fun w => ↥((d.quotientTower w).lim)) := d.sequenceGRing
    (∀ w (x : (d.quotientTower w).lim) n,
      d.transition w (n + 1) n (Nat.le_succ n)
        (TauCeti.ModuleTower.quotientsObjEquiv (K w) (d.kernel_antitone w) (n + 1) (x.val (n + 1))) =
        TauCeti.ModuleTower.quotientsObjEquiv (K w) (d.kernel_antitone w) n (x.val n)) ∧
    (∀ a b (x : (d.quotientTower a).lim) (y : (d.quotientTower b).lim) n,
      TauCeti.ModuleTower.quotientsObjEquiv (K (a + b)) (d.kernel_antitone (a + b)) n
        ((d.coordinatewiseProduct a b x y).val n) =
        d.product a b n
          (TauCeti.ModuleTower.quotientsObjEquiv (K a) (d.kernel_antitone a) n (x.val n))
          (TauCeti.ModuleTower.quotientsObjEquiv (K b) (d.kernel_antitone b) n (y.val n))) ∧
    (∀ a n,
      TauCeti.ModuleTower.quotientsObjEquiv (K 0) (d.kernel_antitone 0) n
        ((d.scalarSequence a).val n) = d.scalar n a) ∧
    (∀ a b, ∃ f : (d.quotientTower a).lim →ₗ[R]
        (d.quotientTower b).lim →ₗ[R] (d.quotientTower (a + b)).lim,
      f = d.coordinatewiseProduct a b) ∧
    (∀ a b c (x : (d.quotientTower a).lim) (y : (d.quotientTower b).lim)
        (z : (d.quotientTower c).lim),
      cast (congrArg (fun w => ↥((d.quotientTower w).lim)) (add_assoc a b c))
        (d.coordinatewiseProduct (a + b) c (d.coordinatewiseProduct a b x y) z) =
          d.coordinatewiseProduct a (b + c) x (d.coordinatewiseProduct b c y z)) ∧
    (∀ w (x : (d.quotientTower w).lim),
      cast (congrArg (fun w => ↥((d.quotientTower w).lim)) (zero_add w))
        (d.coordinatewiseProduct 0 w (d.scalarSequence 1) x) = x) ∧
    (∀ w (x : (d.quotientTower w).lim),
      cast (congrArg (fun w => ↥((d.quotientTower w).lim)) (add_zero w))
        (d.coordinatewiseProduct w 0 x (d.scalarSequence 1)) = x) ∧
    (∀ a b : R, d.scalarSequence (a * b) =
      d.coordinatewiseProduct 0 0 (d.scalarSequence a) (d.scalarSequence b)) ∧
    (∀ w (a : R) (x : (d.quotientTower w).lim),
      cast (congrArg (fun w => ↥((d.quotientTower w).lim)) (zero_add w))
        (d.coordinatewiseProduct 0 w (d.scalarSequence a) x) = a • x) ∧
    (∀ w (a : R) (x : (d.quotientTower w).lim),
      cast (congrArg (fun w => ↥((d.quotientTower w).lim)) (add_zero w))
        (d.coordinatewiseProduct w 0 x (d.scalarSequence a)) = a • x) ∧
    (∀ w (a : R) (x : (d.quotientTower w).lim),
      cast (congrArg (fun w => ↥((d.quotientTower w).lim)) (zero_add w))
        (d.coordinatewiseProduct 0 w (d.scalarSequence a) x) =
      cast (congrArg (fun w => ↥((d.quotientTower w).lim)) (add_zero w))
        (d.coordinatewiseProduct w 0 x (d.scalarSequence a))) ∧
    (∀ a b (y : (d.quotientTower b).lim), d.coordinatewiseProduct a b 0 y = 0) ∧
    (∀ a b (x : (d.quotientTower a).lim), d.coordinatewiseProduct a b x 0 = 0) ∧
    (∀ a b (x x' : (d.quotientTower a).lim) (y : (d.quotientTower b).lim),
      d.coordinatewiseProduct a b (x + x') y =
        d.coordinatewiseProduct a b x y + d.coordinatewiseProduct a b x' y) ∧
    (∀ a b (x : (d.quotientTower a).lim) (y y' : (d.quotientTower b).lim),
      d.coordinatewiseProduct a b x (y + y') =
        d.coordinatewiseProduct a b x y + d.coordinatewiseProduct a b x y') ∧
    (∀ a b : R, d.scalarSequence (a + b) = d.scalarSequence a + d.scalarSequence b) ∧
    (∃ g : DirectSum.GRing (fun w => ↥((d.quotientTower w).lim)),
      g = d.sequenceGRing) ∧
    (∃ A : DirectSum.GAlgebra R (fun w => ↥((d.quotientTower w).lim)),
      A = d.sequenceGAlgebra) := by
  rcases d.coordinatewise_laws with
    ⟨hassoc, hleft, hright, hscalarMul, hactionLeft, hactionRight,
      hcentral, hzeroLeft, hzeroRight, haddLeft, haddRight⟩
  exact ⟨
    (fun w x n => by
      have hx := (TauCeti.ModuleTower.mem_lim _).1 x.property n
      rw [d.transition_eq_factor w (Nat.le_succ n)]
      exact (TauCeti.ModuleTower.quotientsObjEquiv_transition (K w) (d.kernel_antitone w) n
        (x.val (n + 1))).symm.trans
        (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K w) (d.kernel_antitone w) n) hx)),
    (fun a b x y n => by
      simp only [coordinatewiseProduct, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.apply_symm_apply]),
    (fun a n => d.scalarSequence_apply a n),
    (fun a b => ⟨d.coordinatewiseProduct a b, rfl⟩),
    hassoc, hleft, hright, hscalarMul, hactionLeft, hactionRight, hcentral,
    hzeroLeft, hzeroRight, haddLeft, haddRight,
    (fun a b => map_add d.scalarSequence a b),
    ⟨d.sequenceGRing, rfl⟩,
    ⟨d.sequenceGAlgebra, rfl⟩⟩

end HodgeAtoms.QuotientComponentProductData
