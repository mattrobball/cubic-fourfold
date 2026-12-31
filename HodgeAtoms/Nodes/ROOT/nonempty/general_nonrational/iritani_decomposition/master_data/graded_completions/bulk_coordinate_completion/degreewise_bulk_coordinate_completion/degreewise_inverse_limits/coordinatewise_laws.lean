module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api

public section

universe u v

variable {R : Type v} [CommRing R]

namespace HodgeAtoms.QuotientComponentProductData

variable {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P}
  {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ a b (x : G a) (y : G b), (x : P) * y ∈ G (a + b)}

/-- The quotient laws hold on compatible sequences, with the canonical degree transports.
Zero and distributivity in each argument are the laws of the existing bilinear map. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_laws"]
theorem coordinatewise_laws (D : QuotientComponentProductData G K J alg_mem hmul) :
    (∀ a b c (x : (D.quotientTower a).lim) (y : (D.quotientTower b).lim)
        (z : (D.quotientTower c).lim),
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (add_assoc a b c))
        (D.coordinatewiseProduct (a + b) c (D.coordinatewiseProduct a b x y) z) =
          D.coordinatewiseProduct a (b + c) x (D.coordinatewiseProduct b c y z)) ∧
    (∀ w (x : (D.quotientTower w).lim),
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (zero_add w))
        (D.coordinatewiseProduct 0 w (D.scalarSequence 1) x) = x) ∧
    (∀ w (x : (D.quotientTower w).lim),
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (add_zero w))
        (D.coordinatewiseProduct w 0 x (D.scalarSequence 1)) = x) ∧
    (∀ a b : R, D.scalarSequence (a * b) =
      D.coordinatewiseProduct 0 0 (D.scalarSequence a) (D.scalarSequence b)) ∧
    (∀ w (a : R) (x : (D.quotientTower w).lim),
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (zero_add w))
        (D.coordinatewiseProduct 0 w (D.scalarSequence a) x) = a • x) ∧
    (∀ w (a : R) (x : (D.quotientTower w).lim),
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (add_zero w))
        (D.coordinatewiseProduct w 0 x (D.scalarSequence a)) = a • x) ∧
    (∀ w (a : R) (x : (D.quotientTower w).lim),
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (zero_add w))
        (D.coordinatewiseProduct 0 w (D.scalarSequence a) x) =
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (add_zero w))
        (D.coordinatewiseProduct w 0 x (D.scalarSequence a))) ∧
    (∀ a b (y : (D.quotientTower b).lim), D.coordinatewiseProduct a b 0 y = 0) ∧
    (∀ a b (x : (D.quotientTower a).lim), D.coordinatewiseProduct a b x 0 = 0) ∧
    (∀ a b (x x' : (D.quotientTower a).lim) (y : (D.quotientTower b).lim),
      D.coordinatewiseProduct a b (x + x') y =
        D.coordinatewiseProduct a b x y + D.coordinatewiseProduct a b x' y) ∧
    (∀ a b (x : (D.quotientTower a).lim) (y y' : (D.quotientTower b).lim),
      D.coordinatewiseProduct a b x (y + y') =
        D.coordinatewiseProduct a b x y + D.coordinatewiseProduct a b x y') := by
  have cast_apply : ∀ {a b : ℤ} (h : a = b)
      (x : (D.quotientTower a).lim) (n : ℕ),
      TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n
        ((cast (congrArg (fun w => ↥((D.quotientTower w).lim)) h) x).val n) =
        cast (congrArg (fun w => G w ⧸ K w n) h)
          (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n (x.val n)) := by
    intro a b h x n
    cases h
    rfl
  have action_left : ∀ w (a : R) (x : (D.quotientTower w).lim),
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (zero_add w))
        (D.coordinatewiseProduct 0 w (D.scalarSequence a) x) = a • x := by
    intro w a x
    apply Subtype.ext
    funext n
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n).injective
    rw [cast_apply (zero_add w)]
    simp only [coordinatewiseProduct, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, scalarSequence_apply]
    exact (D.scalar_action_left w n a
      (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n (x.val n))).trans
      (map_smul (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n) a
        (x.val n)).symm
  have action_right : ∀ w (a : R) (x : (D.quotientTower w).lim),
      cast (congrArg (fun w => ↥((D.quotientTower w).lim)) (add_zero w))
        (D.coordinatewiseProduct w 0 x (D.scalarSequence a)) = a • x := by
    intro w a x
    apply Subtype.ext
    funext n
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n).injective
    rw [cast_apply (add_zero w)]
    simp only [coordinatewiseProduct, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, scalarSequence_apply]
    exact (D.scalar_action_right w n a
      (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n (x.val n))).trans
      (map_smul (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n) a
        (x.val n)).symm
  refine ⟨?_, ?_, ?_, ?_, action_left, action_right, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c x y z
    apply Subtype.ext
    funext n
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K (a + (b + c)))
      (D.kernel_antitone (a + (b + c))) n).injective
    rw [cast_apply (add_assoc a b c)]
    simp only [coordinatewiseProduct, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply]
    exact D.product_assoc a b c n
      (TauCeti.ModuleTower.quotientsObjEquiv (K a) (D.kernel_antitone a) n (x.val n))
      (TauCeti.ModuleTower.quotientsObjEquiv (K b) (D.kernel_antitone b) n (y.val n))
      (TauCeti.ModuleTower.quotientsObjEquiv (K c) (D.kernel_antitone c) n (z.val n))
  · intro w x
    apply Subtype.ext
    funext n
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n).injective
    rw [cast_apply (zero_add w)]
    simp only [coordinatewiseProduct, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, scalarSequence_apply]
    exact D.left_unit w n
      (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n (x.val n))
  · intro w x
    apply Subtype.ext
    funext n
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n).injective
    rw [cast_apply (add_zero w)]
    simp only [coordinatewiseProduct, LinearMap.coe_mk, AddHom.coe_mk,
      LinearEquiv.apply_symm_apply, scalarSequence_apply]
    exact D.right_unit w n
      (TauCeti.ModuleTower.quotientsObjEquiv (K w) (D.kernel_antitone w) n (x.val n))
  · intro a b
    apply Subtype.ext
    funext n
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K 0) (D.kernel_antitone 0) n).injective
    simp only [coordinatewiseProduct, LinearMap.coe_mk, AddHom.coe_mk, scalarSequence_apply]
    exact (D.scalar_mul n a b).trans
      ((TauCeti.ModuleTower.quotientsObjEquiv (K 0) (D.kernel_antitone 0) n).apply_symm_apply
        (D.product 0 0 n (D.scalar n a) (D.scalar n b))).symm
  · intro w a x
    exact (action_left w a x).trans (action_right w a x).symm
  · intro a b y
    exact LinearMap.congr_fun (map_zero (D.coordinatewiseProduct a b)) y
  · intro a b x
    exact map_zero (D.coordinatewiseProduct a b x)
  · intro a b x x' y
    exact LinearMap.congr_fun (map_add (D.coordinatewiseProduct a b) x x') y
  · intro a b x y y'
    exact map_add (D.coordinatewiseProduct a b x) y y'

end HodgeAtoms.QuotientComponentProductData
