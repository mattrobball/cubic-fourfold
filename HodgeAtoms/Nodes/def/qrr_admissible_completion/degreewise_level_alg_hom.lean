module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf

@[expose] public noncomputable section

open scoped DirectSum

universe u v w

namespace HodgeAtoms

variable {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
  {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
  {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
  {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
  (q : QuotientComponentProductData G K J alg_mem hmul) (n : ℕ)
  {N : Type w} [Ring N] [Algebra R N]


theorem degreewiseCompletion_induction {p : degreewiseBulkCoordinateCompletion q → Prop}
    (x : degreewiseBulkCoordinateCompletion q) (h0 : p 0)
    (hof : ∀ w x, p (degreewiseCompletionOf q w x)) (hadd : ∀ x y, p x → p y → p (x + y)) : p x :=
  DirectSum.induction_on (β := fun u => ↥((q.quotientTower u).lim)) (motive := p) x h0
    (fun w x => hof w x) hadd

theorem degreewiseCompletionOf_mul (a b : ℤ) (x : (q.quotientTower a).lim)
    (y : (q.quotientTower b).lim) :
    degreewiseCompletionOf q a x * degreewiseCompletionOf q b y =
      degreewiseCompletionOf q (a + b) (q.coordinatewiseProduct a b x y) := by
  letI : ∀ w : ℤ, AddCommGroup ↥((q.quotientTower w).lim) :=
    fun _ => Module.addCommMonoidToAddCommGroup R
  letI : DirectSum.GRing (fun w => ↥((q.quotientTower w).lim)) := q.sequenceGRing
  letI : DirectSum.GAlgebra R (fun w => ↥((q.quotientTower w).lim)) := q.sequenceGAlgebra
  change DirectSum.of (fun w => ↥((q.quotientTower w).lim)) a x *
    DirectSum.of (fun w => ↥((q.quotientTower w).lim)) b y =
      DirectSum.of (fun w => ↥((q.quotientTower w).lim)) (a + b) _
  rw [DirectSum.of_mul_of]
  rfl

theorem degreewiseCompletion_exists_rep (w : ℤ) (x : (q.quotientTower w).lim) :
    ∃ g : G w, TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n (x.val n) =
      Submodule.Quotient.mk g := by
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _
    (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n (x.val n))
  exact ⟨g, hg.symm⟩

/-- A degree-`w` element has a common representative at two consecutive levels. -/
theorem degreewiseCompletion_exists_rep_succ (w : ℤ) (x : (q.quotientTower w).lim) :
    ∃ g : G w,
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) (n + 1) (x.val (n + 1)) =
        Submodule.Quotient.mk g ∧
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n (x.val n) =
        Submodule.Quotient.mk g := by
  obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep q (n + 1) w x
  refine ⟨g, hg, ?_⟩
  rw [← q.degreewise_inverse_limits.1 w x n, hg, q.transition_mk]

/-- The value of the level lift of `f` on a degree-`w` element represented at level `n` by `g`. -/
theorem degreewiseCompletionLevelLift_of {N : Type w} [AddCommGroup N] [Module R N]
    (f : P →ₗ[R] N) (hf : ∀ x ∈ J n, f x = 0)
    (w : ℤ) (x : (q.quotientTower w).lim) (g : G w)
    (hg : TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n (x.val n) =
      Submodule.Quotient.mk g) :
    degreewiseCompletionLevelLift q n f hf (degreewiseCompletionOf q w x) = f g := by
  have hx : x.val n = TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n g := by
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n).injective
    rw [hg, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  have h1 : degreewiseCompletionLevelLift q n f hf (degreewiseCompletionOf q w x) =
      TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n (f ∘ₗ (G w).subtype)
        (fun y hy => hf y ((q.kernel_iff w n y).mp hy)) ((q.quotientTower w).limπ n x) :=
    DirectSum.toModule_lof (M := fun u => ↥((q.quotientTower u).lim)) (N := N)
      (φ := fun w => TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) n
        (f ∘ₗ (G w).subtype) (fun y hy => hf y ((q.kernel_iff w n y).mp hy)) ∘ₗ
          (q.quotientTower w).limπ n) R w x
  refine h1.trans ?_
  have h2 : (q.quotientTower w).limπ n x = x.val n := by simp
  rw [h2, hx]
  exact TauCeti.ModuleTower.quotientsLift_quotientsπ _ _ _ _ _ _




end HodgeAtoms
