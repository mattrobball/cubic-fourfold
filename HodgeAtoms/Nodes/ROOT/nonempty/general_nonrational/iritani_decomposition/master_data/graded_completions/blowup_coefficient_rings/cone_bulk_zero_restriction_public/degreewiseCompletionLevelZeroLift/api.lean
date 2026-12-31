module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.degreewiseCompletionLevelZeroLift
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelLift_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionLevelAlgHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.degreewiseCompletionLevelLift_continuous
public import Mathlib.Topology.Basic

@[expose] public section

open scoped TensorProduct DirectSum

universe u v w'

namespace HodgeAtoms


/-- The level-`0` lift of `f` restricts to `f` along the canonical map from `P`. -/
theorem degreewiseCompletionLevelZeroLift_canonicalMap
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {N : Type w'} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N) (hf : ∀ x ∈ J 0, f x = 0)
    (x : P) :
    degreewiseCompletionLevelZeroLift q f hf (degreewiseCompletionCanonicalMap q x) = f x := by
  classical
  obtain ⟨y, rfl⟩ := q.internal.2 x
  induction y using DirectSum.induction_on with
  | zero => simp
  | of w g =>
    rw [DirectSum.coeAddMonoidHom_of]
    have heG : (LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).symm (g : P) =
        DirectSum.lof R ℤ (fun u => G u) w g := by
      rw [LinearEquiv.symm_apply_eq, DirectSum.lof_eq_of]
      change (g : P) = DirectSum.coeLinearMap G (DirectSum.of (fun u => G u) w g)
      rw [DirectSum.coeLinearMap_of]
    have h1 : degreewiseCompletionCanonicalMap q (g : P) =
        DirectSum.lof R ℤ (fun u => (q.quotientTower u).lim) w
          (TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w) g) := by
      change DirectSum.lmap _
        ((LinearEquiv.ofBijective (DirectSum.coeLinearMap G) q.internal).symm (g : P)) = _
      rw [heG, DirectSum.lof_eq_of, DirectSum.lmap_of]
      rfl
    rw [h1, degreewiseCompletionLevelZeroLift]
    erw [DirectSum.toModule_lof]
    change TauCeti.ModuleTower.quotientsLift (K w) (q.kernel_antitone w) 0 _ _
      (((TauCeti.ModuleTower.quotients (K w) (q.kernel_antitone w)).limπ 0 ∘ₗ
        TauCeti.ModuleTower.toLimQuotients (K w) (q.kernel_antitone w)) g) = _
    rw [TauCeti.ModuleTower.limπ_comp_toLimQuotients]
    exact TauCeti.ModuleTower.quotientsLift_quotientsπ _ _ _ _ _ _
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The level-`0` lift of an algebra map `f` vanishing on `J 0` is multiplicative. -/
theorem degreewiseCompletionLevelZeroLift_mul
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {N : Type w'} [Ring N] [Algebra R N] (f : P →ₐ[R] N) (hf : ∀ x ∈ J 0, f x = 0)
    (x y : degreewiseBulkCoordinateCompletion q) :
    degreewiseCompletionLevelZeroLift q f.toLinearMap hf (x * y) =
      degreewiseCompletionLevelZeroLift q f.toLinearMap hf x *
        degreewiseCompletionLevelZeroLift q f.toLinearMap hf y :=
  degreewiseCompletionLevelLift_mul q 0 f hf x y

/-- The level-`0` lift of `f` vanishes on an element all of whose degree components vanish
at level `0`: the zero representatives compute the lift by
`degreewiseCompletionLevelLift_eq_sum_rep`. -/
theorem degreewiseCompletionLevelZeroLift_eq_zero_of_limπ
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {N : Type w'} [AddCommGroup N] [Module R N] (f : P →ₗ[R] N) (hf : ∀ x ∈ J 0, f x = 0)
    (x : degreewiseBulkCoordinateCompletion q)
    (hx : ∀ w : ℤ, (q.quotientTower w).limπ 0 (degreewiseCompletionComponent q x w) = 0) :
    degreewiseCompletionLevelZeroLift q f hf x = 0 := by
  classical
  have hr : ∀ w : ℤ,
      TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) 0
          ((degreewiseCompletionComponent q x w).val 0) =
        Submodule.Quotient.mk (0 : G w) := by
    intro w
    have hw := hx w
    rw [TauCeti.ModuleTower.limπ_apply] at hw
    have h := congrArg
      (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) 0) hw
    rw [h]
    exact (map_zero _).trans (Submodule.Quotient.mk_zero _).symm
  rw [degreewiseCompletionLevelZeroLift]
  rw [degreewiseCompletionLevelLift_eq_sum_rep q x (fun w => (0 : G w)) hr
    (le_refl 0) f hf]
  simp

/-- The level-`0` lift of a linear map `L` that is the linear map underlying an
algebra map and vanishes on `J 0` underlies a continuous algebra hom from the
degreewise completion (with its filtration topology) to the target with the
discrete topology. -/
@[blueprint "degreewise_completion_level_zero_lift_continuous_alg_hom"]
theorem degreewiseCompletionLevelZeroLift_exists_continuousAlgHom
    {R : Type v} [CommRing R] {P : Type u} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ a b (x : G a) (y : G b), (x : P) * (y : P) ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {N : Type w'} [Ring N] [Algebra R N] (L : P →ₗ[R] N)
    (hLexist : ∃ f : P →ₐ[R] N, f.toLinearMap = L)
    (hL : ∀ x ∈ J 0, L x = 0) :
    ∃ E : degreewiseBulkCoordinateCompletion q →ₐ[R] N,
      (∀ x, E x = degreewiseCompletionLevelZeroLift q L hL x) ∧
        @Continuous (degreewiseBulkCoordinateCompletion q) N
          (degreewiseCompletionTopology q) ⊥ E := by
  obtain ⟨f, rfl⟩ := hLexist
  exact ⟨degreewiseCompletionLevelAlgHom q 0 f hL, fun x => rfl,
    degreewiseCompletionLevelLift_continuous q 0 f.toLinearMap hL⟩

end HodgeAtoms

namespace HodgeAtoms.BlowupCoefficientRings





end HodgeAtoms.BlowupCoefficientRings
