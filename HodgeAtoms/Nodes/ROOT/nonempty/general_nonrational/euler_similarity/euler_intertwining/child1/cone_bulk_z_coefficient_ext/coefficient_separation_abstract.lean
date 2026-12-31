module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewiseCompletionLevelLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.level_lift_sum_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.representative_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.cofinal_graded_completion_map.truncations
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import TauCeti.Algebra.DirectSum.Internal

public section

open scoped TensorProduct DirectSum Classical

namespace HodgeAtoms

/-- If a family of linear tests detects membership in `J T` at levels up to `T + 2`, and the level
lifts of the tests up to that level vanish at `x`, then `x` vanishes at level `T` in every degree. -/
theorem degreewiseCompletion_limπ_eq_zero_of_levelLift_eq_zero
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (Q : QuotientComponentProductData G K J alg mul)
    {I : Type} {L : I → ℕ} {N : Type} [AddCommGroup N] [Module R N]
    (f : I → (P →ₗ[R] N)) (hf : ∀ i, ∀ y ∈ J (L i), f i y = 0) (T : ℕ)
    (htest : ∀ a : P, (∀ i, L i ≤ T + 2 → f i a = 0) → a ∈ J T)
    (x : degreewiseBulkCoordinateCompletion Q)
    (hx : ∀ i, L i ≤ T + 2 → degreewiseCompletionLevelLift Q (L i) (f i) (hf i) x = 0) (w : ℤ) :
    (Q.quotientTower w).limπ T (degreewiseCompletionComponent Q x w) = 0 := by
  have hrep_ex : ∀ w', ∃ g : G w',
      TauCeti.ModuleTower.quotientsObjEquiv (K w') (Q.kernel_antitone w') (T + 2)
        ((degreewiseCompletionComponent Q x w').val (T + 2)) = Submodule.Quotient.mk g :=
    fun w' => degreewiseCompletion_exists_rep Q (T + 2) w' (degreewiseCompletionComponent Q x w')
  choose r hr using hrep_ex
  let supp : Finset ℤ := (show ⨁ i : ℤ, ↥((Q.quotientTower i).lim) from x).support
  let A : P := ∑ w' ∈ supp, (r w' : P)
  have hAmem : A ∈ J T := by
    refine htest A (fun i hi => ?_)
    exact (degreewiseCompletionLevelLift_eq_sum_rep Q x r hr hi (f i) (hf i)).symm.trans (hx i hi)
  by_cases hw : w ∈ supp
  · letI : GradedAlgebra G :=
      { toDecomposition := Q.internal.chooseDecomposition
        one_mem := Q.one_mem
        mul_mem := fun {u v} _ _ hx hy => mul u v ⟨_, hx⟩ ⟨_, hy⟩ }
    have hmem : ((DirectSum.decompose G A w : G w) : P) ∈ J T :=
      (Ideal.IsHomogeneous.mem_iff G (Q.homogeneous T)).mp hAmem w
    have hdecomp : ((DirectSum.decompose G A w : G w) : P) = (r w : P) := by
      calc ((DirectSum.decompose G A w : G w) : P)
          = ∑ w' ∈ supp, ((DirectSum.decompose G (r w' : P) w : G w) : P) :=
            DirectSum.coe_decompose_sum G supp (fun w' => (r w' : P)) w
        _ = ((DirectSum.decompose G (r w : P) w : G w) : P) :=
            Finset.sum_eq_single w
              (fun b _ hbw => DirectSum.decompose_of_mem_ne G (r b).2 hbw)
              (fun hwnot => absurd hw hwnot)
        _ = (r w : P) := DirectSum.decompose_of_mem_same G (r w).2
    rw [hdecomp] at hmem
    have hrwT := Q.representative_compatibility w _ (Nat.le_add_right T 2) (r w) (hr w)
    have hrmem : r w ∈ K w T := (Q.kernel_iff w T (r w)).mpr hmem
    have hmk0 := (Submodule.Quotient.mk_eq_zero _).mpr hrmem
    have hlim : (Q.quotientTower w).limπ T (degreewiseCompletionComponent Q x w) =
        (degreewiseCompletionComponent Q x w).val T :=
      TauCeti.ModuleTower.limπ_apply _ T _
    rw [hlim]
    apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (Q.kernel_antitone w) T).injective
    rw [hrwT, hmk0]
    exact (map_zero _).symm
  · have hcomp : degreewiseCompletionComponent Q x w = 0 := by
      rw [degreewiseCompletionComponent_eq_apply]
      exact DFinsupp.notMem_support_iff.mp hw
    rw [hcomp, map_zero]

/-- Abstract coefficient separation: if a family of linear tests detects membership
in `J T` at levels up to `T + 2`, and values `g i` in the target equal both the level
lifts of the tests at `x` and `0`, then `x = 0`. -/
theorem coneBulkCoefficient_separation_abstract
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg : ∀ a : R, algebraMap R P a ∈ G 0}
    {mul : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (Q : QuotientComponentProductData G K J alg mul)
    {I : Type} {L : I → ℕ} {N : Type} [AddCommGroup N] [Module R N]
    (f : I → (P →ₗ[R] N)) (hf : ∀ i, ∀ y ∈ J (L i), f i y = 0)
    (htest : ∀ T (a : P), (∀ i, L i ≤ T + 2 → f i a = 0) → a ∈ J T)
    (x : degreewiseBulkCoordinateCompletion Q) {g : I → N}
    (heq : ∀ i, g i = degreewiseCompletionLevelLift Q (L i) (f i) (hf i) x)
    (hz : ∀ i, g i = 0) : x = 0 := by
  refine degreewiseCompletion_ext_of_limπ Q (x := x) (y := 0) ?_
  intro w T
  have hcomp0 : degreewiseCompletionComponent Q (0 : degreewiseBulkCoordinateCompletion Q) w = 0 := by
    rw [degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.zero_apply w
  rw [hcomp0, map_zero]
  exact degreewiseCompletion_limπ_eq_zero_of_levelLift_eq_zero Q f hf T (htest T) x
    (fun i _ => (heq i).symm.trans (hz i)) w

end HodgeAtoms
