module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.degreewiseLimitIn
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api

public section

open scoped DirectSum TensorProduct

namespace HodgeAtoms

/-- A linear map on a graded algebra underlying quotient-component-product data, shifting
degree by `c` and preserving every filtration ideal, induces quotient maps at every level,
a compatible map on each inverse-limit tower, and a linear map on the degreewise completion
reindexing degree `w` to `w + c`, with the stated component formulas. -/
@[blueprint "degreewise_scalar_shift"]
theorem degreewiseCompletion_scalarShift_exists
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G' : ℤ → Submodule R P} {K' : ∀ w : ℤ, ℕ → Submodule R (G' w)} {J' : ℕ → Ideal P}
    {alg' : ∀ a : R, algebraMap R P a ∈ G' 0}
    {hmul' : ∀ u v (x : G' u) (y : G' v), (x : P) * y ∈ G' (u + v)}
    (Q' : QuotientComponentProductData G' K' J' alg' hmul') (Ψ' : P →ₗ[R] P) (c : ℤ)
    (hgrade' : ∀ (w : ℤ) (x : P), x ∈ G' w → Ψ' x ∈ G' (w + c))
    (hJ' : ∀ (n : ℕ) (x : P), x ∈ J' n → Ψ' x ∈ J' n) :
    ∃ (ψq' : ∀ (w : ℤ) (n : ℕ), (Q'.quotientTower w).obj (Opposite.op n) →ₗ[R]
        (Q'.quotientTower (w + c)).obj (Opposite.op n))
      (limMap' : ∀ w : ℤ, (Q'.quotientTower w).lim →ₗ[R] (Q'.quotientTower (w + c)).lim)
      (Φ' : degreewiseBulkCoordinateCompletion Q' →ₗ[R] degreewiseBulkCoordinateCompletion Q'),
      (∀ (w : ℤ) (n : ℕ) (x : G' w),
        ψq' w n (TauCeti.ModuleTower.quotientsπ (K' w) (Q'.kernel_antitone w) n x) =
          TauCeti.ModuleTower.quotientsπ (K' (w + c)) (Q'.kernel_antitone (w + c)) n
            ⟨Ψ' (x : P), hgrade' w (x : P) x.2⟩) ∧
      (∀ (w : ℤ) (n : ℕ) (t : (Q'.quotientTower w).lim),
        (Q'.quotientTower (w + c)).limπ n (limMap' w t) =
          ψq' w n ((Q'.quotientTower w).limπ n t)) ∧
      (∀ (w : ℤ) (t : (Q'.quotientTower w).lim),
        Φ' (degreewiseCompletionOf Q' w t) =
          degreewiseCompletionOf Q' (w + c) (limMap' w t)) ∧
      (∀ (x : degreewiseBulkCoordinateCompletion Q') (w : ℤ),
        degreewiseCompletionComponent Q' (Φ' x) (w + c) =
          limMap' w (degreewiseCompletionComponent Q' x w)) := by
  classical
  let Ψw' : ∀ w : ℤ, G' w →ₗ[R] G' (w + c) :=
    fun w => LinearMap.codRestrict (G' (w + c)) (Ψ' ∘ₗ (G' w).subtype)
      (fun x => hgrade' w (x : P) x.2)
  let ψq' : ∀ (w : ℤ) (n : ℕ), (Q'.quotientTower w).obj (Opposite.op n) →ₗ[R]
      (Q'.quotientTower (w + c)).obj (Opposite.op n) :=
    fun w n => TauCeti.ModuleTower.quotientsLift (K' w) (Q'.kernel_antitone w) n
      ((TauCeti.ModuleTower.quotientsπ (K' (w + c)) (Q'.kernel_antitone (w + c)) n) ∘ₗ Ψw' w)
      (by
        intro x hx
        rw [LinearMap.mem_ker]
        have hxJ := (Q'.kernel_iff w n x).mp hx
        have hmem : Ψw' w x ∈ K' (w + c) n :=
          (Q'.kernel_iff (w + c) n (Ψw' w x)).mpr (hJ' n (x : P) hxJ)
        exact (TauCeti.ModuleTower.quotientsπ_eq_zero_iff (K' (w + c))
          (Q'.kernel_antitone (w + c))).mpr hmem)
  have hψqπ' : ∀ (w : ℤ) (n : ℕ) (x : G' w),
      ψq' w n (TauCeti.ModuleTower.quotientsπ (K' w) (Q'.kernel_antitone w) n x) =
        TauCeti.ModuleTower.quotientsπ (K' (w + c)) (Q'.kernel_antitone (w + c)) n
          ⟨Ψ' (x : P), hgrade' w (x : P) x.2⟩ := by
    intro w n x
    exact TauCeti.ModuleTower.quotientsLift_quotientsπ _ _ _ _ _ _
  have hψtrans' : ∀ (w : ℤ) (n : ℕ),
      (Q'.quotientTower (w + c)).transition n ∘ₗ ψq' w (n + 1) =
        ψq' w n ∘ₗ (Q'.quotientTower w).transition n := by
    intro w n
    refine TauCeti.ModuleTower.quotients_hom_ext (K' w) (Q'.kernel_antitone w) ?_
    ext x
    show (TauCeti.ModuleTower.quotients (K' (w + c)) (Q'.kernel_antitone (w + c))).transition n
        (ψq' w (n + 1) (TauCeti.ModuleTower.quotientsπ (K' w) (Q'.kernel_antitone w) (n + 1) x)) =
      ψq' w n ((TauCeti.ModuleTower.quotients (K' w) (Q'.kernel_antitone w)).transition n
        (TauCeti.ModuleTower.quotientsπ (K' w) (Q'.kernel_antitone w) (n + 1) x))
    rw [hψqπ', TauCeti.ModuleTower.transition_quotientsπ,
      TauCeti.ModuleTower.transition_quotientsπ, hψqπ']
  have hcompat' : ∀ (w : ℤ) (n : ℕ),
      (Q'.quotientTower (w + c)).transition n ∘ₗ
          (ψq' w (n + 1) ∘ₗ (Q'.quotientTower w).limπ (n + 1)) =
        ψq' w n ∘ₗ (Q'.quotientTower w).limπ n := by
    intro w n
    ext t
    show (Q'.quotientTower (w + c)).transition n
        (ψq' w (n + 1) ((Q'.quotientTower w).limπ (n + 1) t)) =
      ψq' w n ((Q'.quotientTower w).limπ n t)
    have key : (Q'.quotientTower (w + c)).transition n
        (ψq' w (n + 1) ((Q'.quotientTower w).limπ (n + 1) t)) =
      ψq' w n ((Q'.quotientTower w).transition n ((Q'.quotientTower w).limπ (n + 1) t)) :=
      LinearMap.congr_fun (hψtrans' w n) _
    have h2 : (Q'.quotientTower w).transition n ((Q'.quotientTower w).limπ (n + 1) t) =
        (Q'.quotientTower w).limπ n t :=
      LinearMap.congr_fun ((Q'.quotientTower w).transition_comp_limπ n) t
    rw [key, h2]
  let limMap' : ∀ w : ℤ, (Q'.quotientTower w).lim →ₗ[R] (Q'.quotientTower (w + c)).lim :=
    fun w => (Q'.quotientTower (w + c)).limLift
      (fun n => ψq' w n ∘ₗ (Q'.quotientTower w).limπ n) (hcompat' w)
  have hlimMapπ' : ∀ (w : ℤ) (n : ℕ) (t : (Q'.quotientTower w).lim),
      (Q'.quotientTower (w + c)).limπ n (limMap' w t) =
        ψq' w n ((Q'.quotientTower w).limπ n t) := by
    intro w n t
    exact LinearMap.congr_fun
      ((Q'.quotientTower (w + c)).limπ_comp_limLift
        (fun n => ψq' w n ∘ₗ (Q'.quotientTower w).limπ n) (hcompat' w) n) t
  let Φ' : degreewiseBulkCoordinateCompletion Q' →ₗ[R] degreewiseBulkCoordinateCompletion Q' :=
    DirectSum.toModule R ℤ _ (fun w => degreewiseCompletionOf Q' (w + c) ∘ₗ limMap' w)
  have hΦof' : ∀ (w : ℤ) (t : (Q'.quotientTower w).lim),
      Φ' (degreewiseCompletionOf Q' w t) =
        degreewiseCompletionOf Q' (w + c) (limMap' w t) := by
    intro w t
    exact DirectSum.toModule_lof (M := fun u => ↥((Q'.quotientTower u).lim))
      (N := ↑(degreewiseBulkCoordinateCompletion Q'))
      (φ := fun w => degreewiseCompletionOf Q' (w + c) ∘ₗ limMap' w) R w t
  have hcomp_self' : ∀ (u : ℤ) (t : (Q'.quotientTower u).lim),
      degreewiseCompletionComponent Q' (degreewiseCompletionOf Q' u t) u = t := by
    intro u t
    rw [degreewiseCompletionComponent_eq_apply]
    show ((DirectSum.lof R ℤ (fun u => ↥((Q'.quotientTower u).lim)) u) t) u = t
    rw [DirectSum.lof_eq_of, DirectSum.of_apply]
    exact dite_eq_left rfl
  have hcomp_ne' : ∀ (u v : ℤ) (t : (Q'.quotientTower u).lim), v ≠ u →
      degreewiseCompletionComponent Q' (degreewiseCompletionOf Q' u t) v = 0 := by
    intro u v t hv
    rw [degreewiseCompletionComponent_eq_apply]
    show ((DirectSum.lof R ℤ (fun u => ↥((Q'.quotientTower u).lim)) u) t) v = 0
    rw [DirectSum.lof_eq_of, DirectSum.of_apply]
    exact dite_eq_right (Ne.symm hv)
  have hcomp_zero' : ∀ w : ℤ,
      degreewiseCompletionComponent Q' (0 : degreewiseBulkCoordinateCompletion Q') w = 0 := by
    intro w
    rw [degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.zero_apply w
  have hcomp_add' : ∀ (a b : degreewiseBulkCoordinateCompletion Q') (w : ℤ),
      degreewiseCompletionComponent Q' (a + b) w =
        degreewiseCompletionComponent Q' a w + degreewiseCompletionComponent Q' b w := by
    intro a b w
    rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionComponent_eq_apply,
      degreewiseCompletionComponent_eq_apply]
    exact DFinsupp.add_apply _ _ _
  have hcomp' : ∀ (x : degreewiseBulkCoordinateCompletion Q') (w : ℤ),
      degreewiseCompletionComponent Q' (Φ' x) (w + c) =
        limMap' w (degreewiseCompletionComponent Q' x w) := by
    intro x
    induction x using degreewiseCompletion_induction Q' with
    | h0 =>
      intro w
      rw [map_zero, hcomp_zero', hcomp_zero', map_zero]
    | hadd a b ha hb =>
      intro w
      rw [map_add, hcomp_add', hcomp_add', ha w, hb w, map_add]
    | hof u t =>
      intro w
      rw [hΦof']
      by_cases h : u = w
      · subst h
        rw [hcomp_self', hcomp_self']
      · rw [hcomp_ne' (u + c) (w + c) (limMap' u t) (by omega),
          hcomp_ne' u w t (Ne.symm h), map_zero]
  exact ⟨ψq', limMap', Φ', hψqπ', hlimMapπ', hΦof', hcomp'⟩

end HodgeAtoms
