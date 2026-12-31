module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_cycle_class
import all HodgeAtoms.Nodes.change.localized_trivial_action_betti_cycle_class
import Mathlib.Algebra.DirectSum.Module

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
variable {A : Type} [CommRing A] [Algebra ℚ A]

local notation "Hloc(" M ")" =>
  DirectSum ℕ (fun v => A ⊗[ℚ] (Homology ℚ (complexAlgebraicSpaceRealization.obj M) v : Type))

variable (r : ℕ) (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
variable (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
variable {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
variable (hcoarse : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
variable (coefficients : Localization (equivariantChowDenominators.{0} r) →+* A)

/-- Character substitution intertwines localized Chow multiplication with
the scalar action in the homology of the coarse space. -/
theorem localizedTrivialActionBettiCycleClass_smul
    (a : Localization (equivariantChowDenominators.{0} r))
    (x : LocalizedEquivariantChow (trivialEquivariantDMStack G hG r)) :
    localizedTrivialActionBettiCycleClass r G hG hproper π hcoarse coefficients (a • x) =
      coefficients a • localizedTrivialActionBettiCycleClass r G hG hproper π hcoarse coefficients x :=
  (localizedTrivialActionBettiCycleClass_existsUnique r G hG hproper π hcoarse coefficients).exists.choose_spec.1 a x

end HodgeAtoms.Stack

namespace HodgeAtoms
open scoped Classical
local notation "Laur" => LaurentPolynomial ℂ

/-- The product of the evaluation classes defines a Laurent-linear functional
on the direct sum of the localized homology groups. -/
theorem bigJFixed_component_linear (M : TopCat.{0})
    (p : Polynomial (OrdinaryCohomologyRing M ℂ)) :
    ∃ P : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ M v : Type)) →ₗ[Laur] Laur,
      ∀ z, P z = bigJFixed_componentScalar M z p := by
  let h (v l : ℕ) := ((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
    (mixedKroneckerPairing ℂ M v ((p.coeff l) v))
  let f (v l : ℕ) := TensorProduct.lift ((LinearMap.mul ℚ Laur).compl₂ (h v l))
  have hs (v l : ℕ) (a : Laur) (x : Laur ⊗[ℚ] (Homology ℚ M v : Type)) :
      f v l (a • x) = a * f v l x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, mul_add]
    | tmul b y =>
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      change a * b * h v l y = a * (b * h v l y)
      exact mul_assoc _ _ _
  let g (v : ℕ) : Laur ⊗[ℚ] (Homology ℚ M v : Type) →ₗ[Laur] Laur :=
    { toFun := fun x => ∑ l ∈ p.support, LaurentPolynomial.T (l : ℤ) * f v l x
      map_add' := by intros; simp only [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        simp only [hs, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _ }
  refine ⟨DirectSum.toModule Laur ℕ Laur g, fun z => ?_⟩
  conv_lhs => rw [← DirectSum.sum_support_of z, map_sum]
  unfold bigJFixed_componentScalar
  refine Finset.sum_congr rfl fun v _ => ?_
  exact DirectSum.toModule_lof Laur (φ := g) v (z v)

/-- The component scalar vanishes when the localized Betti class is supported
in even homology degrees and every polynomial coefficient vanishes in even
degrees. -/
theorem bigJFixed_componentScalar_eq_zero_of (M : TopCat.{0})
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ M v : Type)))
    (p : Polynomial (OrdinaryCohomologyRing M ℂ))
    (hz : ∀ v, Odd v → z v = 0)
    (hp : ∀ (v l : ℕ), Even v → (p.coeff l) v = 0) :
    bigJFixed_componentScalar M z p = 0 := by
  unfold bigJFixed_componentScalar
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : Odd v
  · rw [hz v hv]
    simp
  · have hev : Even v := Nat.not_odd_iff_even.mp hv
    apply Finset.sum_eq_zero
    intro l _
    have hh : ((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
        (mixedKroneckerPairing ℂ M v ((p.coeff l) v)) = 0 := by
      rw [hp v l hev, map_zero, LinearMap.comp_zero]
    show LaurentPolynomial.T (l : ℤ) * TensorProduct.lift
        ((LinearMap.mul ℚ Laur).compl₂
          (((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
            (mixedKroneckerPairing ℂ M v ((p.coeff l) v)))) (z v) = 0
    rw [hh]
    have hlift0 : TensorProduct.lift
        ((LinearMap.mul ℚ Laur).compl₂ (0 : (Homology ℚ M v : Type) →ₗ[ℚ] Laur)) (z v) = 0 := by
      induction (z v) using TensorProduct.inductionOn with
      | tmul a y =>
        rw [TensorProduct.lift.tmul]
        simp [LinearMap.compl₂_apply]
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    rw [hlift0, mul_zero]

end HodgeAtoms
