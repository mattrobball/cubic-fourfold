module

public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.MvPolynomial.Eval
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.MvPolynomial.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Setting some polynomial variables to zero does not change the coefficient at a monomial
in the other variables. -/
theorem mvPolynomial_coeff_aeval_discard {R E : Type*} [CommRing R] (p : E → Prop)
    [DecidablePred p] (J : E →₀ ℕ) (hJ : ∀ a ∈ J.support, ¬ p a) (f : MvPolynomial E R) :
    (MvPolynomial.aeval (fun a : E => if p a then 0 else (MvPolynomial.X a : MvPolynomial E R))
        f).coeff J = f.coeff J := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hf, hg]
  | monomial K r =>
    rw [MvPolynomial.aeval_monomial]
    by_cases hK : ∀ a ∈ K.support, ¬ p a
    · have hprod : (K.prod fun a n =>
          (if p a then 0 else MvPolynomial.X a : MvPolynomial E R) ^ n) =
          K.prod fun a n => (MvPolynomial.X a : MvPolynomial E R) ^ n :=
        Finsupp.prod_congr fun a ha => by rw [ite_eq_right (hK a ha)]
      rw [hprod, MvPolynomial.monomial_eq]
      rfl
    · push Not at hK
      obtain ⟨a, ha, hpa⟩ := hK
      have hzero : (K.prod fun a n =>
          (if p a then 0 else MvPolynomial.X a : MvPolynomial E R) ^ n) = 0 :=
        Finset.prod_eq_zero ha (by
          change (if p a then 0 else MvPolynomial.X a : MvPolynomial E R) ^ K a = 0
          rw [ite_eq_left hpa, zero_pow (Finsupp.mem_support_iff.mp ha)])
      have hne : K ≠ J := by
        rintro rfl
        exact hJ a ha hpa
      rw [hzero, mul_zero, MvPolynomial.coeff_monomial, ite_eq_right hne]
      rfl

/-- The coordinate of an exterior algebra element at the empty monomial is its scalar part. -/
theorem exteriorAlgebra_repr_empty {R O : Type*} [CommRing R] [LinearOrder O]
    (ω : ExteriorAlgebra R (O →₀ R)) :
    (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra.repr ω ∅ =
      ExteriorAlgebra.algebraMapInv ω := by
  classical
  let B := (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra
  suffices h : (Finsupp.lapply ∅).comp B.repr.toLinearMap =
      (ExteriorAlgebra.algebraMapInv (R := R) (M := O →₀ R)).toLinearMap from
    LinearMap.congr_fun h ω
  refine B.ext fun s => ?_
  change B.repr (B s) ∅ = ExteriorAlgebra.algebraMapInv (B s)
  rw [B.repr_self, ExteriorAlgebra.basis_apply]
  by_cases hs : s = ∅
  · subst hs
    rw [Finsupp.single_eq_same]
    exact ((congrArg _ (ExteriorAlgebra.ιMulti_zero_apply _)).trans (map_one _)).symm
  · rw [Finsupp.single_eq_of_ne (Ne.symm hs)]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr
      (Finset.ne_empty_iff_nonempty.mp hs))
    have key : ∀ (n : ℕ) (_ : n = m + 1) (v : Fin n → (O →₀ R)),
        ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ιMulti R n v) = 0 := by
      rintro n rfl v
      rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.prod_cons, map_mul,
        ExteriorAlgebra.algebraMapInv_ι, zero_mul]
    exact (key _ hm _).symm

/-- Setting some even and some odd variables of a super polynomial algebra to zero does not
change its coefficient at an even monomial in the other variables. -/
theorem superPoly_repr_map_discard {R E O : Type*} [CommRing R] [LinearOrder O]
    (p : E → Prop) [DecidablePred p] (κ : (O →₀ R) →ₗ[R] (O →₀ R))
    (J : E →₀ ℕ) (hJ : ∀ a ∈ J.support, ¬ p a)
    (x : MvPolynomial E R ⊗[R] ExteriorAlgebra R (O →₀ R)) :
    ((MvPolynomial.basisMonomials E R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra).repr
        (Algebra.TensorProduct.map
          (MvPolynomial.aeval (fun a : E => if p a then 0 else MvPolynomial.X a))
          (ExteriorAlgebra.map κ) x) (J, ∅) =
      ((MvPolynomial.basisMonomials E R).tensorProduct
        (Finsupp.basisSingleOne (R := R) (ι := O)).ExteriorAlgebra).repr x (J, ∅) := by
  have hinv : ∀ ω : ExteriorAlgebra R (O →₀ R),
      ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.map κ ω) =
        ExteriorAlgebra.algebraMapInv ω := by
    intro ω
    have h : (ExteriorAlgebra.algebraMapInv (R := R) (M := O →₀ R)).comp
        (ExteriorAlgebra.map κ) = ExteriorAlgebra.algebraMapInv := by
      apply ExteriorAlgebra.hom_ext
      refine LinearMap.ext fun v => ?_
      change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.map κ (ExteriorAlgebra.ι R v)) =
        ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι R v)
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.algebraMapInv_ι,
        ExteriorAlgebra.algebraMapInv_ι]
    exact DFunLike.congr_fun h ω
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hx, hy]
  | tmul f ω =>
    rw [Algebra.TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.tensorProduct_repr_tmul_apply, exteriorAlgebra_repr_empty,
      exteriorAlgebra_repr_empty, hinv, MvPolynomial.basisMonomials_repr_apply,
      MvPolynomial.basisMonomials_repr_apply, mvPolynomial_coeff_aeval_discard p J hJ]

end HodgeAtoms
