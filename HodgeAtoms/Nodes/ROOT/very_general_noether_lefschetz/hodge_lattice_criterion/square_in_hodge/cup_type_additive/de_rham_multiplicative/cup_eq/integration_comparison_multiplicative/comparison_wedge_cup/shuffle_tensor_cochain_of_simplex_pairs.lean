module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Cochain
public import Mathlib.Basic.Complex.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing

public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

/-- Algebraic reduction (step 3 of assessment #184): a cochain `z` on `K ⊗ L` whose values
on shuffle chains of simplex pairs agree with the product of the values of `a` and `b`
(and vanish off degree `p` in the first factor) satisfies `shuffle ≫ z = tensorCochain`. -/
@[blueprint "HodgeAtoms.shuffle_tensorCochain_of_simplex_pairs"]
theorem shuffle_tensorCochain_of_simplex_pairs (K L : SSet.{0}) (p q : ℕ)
    (a : (K.chainComplex (ModuleCat.of ℂ ℂ)).X p ⟶ ModuleCat.of ℂ ℂ)
    (b : (L.chainComplex (ModuleCat.of ℂ ℂ)).X q ⟶ ModuleCat.of ℂ ℂ)
    (z : ((K ⊗ L).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).X (p + q) ⟶
      ModuleCat.of ℂ ℂ)
    (h1 : ∀ (x : K _⦋p⦌) (y : L _⦋q⦌),
      SSet.shuffleChain ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) p q (p + q) rfl ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (p + q) ≫ z =
        ((K.ιChainComplex x ≫ a) ⊗ₘ (L.ιChainComplex y ≫ b)) ≫
          (λ_ (ModuleCat.of ℂ ℂ)).hom)
    (h2 : ∀ (i j : ℕ) (h : i + j = p + q) (x : K _⦋i⦌) (y : L _⦋j⦌), i ≠ p →
      SSet.shuffleChain ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) i j (p + q) h ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (p + q) ≫ z = 0) :
    (SSet.shuffle K L (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).f (p + q) ≫ z =
      TauCeti.ChainComplex.tensorCochain (λ_ (ModuleCat.of ℂ ℂ)).hom a b (p + q) := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun i j (h : i + j = p + q) ↦ ?_
  refine SSet.tensorChainComplexX_hom_ext fun x y ↦ ?_
  by_cases hi : i = p
  · subst hi
    have hj : j = q := by omega
    subst hj
    rw [SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc,
      TauCeti.ChainComplex.ιTensorObj_tensorCochain]
    conv_rhs => rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    exact h1 x y
  · rw [SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc, h2 i j h x y hi,
      TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left _ _ _ h hi]
    simp

end HodgeAtoms
