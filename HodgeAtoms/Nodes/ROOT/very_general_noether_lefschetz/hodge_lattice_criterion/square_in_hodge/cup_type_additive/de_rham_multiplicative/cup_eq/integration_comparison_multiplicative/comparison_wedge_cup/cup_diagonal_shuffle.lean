module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
public import TauCeti.Algebra.Homology.Monoidal.Cup
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Basic.Complex.Basic
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.Basic

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Step 4 of assessment #174: for a simplicial set `K`, cocycles `a` and `b` on `K`
and a cocycle `z` on `K ⊗ K` whose precomposition with the shuffle map is the tensor
cochain of `a` and `b`, the pullback of the class of `z` along the diagonal chain map
is the cup product of the classes of `a` and `b` along the diagonal followed by the
Alexander--Whitney map. -/
theorem cup_eq_diagonal_of_shuffle (K : SSet.{0}) (p q : ℕ)
    (a : ((K.chainComplex (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ
      (ModuleCat.of ℂ ℂ)).cycles p)
    (b : ((K.chainComplex (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ
      (ModuleCat.of ℂ ℂ)).cycles q)
    (z : (((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
      (ModuleCat.of ℂ ℂ)).cycles (p + q))
    (hz : (SSet.shuffle K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).f (p + q) ≫
        (((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).iCycles (p + q) z =
      TauCeti.ChainComplex.tensorCochain
        (A := K.chainComplex (ModuleCat.of ℂ ℂ)) (B := K.chainComplex (ModuleCat.of ℂ ℂ))
        (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ) (P := ModuleCat.of ℂ ℂ)
        (λ_ (ModuleCat.of ℂ ℂ)).hom
        (((K.chainComplex (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).iCycles p a)
        (((K.chainComplex (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).iCycles q b) (p + q)) :
    HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
          (SSet.chainComplexMap
            (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).op) (p + q)
        ((((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ (p + q) z) =
      TauCeti.ChainComplex.cup ℂ
        (SSet.chainComplexMap
            (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
          SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ))
        (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
        (((K.chainComplex (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ p a)
        (((K.chainComplex (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ q b) := by
  have hEZ := (SSet.alexanderWhitneyShuffleHomotopy K K (ModuleCat.of ℂ ℂ)
    (ModuleCat.of ℂ ℂ)).compLeft
    (SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
      ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)))
  rw [Category.comp_id] at hEZ
  have hhom := (hEZ.linearYonedaFunctorMap ℂ (ModuleCat.of ℂ ℂ)).homologyMap_eq (p + q)
  have hcyc : HomologicalComplex.cyclesMap
        (K := (((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)))
        (L := ((K.chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)))
        (((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
          ((SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) ≫
            SSet.shuffle K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).op))) (p + q) z =
      TauCeti.ChainComplex.cupCycles (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) ℂ
        (SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
          SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ))
        (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl a b := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    rw [TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply,
      TauCeti.ChainComplex.iCycles_cupCycles, TauCeti.ChainComplex.cupCochain_apply]
    simp only [HomologicalComplex.comp_f, Category.assoc]
    rw [hz]
  have h1 : TauCeti.ChainComplex.cup ℂ
        (SSet.chainComplexMap
            (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
          SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ))
        (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl
        (((K.chainComplex (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ p a)
        (((K.chainComplex (ModuleCat.of ℂ ℂ)).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ q b) =
      (((K.chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
        (ModuleCat.of ℂ ℂ)).homologyπ (p + q)
        (TauCeti.ChainComplex.cupCycles (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) ℂ
          (SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ))
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl a b)) :=
    TauCeti.ChainComplex.cup_homologyπ _ _ p q (p + q) rfl a b
  have h2 : (((K.chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
        (ModuleCat.of ℂ ℂ)).homologyπ (p + q)
        (TauCeti.ChainComplex.cupCycles (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) ℂ
          (SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ))
          (λ_ (ModuleCat.of ℂ ℂ)).hom p q (p + q) rfl a b)) =
      (((K.chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
        (ModuleCat.of ℂ ℂ)).homologyπ (p + q)
        (HomologicalComplex.cyclesMap
          (K := (((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
            (ModuleCat.of ℂ ℂ)))
          (L := ((K.chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
            (ModuleCat.of ℂ ℂ)))
          (((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
            ((SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
              SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) ≫
              SSet.shuffle K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).op))) (p + q) z)) :=
    congrArg _ hcyc.symm
  have h3 : HomologicalComplex.homologyMap
        (((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
          ((SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) ≫
            SSet.shuffle K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).op))) (p + q)
        ((((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ (p + q) z) =
      (((K.chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
        (ModuleCat.of ℂ ℂ)).homologyπ (p + q)
        (HomologicalComplex.cyclesMap
          (K := (((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
            (ModuleCat.of ℂ ℂ)))
          (L := ((K.chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
            (ModuleCat.of ℂ ℂ)))
          (((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
            ((SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
              SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) ≫
              SSet.shuffle K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).op))) (p + q) z)) :=
    TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply _ (p + q) z
  have h4 : HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
          ((SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
              ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            SSet.alexanderWhitney K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) ≫
            SSet.shuffle K K (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).op)) (p + q)
        ((((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ (p + q) z) =
      HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor ℂ (ModuleCat.of ℂ ℂ)).map
          (SSet.chainComplexMap (CategoryTheory.CartesianMonoidalCategory.lift (𝟙 K) (𝟙 K))
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).op) (p + q)
        ((((K ⊗ K).chainComplex ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).linearYonedaObj ℂ
          (ModuleCat.of ℂ ℂ)).homologyπ (p + q) z) :=
    ConcreteCategory.congr_hom hhom _
  exact (h4.symm.trans h3).trans (h2.symm.trans h1.symm)

end HodgeAtoms
