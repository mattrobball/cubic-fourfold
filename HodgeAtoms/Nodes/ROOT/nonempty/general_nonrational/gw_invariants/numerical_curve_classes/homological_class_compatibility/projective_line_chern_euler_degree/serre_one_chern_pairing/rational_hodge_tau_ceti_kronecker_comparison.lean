module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import HodgeConjecture.Lemmas.Algebra.Homology.LinearDualNaturality

@[expose] public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

universe u

/-- The HodgeConjecture cohomology-to-dual-homology evaluation over a field agrees with Tau
Ceti's Kronecker evaluation after the cochain model comparison. -/
@[blueprint "rational_hodge_tau_ceti_kronecker_comparison"]
theorem rationalHodgeTauCetiKroneckerComparison {K : Type u} [Field K] (T : TopCat.{u}) (n : ℕ)
    (a : Cohomology K T n) (z : Homology K T n) :
    cohomologyEquivDualHomology K T n a z =
      (T.singularKronecker K n
        ((HodgeAtoms.cochainModelComparison K T n).hom a)).hom z := by
  let C := T.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)
  let S := (SingularChainComplex K T).sc n
  let a' : C.homology n := (HodgeAtoms.cochainModelComparison K T n).hom a
  obtain ⟨φ, hφ⟩ := (C.sc n).moduleCatHomologyClass_surjective a'
  obtain ⟨x, hx⟩ := S.moduleCatHomologyClass_surjective z
  have ha : a = (HomologicalComplex.homologyMap (bettiHcCochainIso K T).hom n).hom a' := by
    have hcomp : (HodgeAtoms.cochainModelComparison K T n).hom ≫
        (HodgeAtoms.cochainModelComparison K T n).inv = 𝟙 _ :=
      Iso.hom_inv_id (HodgeAtoms.cochainModelComparison K T n)
    exact (ConcreteCategory.congr_hom hcomp a).symm
  have hRHS :
      (T.singularKronecker K n a').hom z = (φ.1).hom x.1 := by
    have ha' : a' = (C.homologyπ n).hom ((C.sc n).moduleCatCyclesIso.inv.hom φ) := by
      rw [← hφ]
      rfl
    have hz' : z = ((SingularChainComplex K T).homologyπ n).hom (S.moduleCatCyclesIso.inv.hom x) := by
      rw [← hx]
      rfl
    rw [ha', hz']
    have hK := ConcreteCategory.congr_hom
      (TopCat.singularKronecker_homologyπ (R := ModuleCat.of K K) (M := ModuleCat.of K K)
        T K n ((C.sc n).moduleCatCyclesIso.inv.hom φ))
      (S.moduleCatCyclesIso.inv.hom x)
    have hφi : (C.iCycles n).hom ((C.sc n).moduleCatCyclesIso.inv.hom φ) = φ.1 :=
      ConcreteCategory.congr_hom (C.sc n).moduleCatCyclesIso_inv_iCycles φ
    have hxi : ((SingularChainComplex K T).iCycles n).hom (S.moduleCatCyclesIso.inv.hom x) = x.1 :=
      ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles x
    refine hK.trans ?_
    change ((C.iCycles n).hom ((C.sc n).moduleCatCyclesIso.inv.hom φ)).hom
        (((SingularChainComplex K T).iCycles n).hom (S.moduleCatCyclesIso.inv.hom x)) =
      (φ.1).hom x.1
    rw [hφi, hxi]
  have hLHS :
      cohomologyEquivDualHomology K T n a z = (φ.1).hom x.1 := by
    rw [ha, ← hφ, ← hx]
    dsimp [cohomologyEquivDualHomology, HomologicalComplex.linearDualHomologyEquiv]
    change S.linearDualHomologyEquiv
        ((ShortComplex.homologyMap (HomologicalComplex.linearDualCochainComplexScIso
            (SingularChainComplex K T) n).hom).hom
          ((ShortComplex.homologyMap
            (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} K) (ComplexShape.up ℕ) n |>.map
              (bettiHcCochainIso K T).hom)).hom ((C.sc n).moduleCatHomologyClass φ)))
        (S.moduleCatHomologyClass x) = (φ.1).hom x.1
    rw [ShortComplex.moduleCatHomologyClass_naturality,
      ShortComplex.moduleCatHomologyClass_naturality]
    exact ShortComplex.linearDualHomologyEquiv_class_apply_class S _ x
  exact hLHS.trans hRHS.symm

end HodgeAtoms
