module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.homology_pi_aux

public section

open CategoryTheory
open scoped Simplicial

namespace HodgeAtoms

/-- For a space `X` in universe `0`, a degree `k`, a commutative ring `K` in
`Type`, and a fixed lifted integral cocycle `z`, there is a plain `K` cocycle
representing the class obtained by the `Int.castRingHom K` coefficient change
followed by the homology of `singularCochainULiftIso K X`; its value on each
unit simplex is the cast of the value of `z` at `ULift.up 1` after `.down`. -/
@[blueprint "integral_cocycle_cast_simplex_values"]
theorem integralCocycleCastSimplexValues (X : TopCat.{0}) (k : ℕ) (K : Type)
    [CommRing K]
    (z : ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).cycles) :
    ∃ w : ((X.singularCochainComplex (ModuleCat.of K K) K
        (ModuleCat.of K K)).sc k).cycles,
      ((X.singularCochainComplex (ModuleCat.of K K) K
          (ModuleCat.of K K)).sc k).homologyπ.hom w =
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} K)
            (ComplexShape.up ℕ) k).mapIso (singularCochainULiftIso K X).1).hom
          (((singularCoefficientChange (Int.castRingHom K) X).1.2 k).hom
            (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
              (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).homologyπ.hom z))) ∧
      ∀ σ : (TopCat.toSSet.obj X) _⦋k⦌,
        (SSet.ιChainComplex (R := ModuleCat.of K K) (TopCat.toSSet.obj X) σ ≫
          (((X.singularCochainComplex (ModuleCat.of K K) K
            (ModuleCat.of K K)).sc k).iCycles.hom w)).hom 1 =
          (Int.castRingHom K)
            (((SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
              (TopCat.toSSet.obj X) σ ≫
              (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
                (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).iCycles.hom z)).hom
                  (ULift.up 1)).down) := by
  let DZ := X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ))
  let DKL := X.singularCochainComplex (ModuleCat.of K (ULift.{0} K)) K
    (ModuleCat.of K (ULift.{0} K))
  obtain ⟨zf, hf, ef⟩ := coefficientChange_homologyπ_aux (Int.castRingHom K) DZ DKL
    (singularCoefficientChange (Int.castRingHom K) X).1.1 k z
  have hfπ : ((singularCoefficientChange (Int.castRingHom K) X).1.2 k).hom
        ((DZ.sc k).homologyπ.hom z) = (DKL.sc k).homologyπ.hom zf := by
    rw [(singularCoefficientChange (Int.castRingHom K) X).2.2 k]
    exact ef
  refine ⟨(HomologicalComplex.cyclesMap (singularCochainULiftIso K X).1.hom k).hom zf, ?_, ?_⟩
  · have hnat := congrArg (fun g => g.hom zf)
      (HomologicalComplex.homologyπ_naturality (singularCochainULiftIso K X).1.hom k)
    simp only [ModuleCat.comp_apply] at hnat
    have hmap : (((HomologicalComplex.homologyFunctor (ModuleCat.{0} K)
        (ComplexShape.up ℕ) k).mapIso (singularCochainULiftIso K X).1).hom) =
        HomologicalComplex.homologyMap (singularCochainULiftIso K X).1.hom k := rfl
    rw [hmap, hfπ]
    exact hnat.symm
  · intro σ
    have hi : ((X.singularCochainComplex (ModuleCat.of K K) K
          (ModuleCat.of K K)).sc k).iCycles.hom
        ((HomologicalComplex.cyclesMap (singularCochainULiftIso K X).1.hom k).hom zf) =
        ((singularCochainULiftIso K X).1.hom.f k).hom ((DKL.sc k).iCycles.hom zf) := by
      have h := congrArg (fun g => g.hom zf)
        (HomologicalComplex.cyclesMap_i (singularCochainULiftIso K X).1.hom k)
      exact h
    have hU := (singularCochainULiftIso K X).2 k ((DKL.sc k).iCycles.hom zf) σ
    have hC := (singularCoefficientChange (Int.castRingHom K) X).2.1 k
      ((DZ.sc k).iCycles.hom z) σ
    rw [hi]
    exact hU.trans (by rw [hf]; exact hC)

end HodgeAtoms
