module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.AlgebraicTopology.Cohomology.RealImage

public section

open CategoryTheory
open scoped Simplicial

namespace HodgeAtoms

/-- For a space `X` in universe `0`, a degree `k`, a lifted integral cocycle `z` and a
plain real cocycle `w` agreeing with the cast of `z` on every unit simplex, the class of
`w` is the real image of the class of `z`. -/
@[blueprint "real_cocycle_represents_real_image"]
theorem realCocycleRepresentsRealImage (X : TopCat.{0}) (k : ℕ)
    (z : ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).cycles)
    (w : ((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
      (ModuleCat.of ℝ ℝ)).sc k).cycles)
    (hw : ∀ σ : (TopCat.toSSet.obj X) _⦋k⦌,
      (SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) (TopCat.toSSet.obj X) σ ≫
        (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom w)).hom 1 =
        (Int.castRingHom ℝ)
          (((SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ))
            (TopCat.toSSet.obj X) σ ≫
            (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
              (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).iCycles.hom z)).hom
                (ULift.up 1)).down)) :
    ((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
        (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom w =
      X.singularCohomologyRealImageAddMonoidHom k
        (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).homologyπ.hom z) := by
  have hRHS : (X.singularCohomologyIntChainsIso ℝ k).hom
      (X.singularCohomologyRealImageAddMonoidHom k
        (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).homologyπ.hom z)) =
      (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℝ)).homologyπ k
        (HomologicalComplex.cyclesMap
          (ChainComplex.linearYonedaObjMap ℤ
            ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)))
            TauCeti.intToRealCoeff) k z) := by
    rw [TopCat.singularCohomologyRealImageAddMonoidHom_apply,
      ← ModuleCat.comp_apply,
      TopCat.singularCohomologyRealImage_comp_singularCohomologyIntChainsIso_hom]
    exact TopCat.singularCohomologyValueMap_homologyπ X _ ℤ TauCeti.intToRealCoeff k z
  have hcyc : HomologicalComplex.cyclesMap
        (X.singularCochainComplexIntChainsIso ℝ).hom k
        ((((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℝ))).inv w) =
      HomologicalComplex.cyclesMap
        (ChainComplex.linearYonedaObjMap ℤ
          ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)))
          TauCeti.intToRealCoeff) k z := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    change ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℝ)).sc k).iCycles.hom
        (HomologicalComplex.cyclesMap (X.singularCochainComplexIntChainsIso ℝ).hom k
          ((((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℝ))).inv w)) =
      ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          (ModuleCat.of ℤ ℝ)).sc k).iCycles.hom
        (HomologicalComplex.cyclesMap
          (ChainComplex.linearYonedaObjMap ℤ
            ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)))
            TauCeti.intToRealCoeff) k z)
    have hiL : ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ ℝ)).sc k).iCycles.hom
        (HomologicalComplex.cyclesMap (X.singularCochainComplexIntChainsIso ℝ).hom k
          ((((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℝ))).inv w)) =
        ((X.singularCochainComplexIntChainsIso ℝ).hom.f k).hom
          (((((ModuleCat.restrictScalars (algebraMap ℤ ℝ)).mapHomologicalComplex
              (ComplexShape.up ℕ)).obj
            (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ))).sc k).iCycles.hom
            ((((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
                (ModuleCat.of ℝ ℝ)).sc k).mapCyclesIso
              (ModuleCat.restrictScalars (Int.castRingHom ℝ))).inv w)) := by
      have h := congrArg (fun g => g.hom
          ((((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℝ))).inv w))
        (HomologicalComplex.cyclesMap_i (X.singularCochainComplexIntChainsIso ℝ).hom k)
      exact h
    have hiR : ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ ℝ)).sc k).iCycles.hom
        (HomologicalComplex.cyclesMap
          (ChainComplex.linearYonedaObjMap ℤ
            ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)))
            TauCeti.intToRealCoeff) k z) =
        ((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).iCycles.hom z ≫
          TauCeti.intToRealCoeff :=
      ChainComplex.iCycles_cyclesMap_linearYonedaObjMap_apply ℤ _ TauCeti.intToRealCoeff k z
    rw [hiL, hiR]
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have hx : a = a.down • (ULift.up 1 : ULift.{0} ℤ) := by
      apply ULift.ext
      exact (mul_one a.down).symm
    rw [hx]
    have hw1 := hw σ
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw1
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, map_smul]
    set φ := (((((ModuleCat.restrictScalars (algebraMap ℤ ℝ)).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj
          (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ))).sc k).iCycles.hom
          ((((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
              (ModuleCat.of ℝ ℝ)).sc k).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℝ))).inv w)) with hφdef
    have hInt : (((X.singularCochainComplexIntChainsIso ℝ).hom.f k).hom φ).hom
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ).hom
          (ULift.up 1)) =
        ConcreteCategory.hom φ
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1) := by
      have h := TopCat.singularCochainComplexIntChainsIso_hom_f_apply_ιChainComplex ℝ X σ φ
        (ULift.up 1)
      simp only [Int.cast_one, one_mul] at h
      exact h
    have hφ : ConcreteCategory.hom φ
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1) =
        (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).iCycles.hom w).hom
          (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1) := by
      have h := CategoryTheory.Functor.mapCyclesIso_inv_comp_iCycles_apply
        (ModuleCat.restrictScalars (Int.castRingHom ℝ)) (ComplexShape.up ℕ) k
        (X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ)) w
      exact ConcreteCategory.congr_hom h
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of ℝ ℝ) σ).hom 1)
    rw [hInt, hφ, hw1]
    congr 1
    exact (TauCeti.intToRealCoeff_apply _).symm
  have hLHS : (X.singularCohomologyIntChainsIso ℝ k).hom
      (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
          (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom w) =
      (X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ ℝ)).homologyπ k
        (HomologicalComplex.cyclesMap
          (ChainComplex.linearYonedaObjMap ℤ
            ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)))
            TauCeti.intToRealCoeff) k z) := by
    have h0 := TopCat.map_homologyπ_singularCohomologyIntChainsIso_hom_apply ℝ X k w
    rw [hcyc] at h0
    exact h0
  have key : (X.singularCohomologyIntChainsIso ℝ k).hom
        (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom w) =
      (X.singularCohomologyIntChainsIso ℝ k).hom
        (X.singularCohomologyRealImageAddMonoidHom k
          (((X.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
            (ModuleCat.of ℤ (ULift.{0} ℤ))).sc k).homologyπ.hom z)) := by
    rw [hLHS, hRHS]
  exact (Iso.hom_inv_id_apply (X.singularCohomologyIntChainsIso ℝ k)
        (((X.singularCochainComplex (ModuleCat.of ℝ ℝ) ℝ
            (ModuleCat.of ℝ ℝ)).sc k).homologyπ.hom w)).symm.trans
      ((congrArg (ConcreteCategory.hom (X.singularCohomologyIntChainsIso ℝ k).inv) key).trans
        (Iso.hom_inv_id_apply _ _))

end HodgeAtoms
