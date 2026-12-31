module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv


public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- The chosen rational comparison sends the transported rational cup product to Tau Ceti's
singular cup product. -/
@[blueprint "HodgeAtoms.rationalCohomologyTauCetiEquiv_cup"]
theorem rationalCohomologyTauCetiEquiv_cup (T : TopCat.{0}) (p q : ℕ) (a : Cohomology ℚ T p)
    (b : Cohomology ℚ T q) :
    rationalCohomologyTauCetiEquiv T (p + q) (rationalCohomologyCupOnHC T p q a b) =
      T.singularCup ℚ
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
        p q (p + q) rfl (rationalCohomologyTauCetiEquiv T p a)
          (rationalCohomologyTauCetiEquiv T q b) := by
  classical
  let c := Classical.choose (betti_hc_cochain_comparison ℚ)
  let hc := Classical.choose_spec (betti_hc_cochain_comparison ℚ)
  have hhom : ∀ (T : TopCat.{0}), (c T).hom = (bettiHcCochainIso ℚ T).hom := by
    intro T
    ext n φ
    exact hc.1 T n φ
  let κ (j : ℕ) :
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j ≃ₗ[ℚ]
        Cohomology ℚ T j :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
        (c T))).toLinearEquiv
  have hκ : ∀ (j : ℕ) (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j),
      κ j x = HomologicalComplex.homologyMap (c T).hom j x := by
    intro j x
    rfl
  have hE : ∀ (j : ℕ) (a : Cohomology ℚ T j),
      (cochainModelComparison ℚ T j).toLinearEquiv a =
        HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).inv j a := by
    intro j a
    rfl
  have hcancel1 : ∀ (j : ℕ)
      (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) j),
      (cochainModelComparison ℚ T j).toLinearEquiv (κ j x) = x := by
    intro j x
    rw [hκ j x, hE j]
    have hm : HomologicalComplex.homologyMap (c T).hom j ≫
        HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).inv j = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, hhom T, Iso.hom_inv_id,
        HomologicalComplex.homologyMap_id]
    have := CategoryTheory.ConcreteCategory.congr_hom hm x
    simpa using this
  have hcancel2 : ∀ (j : ℕ) (a : Cohomology ℚ T j),
      κ j ((cochainModelComparison ℚ T j).toLinearEquiv a) = a := by
    intro j a
    rw [hE j a, hκ j]
    have hm : HomologicalComplex.homologyMap (bettiHcCochainIso ℚ T).inv j ≫
        HomologicalComplex.homologyMap (c T).hom j = 𝟙 _ := by
      rw [← HomologicalComplex.homologyMap_comp, hhom T, Iso.inv_hom_id,
        HomologicalComplex.homologyMap_id]
    have := CategoryTheory.ConcreteCategory.congr_hom hm a
    simpa using this
  have hB : ∀ (j : ℕ) (a : Cohomology ℚ T j),
      (κ j).symm a = (cochainModelComparison ℚ T j).toLinearEquiv a := by
    intro j a
    calc (κ j).symm a =
        (κ j).symm (κ j ((cochainModelComparison ℚ T j).toLinearEquiv a)) := by
          rw [hcancel2 j a]
      _ = (cochainModelComparison ℚ T j).toLinearEquiv a :=
          LinearEquiv.symm_apply_apply _ _
  change (cochainModelComparison ℚ T (p + q)).toLinearEquiv
      (κ (p + q) (T.singularCup ℚ
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
        (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
        p q (p + q) rfl ((κ p).symm a) ((κ q).symm b))) =
    T.singularCup ℚ
      (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).inv
      (MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℚ ℚ)).hom
      p q (p + q) rfl ((cochainModelComparison ℚ T p).toLinearEquiv a)
        ((cochainModelComparison ℚ T q).toLinearEquiv b)
  rw [hcancel1 (p + q), hB p a, hB q b]

end HodgeAtoms
