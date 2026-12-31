module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.power_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum Classical

namespace HodgeAtoms

/-- The complexified rational basis transported to Tau Ceti complex singular cohomology agrees
termwise with `bulkCorrelatorInsertion`, consists of homogeneous classes of the stated degrees,
and carries index `0` to the degree-zero cup-product unit class. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_operator.bulk_restriction.structure_constant_specialization.leaf1.insertion_and_unit"]
theorem structureConstantSpecializationLeaf1_insertion_and_unit
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (deg i) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    let Top : TopCat := TopCat.of (ComplexPoint Y.over)
    let HC : ℕ → Type := fun r =>
      ↥(Top.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    let toHC : (⨁ r : ℕ, Singular.Cohomology ℂ Top r) ≃ₗ[ℂ] (⨁ r : ℕ, HC r) :=
      complexBettiToTauCeti Top
    let γ : Fin (L + 1) → ⨁ r : ℕ, HC r := fun t => toHC ((quantumPoincareBasis Y φ).1 t)
    (∀ t : Fin (L + 1), bulkCorrelatorInsertion Y φ t = γ t) ∧
    (∀ t : Fin (L + 1), ∃ c : HC (deg t), γ t = DirectSum.of HC (deg t) c) ∧
    γ 0 = DirectSum.of HC 0 (Top.singularCohomologyZeroOne (k := ℂ)) := by
  intro Top HC toHC γ
  have hcongr_of :
      ∀ {R : Type} [CommSemiring R] {A B : ℕ → Type}
        [∀ r, AddCommMonoid (A r)] [∀ r, Module R (A r)]
        [∀ r, AddCommMonoid (B r)] [∀ r, Module R (B r)]
        (f : ∀ r, A r ≃ₗ[R] B r) (r : ℕ) (x : A r),
        DirectSum.congrLinearEquiv f (DirectSum.of A r x) = DirectSum.of B r (f r x) := by
    intro R _ A B _ _ _ _ f r x
    rw [DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_lof (fun r => (f r).toLinearMap) r x
  have hlmap_of :
      ∀ {R : Type} [CommSemiring R] {A B : ℕ → Type}
        [∀ r, AddCommMonoid (A r)] [∀ r, Module R (A r)]
        [∀ r, AddCommMonoid (B r)] [∀ r, Module R (B r)]
        (f : ∀ r, A r →ₗ[R] B r) (r : ℕ) (x : A r),
        DirectSum.lmap f (DirectSum.of A r x) = DirectSum.of B r (f r x) :=
    fun f r x => DirectSum.lmap_lof f r x
  have hins_of : ∀ (t : Fin (L + 1)) (r : ℕ)
      (x : Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r),
      φ t = DirectSum.of _ r x →
      bulkCorrelatorInsertion Y φ t =
        DirectSum.of HC r
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).hom.hom
            (((rationalToComplexBettiCoefficients Top).1.2.1 r).hom
              ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ r).inv.hom
                ((cochainModelComparison ℚ Top r).hom.hom x)))) := by
    intro t r x hx
    unfold bulkCorrelatorInsertion
    dsimp only []
    rw [hx]
    let f : ∀ n : ℕ, Singular.Cohomology ℚ Top n →+ HC n := fun n =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ n).hom.hom.toAddMonoidHom.comp
        (((rationalToComplexBettiCoefficients Top).1.2.1 n).hom.toAddMonoidHom.comp
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ n).inv.hom.toAddMonoidHom.comp
            (cochainModelComparison ℚ Top n).hom.hom.toAddMonoidHom))
    convert DirectSum.map_of f r x using 1
    rfl
  have hcQ : Classical.choose (betti_hc_cochain_comparison ℚ) Top = bettiHcCochainIso ℚ Top := by
    apply Iso.ext
    ext r ψ
    exact (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1 Top r ψ
  have hγ_eq : ∀ t : Fin (L + 1), bulkCorrelatorInsertion Y φ t = γ t := by
    intro t
    obtain ⟨a, ha⟩ := hφ t
    rw [hins_of t (deg t) a ha]
    change _ = toHC ((quantumPoincareBasis Y φ).1 t)
    dsimp only [toHC]
    rw [complexBettiToTauCeti.eq_def]
    unfold quantumPoincareBasis
    dsimp only []
    rw [Module.Basis.map_apply, Module.Basis.map_apply, Module.Basis.baseChange_apply,
      Module.Basis.map_apply, ha]
    rw [hcongr_of]
    rw [(smoothProjectiveTotalBettiCoefficientComparison Y.over).2 1, one_smul]
    let _ : ∀ r : ℕ, Module ℚ
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op Top)) :=
      fun _ => Module.compHom _ (algebraMap ℚ ℂ)
    rw [hlmap_of, hcongr_of, hcongr_of]
    congr 1
    change (actualComplexPointSingularCohomologyULiftIso Y.over ℂ (deg t)).hom.hom
        (((rationalToComplexBettiCoefficients Top).1.2.1 (deg t)).hom
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg t)).inv.hom
            ((cochainModelComparison ℚ Top (deg t)).hom.hom a))) =
      (complexBettiCompare Top (deg t)).symm
        (((Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (deg t)).mapIso
            (Classical.choose (betti_hc_cochain_comparison ℂ) Top))).toLinearEquiv
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℂ (deg t)).hom.hom
            ((complexCoefficients (ComplexPoint Y.over) (deg t)).1.1
              ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ (deg t)).inv.hom
                ((((Iso.refl _).trans
                  ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
                    (deg t)).mapIso
                    (Classical.choose (betti_hc_cochain_comparison ℚ) Top))).toLinearEquiv).symm
                  a)))))
    rw [← complexBettiCompare_eq_choose Top (deg t)]
    refine Eq.trans ?_ ((complexBettiCompare Top (deg t)).symm_apply_apply _).symm
    have hcc : (complexCoefficients (ComplexPoint Y.over) (deg t)).1.1 =
        ((rationalToComplexBettiCoefficients Top).1.2.1 (deg t)).hom :=
      congrArg Prod.fst (complexCoefficients (ComplexPoint Y.over) (deg t)).2.1
    rw [hcc]
    congr 3
    change (cochainModelComparison ℚ Top (deg t)).hom.hom a =
      (((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ)
          (deg t)).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) Top))).inv).hom a
    rw [hcQ]
    rfl
  have hγ_hom : ∀ t : Fin (L + 1), ∃ c : HC (deg t), γ t = DirectSum.of HC (deg t) c := by
    intro t
    rw [← hγ_eq t]
    obtain ⟨a, ha⟩ := hφ t
    exact ⟨_, hins_of t (deg t) a ha⟩
  have hunit_Q : (cochainModelComparison ℚ Top 0).hom.hom (Singular.cohomologyUnitZero ℚ Top) =
      Top.singularCohomologyZeroOne (k := ℚ) := by
    apply (cochainModelComparison ℚ Top 0).toLinearEquiv.symm.injective
    change (cochainModelComparison ℚ Top 0).toLinearEquiv.symm
        ((cochainModelComparison ℚ Top 0).toLinearEquiv (Singular.cohomologyUnitZero ℚ Top)) = _
    rw [LinearEquiv.symm_apply_apply]
    apply (Singular.cohomologyEquivDualHomology ℚ Top 0).injective
    rw [Singular.cohomologyEquivDualHomology_cohomologyUnitZero]
    let X := TopCat.toSSet.obj Top
    let K := X.chainComplex (ModuleCat.of ℚ ℚ)
    let S := K.sc 0
    let C := Top.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
    let L0 : K.X 0 ⟶ K.cycles 0 := K.liftCycles (𝟙 (K.X 0)) 0 (by simp) (by simp)
    let A0 : K.X 0 ⟶ ModuleCat.of ℚ ℚ := L0 ≫ K.homologyπ 0 ≫ X.homology₀ε (ModuleCat.of ℚ ℚ)
    have hiL0 : K.iCycles 0 ≫ L0 = 𝟙 _ := by
      rw [← cancel_mono (K.iCycles 0)]
      simp [L0]
    have hιA : ∀ z : X.obj (Opposite.op (SimplexCategory.mk 0)), X.ιChainComplex z ≫ A0 = 𝟙 _ := by
      intro z
      have hlift : X.ιChainComplex z ≫ L0 =
          K.liftCycles (X.ιChainComplex z) 0 (by simp) (by simp) := by
        rw [← cancel_mono (K.iCycles 0)]
        simp only [L0, Category.assoc, HomologicalComplex.liftCycles_i]
        exact Category.comp_id _
      dsimp only [A0]
      rw [← Category.assoc, ← Category.assoc, hlift]
      exact SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε X (ModuleCat.of ℚ ℚ) z
    have hconst_eq : C.iCycles 0 (Top.constSingularCocycle ℚ (𝟙 _)) = A0 := by
      apply SSet.chainComplex_hom_ext
      intro z
      rw [TopCat.iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain, hιA z]
    let φ0 : LinearMap.ker (C.sc 0).g.hom :=
      (C.sc 0).moduleCatCyclesIso.hom.hom (Top.constSingularCocycle ℚ (𝟙 _))
    have hφ0_val : φ0.val = A0 := by
      have h2 : (C.iCycles 0).hom ((C.sc 0).moduleCatCyclesIso.inv.hom φ0) = φ0.val :=
        ConcreteCategory.congr_hom (C.sc 0).moduleCatCyclesIso_inv_iCycles φ0
      have h3 : (C.sc 0).moduleCatCyclesIso.inv.hom φ0 = Top.constSingularCocycle ℚ (𝟙 _) :=
        ConcreteCategory.congr_hom (C.sc 0).moduleCatCyclesIso.hom_inv_id
          (Top.constSingularCocycle ℚ (𝟙 _))
      have h1 : φ0.val = C.iCycles 0 (Top.constSingularCocycle ℚ (𝟙 _)) := by
        rw [h3] at h2
        exact h2.symm
      exact h1.trans hconst_eq
    have hα0 : (C.sc 0).moduleCatHomologyClass φ0 = Top.singularCohomologyZeroOne (k := ℚ) := by
      rw [TopCat.singularCohomologyZeroOne_def]
      change ((C.sc 0).moduleCatCyclesIso.inv ≫ (C.sc 0).homologyπ).hom
          ((C.sc 0).moduleCatCyclesIso.hom.hom (Top.constSingularCocycle ℚ (𝟙 _))) =
        ((C.sc 0).homologyπ).hom (Top.constSingularCocycle ℚ (𝟙 _))
      exact ConcreteCategory.congr_hom
        (by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp] :
          (C.sc 0).moduleCatCyclesIso.hom ≫ (C.sc 0).moduleCatCyclesIso.inv ≫ (C.sc 0).homologyπ =
            (C.sc 0).homologyπ)
        (Top.constSingularCocycle ℚ (𝟙 _))
    apply LinearMap.ext
    intro c
    obtain ⟨x, rfl⟩ := S.moduleCatHomologyClass_surjective c
    symm
    rw [← hα0]
    let ψ0 := ShortComplex.moduleCatKerMap
      (HomologicalComplex.linearDualCochainComplexScIso K 0).hom
      (ShortComplex.moduleCatKerMap
        ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).map
          (bettiHcCochainIso ℚ Top).hom) φ0)
    have heval : Singular.cohomologyEquivDualHomology ℚ Top 0
        ((cochainModelComparison ℚ Top 0).toLinearEquiv.symm ((C.sc 0).moduleCatHomologyClass φ0))
        (S.moduleCatHomologyClass x) = φ0.val.hom x.val := by
      change S.linearDualHomologyEquiv
        ((ShortComplex.homologyMap
          (HomologicalComplex.linearDualCochainComplexScIso K 0).hom).hom
          ((ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).map
              (bettiHcCochainIso ℚ Top).hom)).hom
            ((C.sc 0).moduleCatHomologyClass φ0)))
        (S.moduleCatHomologyClass x) = _
      rw [ShortComplex.moduleCatHomologyClass_naturality]
      erw [ShortComplex.moduleCatHomologyClass_naturality]
      exact ShortComplex.linearDualHomologyEquiv_class_apply_class S ψ0 x
    rw [heval, hφ0_val]
    have hx : S.moduleCatCyclesIso.inv.hom x = L0.hom x.val := by
      have h1 : (K.iCycles 0).hom (S.moduleCatCyclesIso.inv.hom x) = x.val :=
        ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles x
      have h2 := ConcreteCategory.congr_hom hiL0 (S.moduleCatCyclesIso.inv.hom x)
      change L0.hom ((K.iCycles 0).hom (S.moduleCatCyclesIso.inv.hom x)) =
        S.moduleCatCyclesIso.inv.hom x at h2
      rw [h1] at h2
      exact h2.symm
    change (X.homology₀ε (ModuleCat.of ℚ ℚ)).hom ((K.homologyπ 0).hom (L0.hom x.val)) =
      (X.homology₀ε (ModuleCat.of ℚ ℚ)).hom (S.moduleCatHomologyClass x)
    rw [← hx]
    rfl
  have hunit_eq : γ 0 = DirectSum.of HC 0 (Top.singularCohomologyZeroOne (k := ℂ)) := by
    rw [← hγ_eq 0, hins_of 0 0 (Singular.cohomologyUnitZero ℚ Top) hunit]
    congr 1
    change (actualComplexPointSingularCohomologyULiftIso Y.over ℂ 0).hom.hom
        (((rationalToComplexBettiCoefficients Top).1.2.1 0).hom
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).inv.hom
            ((cochainModelComparison ℚ Top 0).hom.hom (Singular.cohomologyUnitZero ℚ Top)))) =
      Top.singularCohomologyZeroOne (k := ℂ)
    rw [hunit_Q]
    have hcp := complexCoefficients_cupPower Y.over
      (0 : Top.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) 0
    have hcc0 : (complexCoefficients (ComplexPoint Y.over) 0).1.1 =
        ((rationalToComplexBettiCoefficients Top).1.2.1 0).hom :=
      congrArg Prod.fst (complexCoefficients (ComplexPoint Y.over) 0).2.1
    have h0Q : (singularCohomologyCupPower (K := ℚ) Top
        (0 : Top.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)).1 0 =
        Top.singularCohomologyZeroOne (k := ℚ) :=
      (singularCohomologyCupPower (K := ℚ) Top _).2.1.trans
        (TopCat.singularCohomologyZeroOne_def (k := ℚ) Top).symm
    have h0C := (singularCohomologyCupPower (K := ℂ) Top
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ Top).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) Top).1.2 2 ≫
        (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℂ Top).1).hom).hom
        (0 : Top.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))).2.1
    change (actualComplexPointSingularCohomologyULiftIso Y.over ℂ 0).hom.hom
        ((complexCoefficients (ComplexPoint Y.over) 0).1.1
          ((actualComplexPointSingularCohomologyULiftIso Y.over ℚ 0).inv.hom
            ((singularCohomologyCupPower (K := ℚ) Top
              (0 : Top.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)).1 0))) =
        _ at hcp
    rw [hcc0, h0Q] at hcp
    exact hcp.trans (h0C.trans (TopCat.singularCohomologyZeroOne_def (k := ℂ) Top).symm)
  exact ⟨hγ_eq, hγ_hom, hunit_eq⟩

end HodgeAtoms
