module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

/-- The integration of the transported triple cup product with a unit insertion is the
canonical Poincare pairing. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_zero_integration"]
theorem unitScalarCancellation_zero_integration
    (S : SmoothProjectiveComplexVariety) :
    let T := TopCat.of (ComplexPoint S.over)
    let Ndim := TopologicalSpace.dim S.over.left
    letI : SmoothOfRelativeDimension Ndim S.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim S.over.left) S.structureMap)
    letI : DirectSum.GSemiring (fun r : ℕ =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) :=
      singularCohomologyGSemiring T ℂ
    ∀ (v w : ⨁ n : ℕ, Singular.Cohomology ℂ T n),
      integration Ndim S.over
        (DirectSum.lmap (fun r =>
          (cochainModelComparison ℂ T r).symm.toLinearEquiv.toLinearMap)
          ((complexBettiToTauCeti T
            (DirectSum.of (fun n => Singular.Cohomology ℂ T n)
              0 (Singular.cohomologyUnitZero ℂ T))) *
          complexBettiToTauCeti T v * complexBettiToTauCeti T w)) =
        (canonicalPoincarePairing S).1 v w := by
  intro T Ndim v w
  have : PathConnectedSpace T := by
    have hconn := complexPoint_connectedSpace S.over
    exact (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace
      (X := S.over)).2 hconn
  let H : ℕ → Type := fun r =>
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let back := DirectSum.lmap (fun r =>
    (cochainModelComparison ℂ T r).symm.toLinearEquiv.toLinearMap)
  have : SmoothOfRelativeDimension Ndim S.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim S.over.left) S.over.hom)
  have hB : (canonicalPoincarePairing S).1 = (poincare_pairing Ndim S.over).choose := rfl
  have heC (r : ℕ) :
      (((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv :
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r).obj
          (Opposite.op T) ≃ₗ[ℂ] Singular.Cohomology ℂ T r) =
      (cochainModelComparison ℂ T r).symm.toLinearEquiv := by
    rw [← complexBettiCompare_eq_choose]
    rfl
  have hback (z : ⨁ n : ℕ, Singular.Cohomology ℂ T n) :
      back (complexBettiToTauCeti T z) = z := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z₁ z₂ hz₁ hz₂ => simp [map_add, hz₁, hz₂]
    | of i a =>
      have hto : complexBettiToTauCeti T
          (DirectSum.of (fun n => Singular.Cohomology ℂ T n) i a) =
          DirectSum.of H i ((complexBettiCompare T i).symm a) := by
        change DirectSum.lmap (fun r => ((complexBettiCompare T r).symm).toLinearMap)
            (DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ T n) i a) = _
        rw [DirectSum.lmap_lof]
        rfl
      rw [hto]
      change DirectSum.lmap _ (DirectSum.lof ℂ ℕ H i _) = _
      rw [DirectSum.lmap_lof, ← heC, ← complexBettiCompare_eq_choose]
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of]
  have hunit : complexBettiToTauCeti T
      (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
        (Singular.cohomologyUnitZero ℂ T)) = (1 : ⨁ r : ℕ, H r) := by
    have hto : complexBettiToTauCeti T
        (DirectSum.of (fun n => Singular.Cohomology ℂ T n) 0
          (Singular.cohomologyUnitZero ℂ T)) =
        DirectSum.of H 0 ((complexBettiCompare T 0).symm
          (Singular.cohomologyUnitZero ℂ T)) := by
      change DirectSum.lmap (fun r => ((complexBettiCompare T r).symm).toLinearMap)
          (DirectSum.lof ℂ ℕ (fun n => Singular.Cohomology ℂ T n) 0
            (Singular.cohomologyUnitZero ℂ T)) = _
      rw [DirectSum.lmap_lof]
      rfl
    rw [hto, (singularCohomologyCupAlgebra T ℂ).2.1]
    refine congrArg (DirectSum.of H 0) ?_
    apply (complexBettiCompare T 0).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    let A := T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
    let uCyc := T.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))
    let oneTC : H 0 := A.homologyπ 0 uCyc
    change complexBettiCompare T 0 oneTC = Singular.cohomologyUnitZero ℂ T
    let CX := AlgebraicTopology.Singular.SingularChainComplex ℂ T
    obtain ⟨p⟩ := (inferInstance : PathConnectedSpace T).nonempty
    let x := TopCat.toSSetObj₀Equiv (X := T).symm p
    let σ := T.toSSetObjEquiv (Opposite.op (SimplexCategory.mk 0)) x
    let z := Finsupp.single σ (1 : ℂ)
    let bT : ∀ n : ℕ, (C(Convexity.StdSimplex ℝ (Fin (n + 1)), T) →₀ ℂ) ≃ₗ[ℂ] CX.X n :=
      fun n =>
        (Finsupp.mapDomain.linearEquiv ℂ ℂ
          (TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm).trans
          (CategoryTheory.Limits.IsColimit.coconePointUniqueUpToIso
            (ModuleCat.finsuppCoconeIsColimit ℂ ℂ
              ((TopCat.toSSet.obj T).obj (.op (SimplexCategory.mk n))))
            ((TopCat.toSSet.obj T).isColimitChainComplexXCofan (ModuleCat.of ℂ ℂ) n)).toLinearEquiv
    let ιx := (TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) x
    let cycHom := CX.liftCycles ιx 0 (by simp) CategoryTheory.Limits.comp_zero
    let cyc : CX.cycles 0 := cycHom.hom (1 : ℂ)
    let pt : Singular.Homology ℂ T 0 := (CX.homologyπ 0).hom cyc
    let eH := (asIso (T.singularHomology₀ε (ModuleCat.of ℂ ℂ))).toLinearEquiv
    have hεpt : eH pt = 1 := by
      have hcomp : cycHom ≫ CX.homologyπ 0 ≫ T.singularHomology₀ε (ModuleCat.of ℂ ℂ) =
          𝟙 (ModuleCat.of ℂ ℂ) :=
        SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε
          (X := TopCat.toSSet.obj T) (R := ModuleCat.of ℂ ℂ) x
      exact congrArg (fun f => f.hom (1 : ℂ)) hcomp
    let φu := (A.sc 0).moduleCatCyclesIso.hom.hom uCyc
    have hone : (A.sc 0).moduleCatHomologyClass φu = oneTC := by
      have h := ShortComplex.π_moduleCatCyclesIso_hom_apply (S := A.sc 0) uCyc
      have hclass : (A.sc 0).moduleCatHomologyClass φu =
          ((A.sc 0).moduleCatHomologyIso.inv).hom (Submodule.Quotient.mk φu) := rfl
      rw [hclass, ← h]
      exact ConcreteCategory.congr_hom
        (CategoryTheory.Iso.hom_inv_id (A.sc 0).moduleCatHomologyIso) (A.homologyπ 0 uCyc)
    let φc := (CX.sc 0).moduleCatCyclesIso.hom.hom cyc
    have hptclass : (CX.sc 0).moduleCatHomologyClass φc = pt := by
      have h := ShortComplex.π_moduleCatCyclesIso_hom_apply (S := CX.sc 0) cyc
      have hclass : (CX.sc 0).moduleCatHomologyClass φc =
          ((CX.sc 0).moduleCatHomologyIso.inv).hom (Submodule.Quotient.mk φc) := rfl
      rw [hclass, ← h]
      exact ConcreteCategory.congr_hom
        (CategoryTheory.Iso.hom_inv_id (CX.sc 0).moduleCatHomologyIso) (CX.homologyπ 0 cyc)
    have hιcyc : (CX.iCycles 0).hom cyc = ιx.hom (1 : ℂ) := by
      have hi : cycHom ≫ CX.iCycles 0 = ιx :=
        CX.liftCycles_i ιx 0 (by simp) CategoryTheory.Limits.comp_zero
      exact congrArg (fun f => f.hom (1 : ℂ)) hi
    have hφc1 : φc.1 = (CX.iCycles 0).hom cyc := by
      have hi := congrArg (fun f => f.hom cyc) (CX.sc 0).moduleCatCyclesIso_hom_i
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ShortComplex.moduleCatLeftHomologyData_i_hom] at hi
      exact (Submodule.subtype_apply φc).symm.trans hi
    have hbz : bT 0 z = ιx.hom (1 : ℂ) := by
      simpa [bT, z, σ, x, ιx] using
        ((Classical.choose_spec (betti_hc_cochain_comparison ℂ)).2.2.2.1 T).1 0 σ (1 : ℂ)
    have hz : (CX.sc 0).g.hom (bT 0 z) = 0 := by
      rw [hbz, ← hιcyc]
      exact ConcreteCategory.congr_hom (CX.sc 0).iCycles_g cyc
    have hφc_eq : φc = ⟨bT 0 z, hz⟩ := by
      apply Subtype.ext
      rw [hφc1, hιcyc, hbz]
    have hφu1 : φu.1 = (TopCat.toSSet.obj T).constCochain (𝟙 (ModuleCat.of ℂ ℂ)) := by
      have hi := (A.sc 0).moduleCatCyclesIso_hom_i_apply uCyc
      simpa [φu] using hi.trans (T.iCycles_constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ)))
    have hval : φu.1.hom (bT 0 z) = 1 := by
      rw [hbz, hφu1]
      have hconst := (TopCat.toSSet.obj T).ιChainComplex_constCochain
        (𝟙 (ModuleCat.of ℂ ℂ)) x
      simpa only [ιx, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
        using congrArg (fun f => f.hom (1 : ℂ)) hconst
    have hpair : Singular.cohomologyEquivDualHomology ℂ T 0
        (complexBettiCompare T 0 oneTC) pt = 1 := by
      have hB := (Classical.choose_spec (betti_hc_cochain_comparison ℂ)).2.2.2.2 0
      have h1 := hB.2.1 T φu z hz
      have hmap : complexBettiCompare T 0 oneTC =
          (((Iso.refl _).trans
            ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
              (Classical.choose (betti_hc_cochain_comparison ℂ) T))).hom.hom oneTC) := by
        rw [complexBettiCompare_eq_choose]
        rfl
      dsimp only at h1
      have h1b := h1.2
      rw [hone] at h1b
      rw [hφc_eq] at hptclass
      dsimp only [bT, CX] at hptclass
      rw [hptclass] at h1b
      rw [hmap]
      exact h1b.trans hval
    apply (Singular.cohomologyEquivDualHomology ℂ T 0).injective
    rw [Singular.cohomologyEquivDualHomology_cohomologyUnitZero]
    have hpt : pt = eH.symm 1 := by
      apply eH.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hεpt
    ext w
    have hw : w = eH w • pt := by
      apply eH.injective
      rw [map_smul, hpt, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    rw [hw, map_smul, hpair, smul_eq_mul, mul_one]
    change eH w = eH (eH w • pt)
    rw [map_smul, hεpt, smul_eq_mul, mul_one]
  have hint (x y : ⨁ r : ℕ, H r) :
      integration Ndim S.over (back (x * y)) =
        (canonicalPoincarePairing S).1 (back x) (back y) := by
    induction x using DirectSum.induction_on with
    | zero => simp only [zero_mul, map_zero, LinearMap.zero_apply]
    | add x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, LinearMap.add_apply, hx₁, hx₂]
    | of p a =>
      induction y using DirectSum.induction_on with
      | zero => simp only [mul_zero, map_zero]
      | add y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | of q b =>
        have hcup := (singularCohomologyCupAlgebra T ℂ).1 p q a b
        have hof (r : ℕ) (z : H r) :
            back (DirectSum.of H r z) =
              DirectSum.of (fun n => Singular.Cohomology ℂ T n) r
                ((cochainModelComparison ℂ T r).symm.toLinearEquiv z) := by
          change DirectSum.lmap _ (DirectSum.lof ℂ ℕ H r z) = _
          rw [DirectSum.lmap_lof]
          rfl
        rw [hcup, hof (p + q), hof p, hof q, hB]
        have hBval := (poincare_pairing Ndim S.over).choose_spec.1 p q
          ((cochainModelComparison ℂ T p).symm.toLinearEquiv a)
          ((cochainModelComparison ℂ T q).symm.toLinearEquiv b)
        rw [hBval]
        dsimp only
        rw [heC (p + q), heC p, heC q]
        have h1 := (cochainModelComparison ℂ T p).symm.toLinearEquiv.symm_apply_apply a
        have h2 := (cochainModelComparison ℂ T q).symm.toLinearEquiv.symm_apply_apply b
        erw [h1, h2]
        rfl
  rw [hunit, one_mul, hint, hback v, hback w]

end HodgeAtoms
