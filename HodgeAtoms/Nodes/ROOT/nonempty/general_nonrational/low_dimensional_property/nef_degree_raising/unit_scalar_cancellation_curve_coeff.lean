module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.zero_bulk_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.sum_at_arity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.primary_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- At a nonzero numerical curve class and bulk exponent zero, the restricted
coefficient with a unit first insertion vanishes. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising.unit_scalar_cancellation_curve_coeff"]
theorem unitScalarCancellation_curve_coeff
    (S : SmoothProjectiveComplexVariety) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces S).1.1)
    (d : effectiveNumericalCurveClasses S.structureMap) (hd : d ≠ 0)
    (v w : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) :
    restrictedProductCoefficient S s m
      (fun j => complexBettiToTauCeti (TopCat.of (ComplexPoint S.over))
        (restrictedBulkInsertion S s φ j))
      d
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over))
        (DirectSum.of (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n)
          0 (Singular.cohomologyUnitZero ℂ (TopCat.of (ComplexPoint S.over)))))
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) v)
      (complexBettiToTauCeti (TopCat.of (ComplexPoint S.over)) w) 0 = 0 := by
  rw [HodgeAtoms.restrictedProductCoefficient_zero]
  let T : TopCat := TopCat.of (ComplexPoint S.over)
  let HC : ℕ → Type := fun n => Singular.Cohomology ℂ T n
  let TC : ℕ → Type := fun n =>
    ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
  let bettiUnit : ⨁ n : ℕ, HC n :=
    DirectSum.of HC 0 (Singular.cohomologyUnitZero ℂ T)
  let tauUnit : ⨁ n : ℕ, TC n :=
    DirectSum.of TC 0 (T.singularCohomologyZeroOne (k := ℂ))
  have htauUnit : tauUnit = (1 : ⨁ n : ℕ, TC n) := by
    change DirectSum.of TC 0 (T.singularCohomologyZeroOne (k := ℂ)) = _
    rw [TopCat.singularCohomologyZeroOne_def]
    exact (singularCohomologyCupAlgebra T ℂ).2.1
  have hunitToOne : complexBettiToTauCeti T bettiUnit = (1 : ⨁ n : ℕ, TC n) := by
    let H : ℕ → Type := TC
    have hto : complexBettiToTauCeti T bettiUnit =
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
    have hpath : PathConnectedSpace T := by
      have hconn := complexPoint_connectedSpace S.over
      exact (AlgebraicGeometry.ComplexPoint.pathConnectedSpace_iff_connectedSpace
        (X := S.over)).2 hconn
    letI : PathConnectedSpace T := hpath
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
    ext w'
    have hw : w' = eH w' • pt := by
      apply eH.injective
      rw [map_smul, hpt, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    rw [hw, map_smul, hpair, smul_eq_mul, mul_one]
    change eH w' = eH (eH w' • pt)
    rw [map_smul, hεpt, smul_eq_mul, mul_one]
  have hunit : complexBettiToTauCeti T bettiUnit = tauUnit :=
    hunitToOne.trans htauUnit.symm
  rw [hunit]
  classical
  let hfin := HodgeAtoms.representedStableMapHomologyClassesAtArity_finite S 3 d
  rw [HodgeAtoms.numericalPrimaryCorrelator_eq_sum_atArity S 3 d hfin.toFinset
    (fun β => Set.Finite.mem_toFinset hfin)
    ![tauUnit, complexBettiToTauCeti T v, complexBettiToTauCeti T w]]
  apply Finset.sum_eq_zero
  intro β hβ
  have hβne : β ≠ 0 := by
    intro hβ0
    subst β
    let point := Over.mk (𝟙 (Spec (.of ℂ)))
    letI : LocallyOfFiniteType point.hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    obtain ⟨F, hF⟩ :=
      (HodgeAtoms.mem_representedStableMapHomologyClassesAtArity S.over 3 d 0).mp
        ((Set.Finite.mem_toFinset hfin).mp hβ)
    let cycle := markedMapPointImageCycle S.structureMap F.toStableMap.obj
    let Ndim := TopologicalSpace.dim S.scheme
    letI : SmoothOfRelativeDimension Ndim S.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap)
    letI : SecondCountableTopology (ComplexPoint S.over) :=
      AlgebraicGeometry.ComplexPoint.secondCountableTopology S.over
    have hpair (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme) :
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
          S.structureMap L cycle = 0 := by
      simpa using HodgeAtoms.stableMapPointImageCycle_pairing S.over Ndim L F
    let K := ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        S.structureMap L).ker
    have hK : cycle ∈ K := by
      dsimp only [K]
      simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
      exact hpair
    have hzero : QuotientAddGroup.mk cycle = 0 :=
      QuotientAddGroup.mk_eq_zero_iff.mpr hK
    have hd0 : d.1 = 0 := hF.symm.trans hzero
    exact hd (Subtype.ext hd0)
  let insertions := ![tauUnit, complexBettiToTauCeti T v, complexBettiToTauCeti T w]
  have hvec : insertions = Fin.cases 1 (fun j => insertions (Fin.succ j)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [insertions, htauUnit]
    · rfl
  have hvan := HodgeAtoms.primaryCorrelator_first_unit S 2 β (Or.inl hβne)
    (fun j => insertions (Fin.succ j))
  rw [← hvec] at hvan
  exact hvan

end HodgeAtoms
