module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane.kronecker_dual_bridge

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped Simplicial

namespace HodgeAtoms

/-- Integration equals the mixed Kronecker pairing of the cochain-model comparison of the
degree-`2N` component against the rational fundamental class. -/
theorem integration_eq_mixedKroneckerPairing (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left]
    (v : DirectSum ℕ (fun k => Cohomology ℂ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) k)) :
    integration N Y v =
      mixedKroneckerPairing ℂ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N)
        ((cochainModelComparison ℂ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) (2 * N)).hom
          (v (2 * N)))
        (rationalFundamentalClass N Y) := by
  let TY : TopCat := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
  let cZ : AlgebraicTopology.Singular.Homology ℤ TY (2 * N) :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
  have hfund : rationalFundamentalClass N Y =
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 TY (2 * N) cZ := rfl
  have hInt : integration N Y v =
      cohomologyEquivDualHomology ℂ TY (2 * N) (v (2 * N))
        (integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) (2 * N) cZ) := rfl
  have hmixedGen : ∀ (T : TopCat) (n : ℕ)
      (z : T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
      (c0 : AlgebraicTopology.Singular.Homology ℤ T n),
      mixedKroneckerPairing ℂ T n z
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n c0) =
      (T.singularKronecker ℂ n z).hom
        ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n c0) := by
    intro T n z c0
    let F := ModuleCat.restrictScalars (algebraMap ℚ ℂ)
    let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of ℂ ℂ) :=
      ModuleCat.semilinearMapAddEquiv (algebraMap ℚ ℂ) _ _
        { toFun := algebraMap ℚ ℂ
          map_add' := (algebraMap ℚ ℂ).map_add
          map_smul' := (algebraMap ℚ ℂ).map_mul }
    let chainMap : AlgebraicTopology.Singular.SingularChainComplex ℚ T ⟶
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
          (AlgebraicTopology.Singular.SingularChainComplex ℂ T) :=
      ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T) ≫
        (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app
          (TopCat.toSSet.obj T)
    let extend : AlgebraicTopology.Singular.Homology ℚ T n ⟶
        F.obj (AlgebraicTopology.Singular.Homology ℂ T n) :=
      HomologicalComplex.homologyMap chainMap n ≫
        (((AlgebraicTopology.Singular.SingularChainComplex ℂ T).sc n).mapHomologyIso F).hom
    change (T.singularKronecker ℂ n z).hom
        (extend.hom ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n c0)) =
      (T.singularKronecker ℂ n z).hom
        ((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n c0)
    congr 1
    have hChain_simplex : ∀ (σ : (TopCat.toSSet.obj T) _⦋n⦌) (q : ℚ),
        ((chainMap.f n).hom
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ).hom q)) =
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ).hom
          (algebraMap ℚ ℂ q) := by
      intro σ q
      have hIso := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
        (TopCat.toSSet.obj T) F (R := ModuleCat.of ℂ ℂ) σ
      have h1 : (TopCat.toSSet.obj T).ιChainComplex (R := F.obj (ModuleCat.of ℂ ℂ)) σ ≫
          ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app
            (TopCat.toSSet.obj T)).f n =
          F.map ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
        calc _ = (F.map ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) ≫
                ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).hom.app
                  (TopCat.toSSet.obj T)).f n) ≫
                ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app
                  (TopCat.toSSet.obj T)).f n := by rw [hIso]
          _ = _ := by
              rw [Category.assoc, ← HomologicalComplex.comp_f, Iso.hom_inv_id_app]
              simp
      have h2 : (TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app
            (TopCat.toSSet.obj T)).f n =
          coeff ≫ (TopCat.toSSet.obj T).ιChainComplex (R := F.obj (ModuleCat.of ℂ ℂ)) σ := by
        simp [SSet.chainComplexFunctor, SSet.ιChainComplex]
      have h3 : (TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
          chainMap.f n =
          coeff ≫ F.map ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ) := by
        change (TopCat.toSSet.obj T).ιChainComplex σ ≫
          (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app
            (TopCat.toSSet.obj T)).f n ≫
          ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℂ ℂ)).inv.app
            (TopCat.toSSet.obj T)).f n = _
        rw [← Category.assoc, h2, Category.assoc, h1]
      exact congrArg (fun m => m.hom q) h3
    let CZ := AlgebraicTopology.Singular.SingularChainComplex ℤ T
    let CQ := AlgebraicTopology.Singular.SingularChainComplex ℚ T
    let CC := AlgebraicTopology.Singular.SingularChainComplex ℂ T
    let mapsQ := generalChainCoefficientChange.1 (Int.castRingHom ℚ)
    let mapsC := generalChainCoefficientChange.1 (Int.castRingHom ℂ)
    let specQ := generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)
    let specC := generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)
    let FQ := ModuleCat.restrictScalars (Int.castRingHom ℚ)
    let FC := ModuleCat.restrictScalars (Int.castRingHom ℂ)
    obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyπ CZ n)).1
      inferInstance c0
    have hGenStep : ∀ {R : Type} [CommRing R] (ρ : ℤ →+* R) (u : CZ.cycles n),
        let CR := AlgebraicTopology.Singular.SingularChainComplex R T
        let FR := ModuleCat.restrictScalars ρ
        let mR := generalChainCoefficientChange.1 ρ
        let u' : CR.cycles n :=
          ((CR.sc n).mapCyclesIso FR).hom.hom
            ((HomologicalComplex.cyclesMap (mR.2.1 T) n).hom u)
        mR.2.2.2.1 T n ((HomologicalComplex.homologyπ CZ n).hom u) =
          (HomologicalComplex.homologyπ CR n).hom u' ∧
        ((CR.sc n).iCycles).hom u' =
          ((mR.2.1 T).f n).hom (((CZ.sc n).iCycles).hom u) := by
      intro R _ ρ u CR FR mR u'
      have sp := generalChainCoefficientChange.2.1 ρ
      refine ⟨?_, ?_⟩
      · rw [sp.2.2.2.2.2.2.2.2.2.2.1 T n]
        simp only [Iso.symm_inv,
          CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
        change (((HomologicalComplex.homologyMap (mR.2.1 T) n ≫
          ((CR.sc n).mapHomologyIso FR).hom).hom)
            ((HomologicalComplex.homologyπ CZ n).hom u)) =
          (HomologicalComplex.homologyπ CR n).hom u'
        have h1 : HomologicalComplex.homologyπ CZ n ≫
            HomologicalComplex.homologyMap (mR.2.1 T) n ≫
            ((CR.sc n).mapHomologyIso FR).hom =
          HomologicalComplex.cyclesMap (mR.2.1 T) n ≫
            ((CR.sc n).mapCyclesIso FR).hom ≫
            FR.map (HomologicalComplex.homologyπ CR n) :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (fun g => g ≫ ((CR.sc n).mapHomologyIso FR).hom)
              (HomologicalComplex.homologyπ_naturality (mR.2.1 T) n)).trans
              ((Category.assoc _ _ _).trans
                (congrArg (fun g => HomologicalComplex.cyclesMap (mR.2.1 T) n ≫ g)
                  (ShortComplex.homologyπ_mapHomologyIso_hom (CR.sc n) FR))))
        exact congrArg (fun g => g.hom u) h1
      · have h1 : ((CR.sc n).iCycles).hom u' =
            ((((FR.mapHomologicalComplex (ComplexShape.down ℕ)).obj CR).sc n).iCycles).hom
              ((HomologicalComplex.cyclesMap (mR.2.1 T) n).hom u) :=
          congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap (mR.2.1 T) n).hom u))
            ((CR.sc n).mapCyclesIso_hom_iCycles FR)
        have h2 : ((((FR.mapHomologicalComplex (ComplexShape.down ℕ)).obj CR).sc n).iCycles).hom
            ((HomologicalComplex.cyclesMap (mR.2.1 T) n).hom u) =
          ((mR.2.1 T).f n).hom (((CZ.sc n).iCycles).hom u) :=
          congrArg (fun g => g.hom u) (HomologicalComplex.cyclesMap_i (mR.2.1 T) n)
        exact h1.trans h2
    have hQ := hGenStep (Int.castRingHom ℚ) w
    have hC := hGenStep (Int.castRingHom ℂ) w
    let wQ : CQ.cycles n :=
      ((CQ.sc n).mapCyclesIso FQ).hom.hom
        ((HomologicalComplex.cyclesMap (mapsQ.2.1 T) n).hom w)
    let wC1 : CC.cycles n :=
      ((CC.sc n).mapCyclesIso F).hom.hom
        ((HomologicalComplex.cyclesMap chainMap n).hom wQ)
    have hExt : extend.hom ((HomologicalComplex.homologyπ CQ n).hom wQ) =
        (HomologicalComplex.homologyπ CC n).hom wC1 := by
      have h1 : HomologicalComplex.homologyπ CQ n ≫ extend =
          HomologicalComplex.cyclesMap chainMap n ≫
            ((CC.sc n).mapCyclesIso F).hom ≫
            F.map (HomologicalComplex.homologyπ CC n) :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (fun g => g ≫ ((CC.sc n).mapHomologyIso F).hom)
            (HomologicalComplex.homologyπ_naturality chainMap n)).trans
            ((Category.assoc _ _ _).trans
              (congrArg (fun g => HomologicalComplex.cyclesMap chainMap n ≫ g)
                (ShortComplex.homologyπ_mapHomologyIso_hom (CC.sc n) F))))
      exact congrArg (fun g => g.hom wQ) h1
    have hwC1_i : ((CC.sc n).iCycles).hom wC1 =
        (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom (((CZ.sc n).iCycles).hom w)) := by
      have h1 : ((CC.sc n).iCycles).hom wC1 =
          ((((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).sc n).iCycles).hom
            ((HomologicalComplex.cyclesMap chainMap n).hom wQ) :=
        congrArg (fun g => g.hom ((HomologicalComplex.cyclesMap chainMap n).hom wQ))
          ((CC.sc n).mapCyclesIso_hom_iCycles F)
      have h2 : ((((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj CC).sc n).iCycles).hom
          ((HomologicalComplex.cyclesMap chainMap n).hom wQ) =
        (chainMap.f n).hom (((CQ.sc n).iCycles).hom wQ) :=
        congrArg (fun g => g.hom wQ) (HomologicalComplex.cyclesMap_i chainMap n)
      rw [h1, h2, hQ.2]
    rw [← hw, hQ.1, hC.1, hExt]
    congr 1
    apply (ModuleCat.mono_iff_injective ((CC.sc n).iCycles)).1 inferInstance
    rw [hwC1_i, hC.2]
    let lhsHom : CZ.X n ⟶ FC.obj (CC.X n) :=
      ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℂ) (CZ.X n) (CC.X n)
        { toFun := fun u => (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom u)
          map_add' := fun a b =>
            (congrArg (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom.map_add a b)).trans
              ((chainMap.f n).hom.map_add _ _)
          map_smul' := fun r a => by
            have h1 := ((mapsQ.2.1 T).f n).hom.map_smul r a
            have h2 := (chainMap.f n).hom.map_smul (Int.castRingHom ℚ r)
              (((mapsQ.2.1 T).f n).hom a)
            let v : CC.X n := (chainMap.f n).hom (((mapsQ.2.1 T).f n).hom a)
            have h3 : (Int.castRingHom ℚ r) • (chainMap.f n).hom
                (((mapsQ.2.1 T).f n).hom a) =
                (Int.castRingHom ℂ r) • v := by
              have hCast : algebraMap ℚ ℂ (Int.castRingHom ℚ r) =
                  Int.castRingHom ℂ r := by simp
              exact congrArg (fun c : ℂ => c • v) hCast
            exact (congrArg (chainMap.f n).hom h1).trans (h2.trans h3) }
    have hMapEq : lhsHom = (mapsC.2.1 T).f n := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (chainMap.f n).hom
          (((mapsQ.2.1 T).f n).hom
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1)) =
        ((mapsC.2.1 T).f n).hom
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ).hom 1)
      rw [specQ.2.2.2.1 T n σ 1, specC.2.2.2.1 T n σ 1, hChain_simplex]
      exact congrArg (((TopCat.toSSet.obj T).ιChainComplex
        (R := ModuleCat.of ℂ ℂ) σ).hom) (by simp)
    exact congrArg (fun g => g.hom (((CZ.sc n).iCycles).hom w)) hMapEq
  rw [hfund, hmixedGen, hInt, kroneckerDualBridge ℂ TY (2 * N)]
  have hcancel : (cochainModelComparison ℂ TY (2 * N)).inv
      ((cochainModelComparison ℂ TY (2 * N)).hom (v (2 * N))) = v (2 * N) :=
    ConcreteCategory.congr_hom (cochainModelComparison ℂ TY (2 * N)).hom_inv_id (v (2 * N))
  rw [hcancel]
  rfl

end HodgeAtoms
