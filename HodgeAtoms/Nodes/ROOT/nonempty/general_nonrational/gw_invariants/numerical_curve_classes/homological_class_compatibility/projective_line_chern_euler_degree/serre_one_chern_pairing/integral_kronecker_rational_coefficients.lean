module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.ulift_homology_coefficient_map_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

@[expose] public section

open AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- For any space and degree, the integer Kronecker evaluation on an integral representative
cycle becomes the rational evaluation after casting its cochain values and cycle coefficients.
The `ULift ℤ` input is first identified with integral homology, and its rational image is the
corresponding coefficient-change map. -/
@[blueprint "integral_kronecker_rational_coefficients"]
theorem integralKronecker_rationalCoefficients (T : TopCat.{0}) (n : ℕ)
    (a : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj T) :
    let R := ModuleCat.of ℚ ℚ
    let Z := ModuleCat.of ℤ (ULift.{0} ℤ)
    let res := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    ((T.singularKronecker ℤ n a).hom ((TauCeti.uliftIntHomologyIso T n).hom c) : ℚ) =
      (T.singularKronecker (R := R) (M := R) ℚ n ((integralCoefficientMap T n).hom a)).hom
        (((res.singularHomologyFunctorObjCompIso R n).inv.app T).hom
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map coeff).app T).hom c)) := by
  classical
  let Dℤ := T.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
  have hRepA : ∃ x : Dℤ.cycles n, Dℤ.homologyπ n x = a := by
    exact (HomologicalComplex.moduleCat_homologyπ_surjective Dℤ n) a
  let zH : AlgebraicTopology.Singular.Homology ℤ T n :=
    (TauCeti.uliftIntHomologyIso T n).hom c
  let Cℤ := (TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℤ ℤ)
  have hRepZ : ∃ x : Cℤ.cycles n, Cℤ.homologyπ n x = zH := by
    exact (HomologicalComplex.moduleCat_homologyπ_surjective Cℤ n) zH
  let zQ : AlgebraicTopology.Singular.Homology ℚ T n :=
    ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T n) zH
  have hCoeff :
      ((T.singularKronecker ℤ n a).hom zH : ℚ) =
        (T.singularKronecker ℚ n ((integralCoefficientMap T n).hom a)).hom zQ := by
    obtain ⟨aC, haC⟩ := hRepA
    obtain ⟨zC, hzC⟩ := hRepZ
    let Dℚ := T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
    let Cℚ := (TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℚ ℚ)
    let R := ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let eℤ := (singularCochainULiftIso ℤ T).1
    let eℚ := (singularCochainULiftIso ℚ T).1
    let P := singularCoefficientChange.{0} (Int.castRingHom ℚ) T
    let F := (singularCochainULiftIso ℤ T).1.inv ≫
      (singularCoefficientChange.{0} (Int.castRingHom ℚ) T).1.1 ≫
        ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (singularCochainULiftIso ℚ T).1.hom)
    let G := (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.1 T
    let aQC : R.obj (Dℚ.cycles n) :=
      ((Dℚ.sc n).mapCyclesIso R).hom.hom
        ((HomologicalComplex.cyclesMap F n).hom aC)
    let zQC : R.obj (Cℚ.cycles n) :=
      ((Cℚ.sc n).mapCyclesIso R).hom.hom
        ((HomologicalComplex.cyclesMap G n).hom zC)
    have hgen : ∀ (S : ShortComplex (ModuleCat.{0} ℚ)),
        (S.map R).homologyπ ≫ (S.mapHomologyIso R).hom =
          (S.mapCyclesIso R).hom ≫ R.map S.homologyπ := by
      intro S
      have h1 : (S.mapHomologyIso R).hom =
          (S.homologyData.left.map R).homologyIso.hom ≫
            R.map S.homologyData.left.homologyIso.inv := by
        rw [ShortComplex.LeftHomologyData.mapHomologyIso_eq S.homologyData.left]
        rfl
      have h2 : (S.mapCyclesIso R).hom =
          (S.homologyData.left.map R).cyclesIso.hom ≫
            R.map S.homologyData.left.cyclesIso.inv := by
        rw [ShortComplex.LeftHomologyData.mapCyclesIso_eq S.homologyData.left]
        rfl
      have h3 := (S.homologyData.left.map R).homologyπ_comp_homologyIso_hom
      have h4 := S.homologyData.left.π_comp_homologyIso_inv
      rw [h1, h2]
      erw [reassoc_of% h3]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      congr 1
      exact (R.map_comp _ _).symm.trans
        ((congrArg R.map h4).trans (R.map_comp _ _))
    have hAmap : (T.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n ≫
          HomologicalComplex.homologyMap F n ≫ ((Dℚ.sc n).mapHomologyIso R).hom =
        HomologicalComplex.cyclesMap F n ≫ ((Dℚ.sc n).mapCyclesIso R).hom ≫
          R.map (Dℚ.sc n).homologyπ := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (eq_whisker (HomologicalComplex.homologyπ_naturality F n) _).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (whisker_eq _ (hgen (Dℚ.sc n))).trans ?_
      exact (Category.assoc _ _ _).symm
    have haQ : (R.map (Dℚ.sc n).homologyπ).hom aQC =
        (integralCoefficientMap T n).hom a := by
      have h := congrArg (fun f => f aC) hAmap
      calc
        (R.map (Dℚ.sc n).homologyπ).hom aQC =
            ((HomologicalComplex.homologyMap F n ≫
              ((Dℚ.sc n).mapHomologyIso R).hom).hom)
                ((Dℤ.homologyπ n).hom aC) := by
          change (R.map (Dℚ.sc n).homologyπ).hom
              (((Dℚ.sc n).mapCyclesIso R).hom.hom
                ((HomologicalComplex.cyclesMap F n).hom aC)) =
            ((HomologicalComplex.homologyMap F n ≫
              ((Dℚ.sc n).mapHomologyIso R).hom).hom)
                ((Dℤ.homologyπ n).hom aC)
          exact h.symm
        _ = ((HomologicalComplex.homologyMap F n ≫
              ((Dℚ.sc n).mapHomologyIso R).hom).hom) a := by
          exact congrArg _ haC
        _ = (integralCoefficientMap T n).hom a := by
          rfl
    have hZmap : Cℤ.homologyπ n ≫
          HomologicalComplex.homologyMap G n ≫ ((Cℚ.sc n).mapHomologyIso R).hom =
        HomologicalComplex.cyclesMap G n ≫ ((Cℚ.sc n).mapCyclesIso R).hom ≫
          R.map (Cℚ.sc n).homologyπ := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (eq_whisker (HomologicalComplex.homologyπ_naturality G n) _).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (whisker_eq _ (hgen (Cℚ.sc n))).trans ?_
      exact (Category.assoc _ _ _).symm
    have hzQ' : (R.map (Cℚ.sc n).homologyπ).hom zQC =
        ((HomologicalComplex.homologyMap G n ≫ ((Cℚ.sc n).mapHomologyIso R).hom).hom) zH := by
      have h := congrArg (fun f => f zC) hZmap
      calc
        (R.map (Cℚ.sc n).homologyπ).hom zQC =
            ((HomologicalComplex.homologyMap G n ≫
              ((Cℚ.sc n).mapHomologyIso R).hom).hom) ((Cℤ.homologyπ n).hom zC) := by
          change (R.map (Cℚ.sc n).homologyπ).hom
              (((Cℚ.sc n).mapCyclesIso R).hom.hom
                ((HomologicalComplex.cyclesMap G n).hom zC)) =
            ((HomologicalComplex.homologyMap G n ≫
              ((Cℚ.sc n).mapHomologyIso R).hom).hom) ((Cℤ.homologyπ n).hom zC)
          exact h.symm
        _ = ((HomologicalComplex.homologyMap G n ≫
              ((Cℚ.sc n).mapHomologyIso R).hom).hom) zH := by
          exact congrArg _ hzC
    have hSem :
        ((ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℚ)
          (AlgebraicTopology.Singular.Homology ℤ T n)
          (AlgebraicTopology.Singular.Homology ℚ T n)).symm
          (HomologicalComplex.homologyMap G n ≫ ((Cℚ.sc n).mapHomologyIso R).hom)) zH = zQ := by
      have hcontract :=
        (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.1 T n
      simp only [Iso.symm_inv,
        CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at hcontract
      exact (DFunLike.congr_fun hcontract zH).symm
    have hzQ : (R.map (Cℚ.sc n).homologyπ).hom zQC = zQ := by
      rw [hzQ', ← hSem]
      exact (ModuleCat.semilinearMapAddEquiv_symm_apply_apply
        (Int.castRingHom ℚ) (AlgebraicTopology.Singular.Homology ℤ T n)
        (AlgebraicTopology.Singular.Homology ℚ T n)
        (HomologicalComplex.homologyMap G n ≫ ((Cℚ.sc n).mapHomologyIso R).hom)
        zH).symm
    have hIntEval : (T.singularKronecker ℤ n a).hom zH =
        ((Dℤ.iCycles n).hom aC).hom ((Cℤ.iCycles n).hom zC) := by
      have h := congrArg (fun f => f.hom zC)
        (TopCat.singularKronecker_homologyπ T ℤ n aC)
      rw [← hzC, ← haC]
      change ((Cℤ.homologyπ n ≫ T.singularKronecker ℤ n
          ((Dℤ.homologyπ n).hom aC)).hom) zC =
        ((Cℤ.iCycles n ≫ Dℤ.iCycles n aC).hom) zC
      exact h
    let aQCycle : Dℚ.cycles n := aQC
    let zQCycle : Cℚ.cycles n := zQC
    have haQCycle : (Dℚ.homologyπ n).hom aQCycle =
        (integralCoefficientMap T n).hom a := by
      change (R.map (Dℚ.sc n).homologyπ).hom aQC = _
      exact haQ
    have hzQCycle : (Cℚ.homologyπ n).hom zQCycle = zQ := by
      change (R.map (Cℚ.sc n).homologyπ).hom zQC = _
      exact hzQ
    have hRatEval : (T.singularKronecker ℚ n
        ((integralCoefficientMap T n).hom a)).hom zQ =
          ((Dℚ.iCycles n).hom aQCycle).hom ((Cℚ.iCycles n).hom zQCycle) := by
      have h := congrArg (fun f => f.hom zQCycle)
        (TopCat.singularKronecker_homologyπ T ℚ n aQCycle)
      rw [← hzQCycle, ← haQCycle]
      change ((Cℚ.homologyπ n ≫ T.singularKronecker ℚ n
          ((Dℚ.homologyπ n).hom aQCycle)).hom) zQCycle =
        ((Cℚ.iCycles n ≫ Dℚ.iCycles n aQCycle).hom) zQCycle
      exact h
    have hFcycle :
        (HomologicalComplex.cyclesMap F n ≫ ((Dℚ.sc n).mapCyclesIso R).hom) ≫
            R.map ((Dℚ.sc n).iCycles) =
          Dℤ.iCycles n ≫ F.f n := by
      refine (Category.assoc _ _ _).trans ?_
      refine (whisker_eq _ (ShortComplex.mapCyclesIso_hom_iCycles (Dℚ.sc n) R)).trans ?_
      exact HomologicalComplex.cyclesMap_i F n
    have hGcycle :
        (HomologicalComplex.cyclesMap G n ≫ ((Cℚ.sc n).mapCyclesIso R).hom) ≫
            R.map ((Cℚ.sc n).iCycles) =
          Cℤ.iCycles n ≫ G.f n := by
      refine (Category.assoc _ _ _).trans ?_
      refine (whisker_eq _ (ShortComplex.mapCyclesIso_hom_iCycles (Cℚ.sc n) R)).trans ?_
      exact HomologicalComplex.cyclesMap_i G n
    have hFvalue :
        (R.map (Dℚ.iCycles n)).hom aQCycle =
          (F.f n).hom ((Dℤ.iCycles n).hom aC) := by
      have h := congrArg (fun f => f.hom aC) hFcycle
      change (R.map (Dℚ.iCycles n)).hom aQCycle =
        (F.f n).hom ((Dℤ.iCycles n).hom aC) at h
      exact h
    have hGvalue :
        (R.map (Cℚ.iCycles n)).hom zQCycle =
          (G.f n).hom ((Cℤ.iCycles n).hom zC) := by
      have h := congrArg (fun f => f.hom zC) hGcycle
      change (R.map (Cℚ.iCycles n)).hom zQCycle =
        (G.f n).hom ((Cℤ.iCycles n).hom zC) at h
      exact h
    let fℤ := (Dℤ.iCycles n).hom aC
    let fZLift := (eℤ.inv.f n).hom fℤ
    let fQLift := (P.1.1.f n).hom fZLift
    have hFcochain : (Dℚ.iCycles n).hom aQCycle =
        (R.map (eℚ.hom.f n)).hom fQLift := by
      change (R.map (Dℚ.iCycles n)).hom aQCycle = _
      change (R.map (Dℚ.iCycles n)).hom aQCycle = (F.f n).hom fℤ at hFvalue
      change (R.map (Dℚ.iCycles n)).hom aQCycle =
        (R.map (eℚ.hom.f n)).hom ((P.1.1.f n).hom ((eℤ.inv.f n).hom fℤ)) at hFvalue
      exact hFvalue
    have hVal (σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk n))) :
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
          (Dℚ.iCycles n).hom aQCycle).hom 1 =
          (Int.castRingHom ℚ)
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ fℤ).hom 1) := by
      have hIntIso : (eℤ.hom.f n).hom fZLift = fℤ := by
        exact congrArg (fun g => g.hom fℤ)
          (congrArg (fun E => E.f n) (Iso.inv_hom_id eℤ))
      calc
        _ = ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
            (eℚ.hom.f n).hom fQLift).hom 1 := by
          rw [hFcochain]
          rfl
        _ = (((TopCat.toSSet.obj T).ιChainComplex
              (R := ModuleCat.of ℚ (ULift ℚ)) σ ≫ fQLift).hom (ULift.up 1)).down :=
          (singularCochainULiftIso ℚ T).2 n fQLift σ
        _ = (Int.castRingHom ℚ)
            (((TopCat.toSSet.obj T).ιChainComplex
              (R := ModuleCat.of ℤ (ULift ℤ)) σ ≫ fZLift).hom (ULift.up 1)).down :=
          P.2.1 n fZLift σ
        _ = (Int.castRingHom ℚ)
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ fℤ).hom 1) := by
          rw [← hIntIso]
          exact congrArg (Int.castRingHom ℚ) ((singularCochainULiftIso ℤ T).2 n fZLift σ).symm
    let κ := (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).1
    have hκCast (b : ℤ) : κ.hom b = (Int.castRingHom ℚ) b :=
      (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).1 b
    have hEvalMap : G.f n ≫ R.map ((Dℚ.iCycles n).hom aQCycle) = fℤ ≫ κ := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      let f : ℤ →ₗ[ℤ] ℚ :=
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
          G.f n ≫ R.map ((Dℚ.iCycles n).hom aQCycle)).hom
      let g : ℤ →ₗ[ℤ] ℚ :=
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ fℤ ≫ κ).hom
      change f m = g m
      have hGen1 :=
        (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.1 T n σ (1 : ℤ)
      have h1 : f 1 = g 1 := by
        change (R.map ((Dℚ.iCycles n).hom aQCycle)).hom
            ((G.f n).hom (((TopCat.toSSet.obj T).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) σ).hom 1)) =
          κ.hom (fℤ.hom (((TopCat.toSSet.obj T).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) σ).hom 1))
        rw [hGen1, hκCast]
        change ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ ≫
            (Dℚ.iCycles n).hom aQCycle).hom 1 = _
        exact hVal σ
      calc
        f m = f (m • (1 : ℤ)) := by simp
        _ = m • f 1 := map_zsmul f m 1
        _ = m • g 1 := congrArg (fun x : ℚ => m • x) h1
        _ = g (m • (1 : ℤ)) := (map_zsmul g m 1).symm
        _ = g m := by simp
    have hCycleEval : ((Dℚ.iCycles n).hom aQCycle).hom
        ((Cℚ.iCycles n).hom zQCycle) =
          ((Dℤ.iCycles n).hom aC).hom ((Cℤ.iCycles n).hom zC) := by
      have hEval := congrArg (fun f => f.hom ((Cℤ.iCycles n).hom zC)) hEvalMap
      change (R.map ((Dℚ.iCycles n).hom aQCycle)).hom
          ((G.f n).hom ((Cℤ.iCycles n).hom zC)) =
        κ.hom (fℤ.hom ((Cℤ.iCycles n).hom zC)) at hEval
      change (R.map ((Dℚ.iCycles n).hom aQCycle)).hom
          ((R.map (Cℚ.iCycles n)).hom zQCycle) =
        (Int.castRingHom ℚ) (fℤ.hom ((Cℤ.iCycles n).hom zC))
      rw [hGvalue, hEval, hκCast]
    calc
      ((T.singularKronecker ℤ n a).hom zH : ℚ) =
          (((Dℤ.iCycles n).hom aC).hom ((Cℤ.iCycles n).hom zC) : ℚ) := by
            exact_mod_cast hIntEval
      _ = ((Dℚ.iCycles n).hom aQCycle).hom ((Cℚ.iCycles n).hom zQCycle) := by
            exact hCycleEval.symm
      _ = (T.singularKronecker ℚ n ((integralCoefficientMap T n).hom a)).hom zQ := hRatEval.symm
  have hHomology := HodgeAtoms.uliftHomologyCoefficientMapComparison
    (Int.castRingHom ℚ) T n c
  have hCoeffMap :
      ModuleCat.ofHom (ULift.moduleEquiv.toLinearMap : ULift.{0} ℤ →ₗ[ℤ] ℤ) ≫
          (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).1 =
        ModuleCat.ofHom
          ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
            ULift.moduleEquiv.toLinearMap) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).1 x.down
  dsimp only at hHomology
  rw [hCoeffMap] at hHomology
  calc
    ((T.singularKronecker ℤ n a).hom zH : ℚ) =
        (T.singularKronecker ℚ n ((integralCoefficientMap T n).hom a)).hom zQ := hCoeff
    _ = (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n
          ((integralCoefficientMap T n).hom a)).hom
          ((((ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)).singularHomologyFunctorObjCompIso
              (ModuleCat.of ℚ ℚ) n).inv.app T).hom
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
                (ModuleCat.ofHom
                  ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
                    ULift.moduleEquiv.toLinearMap))).app T).hom c)) := by
          exact congrArg (fun x =>
            (T.singularKronecker ℚ n ((integralCoefficientMap T n).hom a)).hom x)
            hHomology.symm

end HodgeAtoms
