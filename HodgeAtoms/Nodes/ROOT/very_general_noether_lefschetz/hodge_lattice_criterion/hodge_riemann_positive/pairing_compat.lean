module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
import TauCeti.Algebra.Homology.ModuleCat.Basic

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff TensorProduct

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter. -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- Kronecker evaluation commutes with coefficient change `ℤ → ℂ`: evaluating the
coefficient-changed class on the coefficient-changed homology class is the cast of the
integral evaluation. -/
theorem HodgeAtoms.pairingCompat_kronecker_intCast_complex (T : TopCat.{0}) (n : ℕ)
    (α : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n)
    (z : AlgebraicTopology.Singular.Homology ℤ T n) :
    ((T.singularKronecker ℤ n α).hom z : ℂ) =
      (T.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ n
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
          ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
                (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv α)))).hom
        ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n z) := by
  classical
  let Dℤ := T.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
  have hRepA : ∃ x : Dℤ.cycles n, Dℤ.homologyπ n x = α :=
    HomologicalComplex.moduleCat_homologyπ_surjective Dℤ n α
  let zH : AlgebraicTopology.Singular.Homology ℤ T n := z
  let Cℤ := (TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℤ ℤ)
  have hRepZ : ∃ x : Cℤ.cycles n, Cℤ.homologyπ n x = zH :=
    HomologicalComplex.moduleCat_homologyπ_surjective Cℤ n zH
  let zCplx : AlgebraicTopology.Singular.Homology ℂ T n :=
    ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1 T n) zH
  have hCoeff :
      ((T.singularKronecker ℤ n α).hom zH : ℂ) =
        (T.singularKronecker ℂ n
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
              (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
            (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n).hom
              (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
                  (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv α)))).hom zCplx := by
    obtain ⟨aC, haC⟩ := hRepA
    obtain ⟨zcyc, hzC⟩ := hRepZ
    let Dℂ := T.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
    let Cℂ := (TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℂ ℂ)
    let R := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
    let eℤ := (HodgeAtoms.singularCochainULiftIso ℤ T).1
    let eℂ := (HodgeAtoms.singularCochainULiftIso ℂ T).1
    let P := HodgeAtoms.singularCoefficientChange.{0} (Int.castRingHom ℂ) T
    let F := eℤ.inv ≫ P.1.1 ≫
        ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map eℂ.hom)
    let G := (HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.1 T
    let DUℂ := T.singularCochainComplex (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ))
    let aCC : R.obj (Dℂ.cycles n) :=
      ((Dℂ.sc n).mapCyclesIso R).hom.hom
        ((HomologicalComplex.cyclesMap F n).hom aC)
    let zCC : R.obj (Cℂ.cycles n) :=
      ((Cℂ.sc n).mapCyclesIso R).hom.hom
        ((HomologicalComplex.cyclesMap G n).hom zcyc)
    have hgen : ∀ (S : ShortComplex (ModuleCat.{0} ℂ)),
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
          HomologicalComplex.homologyMap F n ≫ ((Dℂ.sc n).mapHomologyIso R).hom =
        HomologicalComplex.cyclesMap F n ≫ ((Dℂ.sc n).mapCyclesIso R).hom ≫
          R.map (Dℂ.sc n).homologyπ := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (eq_whisker (HomologicalComplex.homologyπ_naturality F n) _).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (whisker_eq _ (hgen (Dℂ.sc n))).trans ?_
      exact (Category.assoc _ _ _).symm
    have hchange : ∀ x : T.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n,
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            eℂ).hom ((P.1.2 n).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
            eℤ).inv x))) =
          ((HomologicalComplex.homologyMap F n ≫ ((Dℂ.sc n).mapHomologyIso R).hom).hom) x := by
      intro x
      have hnat :
          HomologicalComplex.homologyMap
              ((R.mapHomologicalComplex (ComplexShape.up ℕ)).map eℂ.hom) n ≫
            ((Dℂ.sc n).mapHomologyIso R).hom =
          ((DUℂ.sc n).mapHomologyIso R).hom ≫
            R.map (HomologicalComplex.homologyMap eℂ.hom n) :=
        ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).map
            eℂ.hom) R
      have hcomp :
          HomologicalComplex.homologyMap F n ≫ ((Dℂ.sc n).mapHomologyIso R).hom =
            HomologicalComplex.homologyMap eℤ.inv n ≫
              P.1.2 n ≫
                R.map (HomologicalComplex.homologyMap eℂ.hom n) := by
        rw [P.2.2 n]
        simp only [F, HomologicalComplex.homologyMap_comp, Category.assoc, hnat]
        rfl
      rw [hcomp]
      rfl
    have haQ : (R.map (Dℂ.sc n).homologyπ).hom aCC =
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
          (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n).hom
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
                (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv α))) := by
      have h := congrArg (fun f => f aC) hAmap
      have step1 : (R.map (Dℂ.sc n).homologyπ).hom aCC =
          ((HomologicalComplex.homologyMap F n ≫
            ((Dℂ.sc n).mapHomologyIso R).hom).hom) α := by
        have h2 : ((HomologicalComplex.homologyMap F n ≫
              ((Dℂ.sc n).mapHomologyIso R).hom).hom) ((Dℤ.homologyπ n).hom aC) =
            ((HomologicalComplex.homologyMap F n ≫
              ((Dℂ.sc n).mapHomologyIso R).hom).hom) α :=
          congrArg _ haC
        change (R.map (Dℂ.sc n).homologyπ).hom
            (((Dℂ.sc n).mapCyclesIso R).hom.hom
              ((HomologicalComplex.cyclesMap F n).hom aC)) =
          ((HomologicalComplex.homologyMap F n ≫
            ((Dℂ.sc n).mapHomologyIso R).hom).hom) α
        exact h.symm.trans h2
      rw [step1]
      exact (hchange α).symm
    have hZmap : Cℤ.homologyπ n ≫
          HomologicalComplex.homologyMap G n ≫ ((Cℂ.sc n).mapHomologyIso R).hom =
        HomologicalComplex.cyclesMap G n ≫ ((Cℂ.sc n).mapCyclesIso R).hom ≫
          R.map (Cℂ.sc n).homologyπ := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (eq_whisker (HomologicalComplex.homologyπ_naturality G n) _).trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine (whisker_eq _ (hgen (Cℂ.sc n))).trans ?_
      exact (Category.assoc _ _ _).symm
    have hzQ' : (R.map (Cℂ.sc n).homologyπ).hom zCC =
        ((HomologicalComplex.homologyMap G n ≫ ((Cℂ.sc n).mapHomologyIso R).hom).hom) zH := by
      have h := congrArg (fun f => f zcyc) hZmap
      calc
        (R.map (Cℂ.sc n).homologyπ).hom zCC =
            ((HomologicalComplex.homologyMap G n ≫
              ((Cℂ.sc n).mapHomologyIso R).hom).hom) ((Cℤ.homologyπ n).hom zcyc) := by
          change (R.map (Cℂ.sc n).homologyπ).hom
              (((Cℂ.sc n).mapCyclesIso R).hom.hom
                ((HomologicalComplex.cyclesMap G n).hom zcyc)) =
            ((HomologicalComplex.homologyMap G n ≫
              ((Cℂ.sc n).mapHomologyIso R).hom).hom) ((Cℤ.homologyπ n).hom zcyc)
          exact h.symm
        _ = ((HomologicalComplex.homologyMap G n ≫
              ((Cℂ.sc n).mapHomologyIso R).hom).hom) zH := by
          exact congrArg _ hzC
    have hSem :
        ((ModuleCat.semilinearMapAddEquiv (Int.castRingHom ℂ)
          (AlgebraicTopology.Singular.Homology ℤ T n)
          (AlgebraicTopology.Singular.Homology ℂ T n)).symm
          (HomologicalComplex.homologyMap G n ≫ ((Cℂ.sc n).mapHomologyIso R).hom)) zH = zCplx := by
      have hcontract :=
        (HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.2.2.2.2.2.2.2.1 T n
      simp only [Iso.symm_inv,
        CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app] at hcontract
      exact (DFunLike.congr_fun hcontract zH).symm
    have hzQ : (R.map (Cℂ.sc n).homologyπ).hom zCC = zCplx := by
      rw [hzQ', ← hSem]
      exact (ModuleCat.semilinearMapAddEquiv_symm_apply_apply
        (Int.castRingHom ℂ) (AlgebraicTopology.Singular.Homology ℤ T n)
        (AlgebraicTopology.Singular.Homology ℂ T n)
        (HomologicalComplex.homologyMap G n ≫ ((Cℂ.sc n).mapHomologyIso R).hom)
        zH).symm
    have hIntEval : (T.singularKronecker ℤ n α).hom zH =
        ((Dℤ.iCycles n).hom aC).hom ((Cℤ.iCycles n).hom zcyc) := by
      have h := congrArg (fun f => f.hom zcyc)
        (TopCat.singularKronecker_homologyπ T ℤ n aC)
      rw [← hzC, ← haC]
      change ((Cℤ.homologyπ n ≫ T.singularKronecker ℤ n
          ((Dℤ.homologyπ n).hom aC)).hom) zcyc =
        ((Cℤ.iCycles n ≫ Dℤ.iCycles n aC).hom) zcyc
      exact h
    let aCCyc : Dℂ.cycles n := aCC
    let zCCyc : Cℂ.cycles n := zCC
    have haQCycle : (Dℂ.homologyπ n).hom aCCyc =
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
          (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n).hom
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
                (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv α))) := by
      change (R.map (Dℂ.sc n).homologyπ).hom aCC = _
      exact haQ
    have hzQCycle : (Cℂ.homologyπ n).hom zCCyc = zCplx := by
      change (R.map (Cℂ.sc n).homologyπ).hom zCC = _
      exact hzQ
    have hCEval : (T.singularKronecker ℂ n
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
          (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n).hom
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
                (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv α)))).hom zCplx =
          ((Dℂ.iCycles n).hom aCCyc).hom ((Cℂ.iCycles n).hom zCCyc) := by
      have h := congrArg (fun f => f.hom zCCyc)
        (TopCat.singularKronecker_homologyπ T ℂ n aCCyc)
      rw [← hzQCycle, ← haQCycle]
      change ((Cℂ.homologyπ n ≫ T.singularKronecker ℂ n
          ((Dℂ.homologyπ n).hom aCCyc)).hom) zCCyc =
        ((Cℂ.iCycles n ≫ Dℂ.iCycles n aCCyc).hom) zCCyc
      exact h
    have hFcycle :
        (HomologicalComplex.cyclesMap F n ≫ ((Dℂ.sc n).mapCyclesIso R).hom) ≫
            R.map ((Dℂ.sc n).iCycles) =
          Dℤ.iCycles n ≫ F.f n := by
      refine (Category.assoc _ _ _).trans ?_
      refine (whisker_eq _ (ShortComplex.mapCyclesIso_hom_iCycles (Dℂ.sc n) R)).trans ?_
      exact HomologicalComplex.cyclesMap_i F n
    have hGcycle :
        (HomologicalComplex.cyclesMap G n ≫ ((Cℂ.sc n).mapCyclesIso R).hom) ≫
            R.map ((Cℂ.sc n).iCycles) =
          Cℤ.iCycles n ≫ G.f n := by
      refine (Category.assoc _ _ _).trans ?_
      refine (whisker_eq _ (ShortComplex.mapCyclesIso_hom_iCycles (Cℂ.sc n) R)).trans ?_
      exact HomologicalComplex.cyclesMap_i G n
    have hFvalue :
        (R.map (Dℂ.iCycles n)).hom aCCyc =
          (F.f n).hom ((Dℤ.iCycles n).hom aC) := by
      have h := congrArg (fun f => f.hom aC) hFcycle
      change (R.map (Dℂ.iCycles n)).hom aCCyc =
        (F.f n).hom ((Dℤ.iCycles n).hom aC) at h
      exact h
    have hGvalue :
        (R.map (Cℂ.iCycles n)).hom zCCyc =
          (G.f n).hom ((Cℤ.iCycles n).hom zcyc) := by
      have h := congrArg (fun f => f.hom zcyc) hGcycle
      change (R.map (Cℂ.iCycles n)).hom zCCyc =
        (G.f n).hom ((Cℤ.iCycles n).hom zcyc) at h
      exact h
    let fℤ := (Dℤ.iCycles n).hom aC
    let fZLift := (eℤ.inv.f n).hom fℤ
    let fCLift := (P.1.1.f n).hom fZLift
    have hFcochain : (Dℂ.iCycles n).hom aCCyc =
        (R.map (eℂ.hom.f n)).hom fCLift := by
      change (R.map (Dℂ.iCycles n)).hom aCCyc = _
      change (R.map (Dℂ.iCycles n)).hom aCCyc = (F.f n).hom fℤ at hFvalue
      change (R.map (Dℂ.iCycles n)).hom aCCyc =
        (R.map (eℂ.hom.f n)).hom ((P.1.1.f n).hom ((eℤ.inv.f n).hom fℤ)) at hFvalue
      exact hFvalue
    have hVal (σ : (TopCat.toSSet.obj T).obj (Opposite.op (SimplexCategory.mk n))) :
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ ≫
          (Dℂ.iCycles n).hom aCCyc).hom 1 =
          (Int.castRingHom ℂ)
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ fℤ).hom 1) := by
      have hIntIso : (eℤ.hom.f n).hom fZLift = fℤ := by
        exact congrArg (fun g => g.hom fℤ)
          (congrArg (fun E => E.f n) (Iso.inv_hom_id eℤ))
      calc
        _ = ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℂ ℂ) σ ≫
            (eℂ.hom.f n).hom fCLift).hom 1 := by
          rw [hFcochain]
          rfl
        _ = (((TopCat.toSSet.obj T).ιChainComplex
              (R := ModuleCat.of ℂ (ULift ℂ)) σ ≫ fCLift).hom (ULift.up 1)).down :=
          (HodgeAtoms.singularCochainULiftIso ℂ T).2 n fCLift σ
        _ = (Int.castRingHom ℂ)
            (((TopCat.toSSet.obj T).ιChainComplex
              (R := ModuleCat.of ℤ (ULift ℤ)) σ ≫ fZLift).hom (ULift.up 1)).down :=
          P.2.1 n fZLift σ
        _ = (Int.castRingHom ℂ)
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ fℤ).hom 1) := by
          rw [← hIntIso]
          exact congrArg (Int.castRingHom ℂ) ((HodgeAtoms.singularCochainULiftIso ℤ T).2 n fZLift σ).symm
    let κ := (HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℂ)).1
    have hκCast (b : ℤ) : κ.hom b = (Int.castRingHom ℂ) b :=
      (HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).1 b
    have hEvalMap : G.f n ≫ R.map ((Dℂ.iCycles n).hom aCCyc) = fℤ ≫ κ := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro m
      let f :=
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫
          G.f n ≫ R.map ((Dℂ.iCycles n).hom aCCyc)).hom
      let g :=
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℤ ℤ) σ ≫ fℤ ≫ κ).hom
      change f m = g m
      have hGen1 :=
        (HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℂ)).2.2.2.1 T n σ (1 : ℤ)
      have h1 : f 1 = g 1 := by
        change (R.map ((Dℂ.iCycles n).hom aCCyc)).hom
            ((G.f n).hom (((TopCat.toSSet.obj T).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) σ).hom 1)) =
          κ.hom (fℤ.hom (((TopCat.toSSet.obj T).ιChainComplex
            (R := ModuleCat.of ℤ ℤ) σ).hom 1))
        rw [hGen1, hκCast, show (Int.castRingHom ℂ) (1 : ℤ) = 1 from map_one _]
        exact hVal σ
      calc
        f m = f (m • (1 : ℤ)) := by simp
        _ = m • f 1 := map_zsmul f m 1
        _ = m • g 1 := congrArg (fun x : ℂ => m • x) h1
        _ = g (m • (1 : ℤ)) := (map_zsmul g m 1).symm
        _ = g m := by simp
    have hCycleEval : ((Dℂ.iCycles n).hom aCCyc).hom
        ((Cℂ.iCycles n).hom zCCyc) =
          ((Dℤ.iCycles n).hom aC).hom ((Cℤ.iCycles n).hom zcyc) := by
      have hEval := congrArg (fun f => f.hom ((Cℤ.iCycles n).hom zcyc)) hEvalMap
      change (R.map ((Dℂ.iCycles n).hom aCCyc)).hom
          ((G.f n).hom ((Cℤ.iCycles n).hom zcyc)) =
        κ.hom (fℤ.hom ((Cℤ.iCycles n).hom zcyc)) at hEval
      change (R.map ((Dℂ.iCycles n).hom aCCyc)).hom
          ((R.map (Cℂ.iCycles n)).hom zCCyc) =
        (Int.castRingHom ℂ) (fℤ.hom ((Cℤ.iCycles n).hom zcyc))
      rw [hGvalue, hEval, hκCast]
    calc
      ((T.singularKronecker ℤ n α).hom zH : ℂ) =
          (((Dℤ.iCycles n).hom aC).hom ((Cℤ.iCycles n).hom zcyc) : ℂ) := by
            exact_mod_cast hIntEval
      _ = ((Dℂ.iCycles n).hom aCCyc).hom ((Cℂ.iCycles n).hom zCCyc) := by
            exact hCycleEval.symm
      _ = (T.singularKronecker ℂ n
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) n).mapIso
                (HodgeAtoms.singularCochainULiftIso ℂ T).1).hom
              (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) T).1.2 n).hom
                (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) n).mapIso
                    (HodgeAtoms.singularCochainULiftIso ℤ T).1).inv α)))).hom zCplx := hCEval.symm
  exact hCoeff


/-- The integral intersection pairing agrees with the real one on real images: `(B a b : ℝ) = q_R (toR a) (toR b)` for all `a b ∈ L`.

Notation shared by the statement: `X = V(F) ⊂ P⁵_ℂ` is the smooth cubic fourfold of the nonzero
homogeneous cubic `F`, `L = H⁴(X, ℤ)` is HodgeConjecture's integral singular cohomology of `X(ℂ)`,
`h ∈ H²(X, ℤ)` is the first Chern class of the restricted hyperplane bundle and `h² = h ∪ h`.
`B(a, b) = ⟨a ∪ b, [X(ℂ)]⟩ ∈ ℤ` is the integral intersection pairing against the complex-oriented
fundamental class. `toR : L → H⁴(X, ℝ)` and `toC : L → H⁴(X, ℂ)` are the coefficient maps induced by
`ℤ → ℝ` and `ℤ → ℂ` (Tau Ceti cohomology), `c : H⁴(X, ℝ) → H⁴(X, ℂ)` is induced by `ℝ → ℂ`,
`H^{2,2}(X) ⊆ H⁴(X, ℂ)` is the image of closed smooth `(2,2)`-forms under the de Rham class map,
and `q_R(v, w) = ⟨c v ∪ c w, [X(ℂ)]_ℂ⟩` is the real intersection pairing (`intersectionPairingExists`). -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.pairing_compat"]
theorem HodgeAtoms.hodgeRiemannPositive_pairingCompat
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let cup22 := fun (a : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2)
        (b : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2) ↦
      (HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4).inv
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℤ (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom a) ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom b))
    let h2 := cup22 h h
    let cup44 := fun (a : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4)
        (b : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4) ↦
      (HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 8).inv
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℤ (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).hom 4 4 8 rfl
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4).hom a) ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4).hom b))
    let fundamental := Classical.choose (ExistsUnique.exists
      (HodgeAtoms.integral_complex_fundamental_class 4 Y))
    let B : AlgebraicTopology.Singular.Cohomology ℤ X 4 → AlgebraicTopology.Singular.Cohomology ℤ X 4 → ℤ :=
      fun a b ↦ (X.integralKronecker 8
        ((X.integralCohomologyEquiv 8).symm
          ((HodgeAtoms.cochainModelComparison ℤ X 8).hom (cup44 a b))))
        (HodgeAtoms.IntegralKronecker.homologyComparison X 8
          ((HodgeAtoms.IntegralKronecker.homologyComparison X 8).symm fundamental))
    let EU : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 4 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 4).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4 ((EU ℝ).inv v))
    let toR : AlgebraicTopology.Singular.Cohomology ℤ X 4 → H4_R := fun a ↦
      (EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4
        ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 4).hom a)))
    let toC : AlgebraicTopology.Singular.Cohomology ℤ X 4 → H4_C := fun a ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) X).1.2 4
        ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 4).hom a)))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    let H22 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 2 2
    let pairings := Classical.choose (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
    let q_R := pairings.2
    ∀ a b : AlgebraicTopology.Singular.Cohomology ℤ X 4, (B a b : ℝ) = q_R (toR a) (toR b) := by
  intro _fourfold Y X _cp bundleData L hL h cup22 h2 cup44 fundamental B EU H4_R H4_C c toR toC H22 pairings q_R
  intro a b
  have hspec := Classical.choose_spec
    (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
  set a' := (HodgeAtoms.cochainModelComparison ℤ X 4).hom a with ha'def
  set b' := (HodgeAtoms.cochainModelComparison ℤ X 4).hom b with hb'def
  set β := X.singularCup ℤ
    (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).inv
    (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).hom 4 4 8 rfl a' b'
    with hβdef
  have hA : ∀ u : AlgebraicTopology.Singular.Cohomology ℤ X 4, c (toR u) = toC u := by
    intro u
    have hφ : (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ := by
      ext n
      simp
    have htower := HodgeAtoms.singularCoefficientChange_tower X 4 (Int.castRingHom ℝ)
      (algebraMap ℝ ℂ) ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 4).hom u))
    rw [hφ] at htower
    show (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4
        ((EU ℝ).inv ((EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4
          ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 4).hom u)))))) =
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) X).1.2 4
        ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 4).hom u)))
    have hcancel : (EU ℝ).inv ((EU ℝ).hom
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4
          ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 4).hom u)))) =
        ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4
          ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 4).hom u))) := by
      have hh := ConcreteCategory.congr_hom (EU ℝ).hom_inv_id
        (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4
          ((EU ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 4).hom u))))
      exact hh
    rw [hcancel]
    exact congrArg (fun w => (EU ℂ).hom w) htower
  have hcup' : (X.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl) (toC a) (toC b) =
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 8).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ X).1).hom
        (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) X).1.2 8).hom
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 8).mapIso
              (HodgeAtoms.singularCochainULiftIso ℤ X).1).inv β))) :=
    (HodgeAtoms.singularCoefficientChange_cup X (Int.castRingHom ℂ) 4 4 a' b').symm
  have hβ : (HodgeAtoms.cochainModelComparison ℤ X 8).hom (cup44 a b) = β := by
    show (HodgeAtoms.cochainModelComparison ℤ X 8).hom
        ((HodgeAtoms.cochainModelComparison ℤ X 8).inv β) = β
    have hh := ConcreteCategory.congr_hom (HodgeAtoms.cochainModelComparison ℤ X 8).inv_hom_id β
    simpa using hh
  have hB : B a b = (X.singularKronecker ℤ 8 β).hom fundamental := by
    show X.integralKronecker 8
        ((X.integralCohomologyEquiv 8).symm ((HodgeAtoms.cochainModelComparison ℤ X 8).hom (cup44 a b)))
        (HodgeAtoms.IntegralKronecker.homologyComparison X 8
          ((HodgeAtoms.IntegralKronecker.homologyComparison X 8).symm fundamental)) = _
    rw [hβ]
    have hfund : HodgeAtoms.IntegralKronecker.homologyComparison X 8
        ((HodgeAtoms.IntegralKronecker.homologyComparison X 8).symm fundamental) = fundamental :=
      AddEquiv.apply_symm_apply _ fundamental
    rw [hfund]
    exact TopCat.integralKronecker_integralCohomologyEquiv_symm X 8 β fundamental
  have hCD : (B a b : ℂ) =
      (X.singularKronecker ℂ 8
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ) 8).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ X).1).hom
          (((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℂ) X).1.2 8).hom
            (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 8).mapIso
                (HodgeAtoms.singularCochainULiftIso ℤ X).1).inv β)))).hom
        (HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8 fundamental) := by
    have hhelp := HodgeAtoms.pairingCompat_kronecker_intCast_complex X 8 β fundamental
    rw [hB, HodgeAtoms.integralToComplexHomology_eq]
    exact hhelp
  have hqR : ((q_R (toR a) (toR b) : ℝ) : ℂ) = pairings.1 (c (toR a)) (c (toR b)) :=
    hspec.2 (toR a) (toR b)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_intCast, hqR, hspec.1 (c (toR a)) (c (toR b)), hA a, hA b]
  show (B a b : ℂ) =
    (X.singularKronecker ℂ 8
      ((X.singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl) (toC a) (toC b))).hom
      (HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y) 8 fundamental)
  rw [hcup']
  exact hCD

end
