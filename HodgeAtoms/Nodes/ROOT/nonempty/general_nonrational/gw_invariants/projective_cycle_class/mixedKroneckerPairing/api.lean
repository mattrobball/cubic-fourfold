module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass

public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- With rational coefficients on both sides, the mixed pairing is ordinary Kronecker
evaluation. -/
theorem mixedKroneckerPairing_rat_apply (T : TopCat.{0}) (n : ℕ)
    (x : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
    (c : Homology ℚ T n) :
    mixedKroneckerPairing ℚ T n x c =
      (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n x).hom c := by
  let F := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℚ)
  let A := SingularChainComplex ℚ T
  let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of ℚ ℚ) :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ ℚ) _ _
      { toFun := algebraMap ℚ ℚ
        map_add' := (algebraMap ℚ ℚ).map_add
        map_smul' := (algebraMap ℚ ℚ).map_mul }
  let chainMap : A ⟶ (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj A :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app (TopCat.toSSet.obj T) ≫
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℚ ℚ)).inv.app
        (TopCat.toSSet.obj T)
  let B := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj A
  let compare : B.homology n ⟶ F.obj (A.homology n) := ((A.sc n).mapHomologyIso F).hom
  let extend : A.homology n ⟶ F.obj (A.homology n) :=
    HomologicalComplex.homologyMap chainMap n ≫ compare
  let η : F ≅ 𝟭 (ModuleCat.{0} ℚ) :=
    ModuleCat.restrictScalarsId' (algebraMap ℚ ℚ) Algebra.algebraMap_self
  have hη (M : ModuleCat.{0} ℚ) (r : M) : (η.inv.app M).hom r = r := by
    change η.inv.app M r = r
    simp only [η, ModuleCat.restrictScalarsId'_inv_app]
    exact ModuleCat.restrictScalarsId'App_inv_apply (algebraMap ℚ ℚ)
      Algebra.algebraMap_self M r
  have hcoeff : coeff = η.inv.app (ModuleCat.of ℚ ℚ) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change algebraMap ℚ ℚ r = (η.inv.app (ModuleCat.of ℚ ℚ)).hom r
    rw [Algebra.algebraMap_self_apply, hη]
  have hchain (j : ℕ) : chainMap.f j = η.inv.app (A.X j) := by
    apply SSet.chainComplex_hom_ext
    intro σ
    let ι := (TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of ℚ ℚ) σ
    have hι : ι ≫ chainMap.f j = coeff ≫ F.map ι := by
      change ι ≫
          ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app
              (TopCat.toSSet.obj T)).f j ≫
            ((SSet.chainComplexFunctorObjCompMapIso F
                (ModuleCat.of ℚ ℚ)).inv.app (TopCat.toSSet.obj T)).f j) = _
      dsimp only [ι]
      rw [← Category.assoc, SSet.ιChainComplex_chainComplexFunctor_map_app_f,
        Category.assoc, SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f]
    change ι ≫ chainMap.f j = ι ≫ η.inv.app (A.X j)
    exact hι.trans ((congrArg (· ≫ F.map ι) hcoeff).trans (η.inv.naturality ι).symm)
  have hcycles :
      HomologicalComplex.cyclesMap chainMap n ≫ ((A.sc n).mapCyclesIso F).hom =
        η.inv.app (A.cycles n) := by
    apply (cancel_mono (F.map (A.iCycles n))).mp
    calc
      _ = A.iCycles n ≫ η.inv.app (A.X n) := by
        rw [Category.assoc, F.mapCyclesIso_hom_comp_map_iCycles,
          HomologicalComplex.cyclesMap_i, hchain]
      _ = _ := η.inv.naturality (A.iCycles n)
  have hπ : B.homologyπ n ≫ compare =
      ((A.sc n).mapCyclesIso F).hom ≫ F.map (A.homologyπ n) :=
    (ShortComplex.homologyπ_comp_mapHomologyIso_hom (A.sc n)) F
  have hext : extend = η.inv.app (A.homology n) := by
    apply (cancel_epi (A.homologyπ n)).mp
    change A.homologyπ n ≫ (HomologicalComplex.homologyMap chainMap n ≫ compare) = _
    rw [HomologicalComplex.homologyπ_naturality_assoc, hπ, ← Category.assoc, hcycles]
    exact (η.inv.naturality (A.homologyπ n)).symm
  have hc : (extend.hom c : Homology ℚ T n) = c := by
    rw [hext]
    exact hη (A.homology n) c
  change (T.singularKronecker ℚ n x).hom (extend.hom c) = _
  exact congrArg (fun z => (T.singularKronecker ℚ n x).hom z) hc

end HodgeAtoms
