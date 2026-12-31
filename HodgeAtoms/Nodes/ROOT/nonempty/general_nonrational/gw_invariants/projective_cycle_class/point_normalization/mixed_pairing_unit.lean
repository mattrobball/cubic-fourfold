module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- The degree-zero cohomological unit takes value one on a rational singular vertex class. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.mixed_pairing_unit"]
theorem mixedKroneckerPairing_unit_vertex (K : Type) [CommRing K] [Algebra ℚ K]
    (T : TopCat.{0}) (x : T) :
    mixedKroneckerPairing K T 0 (T.singularCohomologyZeroOne (k := K))
      ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) x).hom 1) = 1 := by
  let F := ModuleCat.restrictScalars (algebraMap ℚ K)
  let coeff : ModuleCat.of ℚ ℚ ⟶ F.obj (ModuleCat.of K K) :=
    ModuleCat.semilinearMapAddEquiv (algebraMap ℚ K) _ _
      { toFun := algebraMap ℚ K
        map_add' := (algebraMap ℚ K).map_add
        map_smul' := (algebraMap ℚ K).map_mul }
  let X := TopCat.toSSet.obj T
  let v := TopCat.toSSetObj₀Equiv.symm x
  let Cℚ := X.chainComplex (ModuleCat.of ℚ ℚ)
  let CK := X.chainComplex (ModuleCat.of K K)
  let chainMap : Cℚ ⟶ (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj CK :=
    ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app X ≫
      (SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app X
  let extend : X.homology (ModuleCat.of ℚ ℚ) 0 ⟶ F.obj (X.homology (ModuleCat.of K K) 0) :=
    HomologicalComplex.homologyMap chainMap 0 ≫ ((CK.sc 0).mapHomologyIso F).hom
  have hChain₁ :
      X.ιChainComplex v ≫ (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map coeff).app X).f 0 =
        coeff ≫ X.ιChainComplex v := by
    simp [SSet.ιChainComplex, SSet.chainComplexFunctor]
  have hChain₂ :
      X.ιChainComplex v ≫
          ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app X).f 0 =
        F.map (X.ιChainComplex v) := by
    have hIso := SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f
      (X := X) (F := F) (R := ModuleCat.of K K) v
    have hInv :
        ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).hom.app X).f 0 ≫
          ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app X).f 0 = 𝟙 _ := by
      rw [← HomologicalComplex.comp_f, Iso.hom_inv_id_app, HomologicalComplex.id_f]
    calc
      X.ιChainComplex v ≫
          ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app X).f 0
        = (F.map (X.ιChainComplex v) ≫
            ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).hom.app X).f 0) ≫
          ((SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of K K)).inv.app X).f 0 := by
          rw [hIso]
      _ = F.map (X.ιChainComplex v) := by
          rw [Category.assoc, hInv]
          exact Category.comp_id _
  have hChain : X.ιChainComplex v ≫ chainMap.f 0 = coeff ≫ F.map (X.ιChainComplex v) := by
    dsimp only [chainMap]
    rw [HomologicalComplex.comp_f, ← Category.assoc, hChain₁, Category.assoc, hChain₂]
  have hCycles :
      Cℚ.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp) ≫
        HomologicalComplex.cyclesMap chainMap 0 ≫ ((CK.sc 0).mapCyclesIso F).hom =
      coeff ≫ F.map (CK.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)) := by
    let lQ := Cℚ.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)
    let lK := CK.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)
    change (lQ ≫ HomologicalComplex.cyclesMap chainMap 0) ≫ ((CK.sc 0).mapCyclesIso F).hom =
      coeff ≫ F.map lK
    rw [← Iso.eq_comp_inv]
    apply (cancel_mono ((CK.sc 0).map F).iCycles).1
    have hL :
        (lQ ≫ HomologicalComplex.cyclesMap chainMap 0) ≫ ((CK.sc 0).map F).iCycles =
          X.ιChainComplex v ≫ chainMap.f 0 := by
      exact (Category.assoc _ _ _).trans <|
        (congrArg (lQ ≫ ·) (HomologicalComplex.cyclesMap_i chainMap 0)).trans <|
          HomologicalComplex.liftCycles_i_assoc Cℚ (X.ιChainComplex v) 0 (by simp) (by simp) _
    have hR :
        ((coeff ≫ F.map lK) ≫ ((CK.sc 0).mapCyclesIso F).inv) ≫ ((CK.sc 0).map F).iCycles =
          coeff ≫ F.map (X.ιChainComplex v) := by
      rw [Category.assoc, Category.assoc, ShortComplex.mapCyclesIso_inv_comp_iCycles,
        ← F.map_comp]
      exact congrArg (coeff ≫ F.map ·)
        (HomologicalComplex.liftCycles_i CK (X.ιChainComplex v) 0 (by simp) (by simp))
    exact hL.trans (hChain.trans hR.symm)
  have hExtend :
      TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) x ≫ extend =
        coeff ≫ F.map (TauCeti.singularHomology₀Section (ModuleCat.of K K) x) := by
    rw [TauCeti.singularHomology₀Section_def, TauCeti.singularHomology₀Section_def,
      SSet.ιHomology₀_def, SSet.ιHomology₀_def]
    let lQ := Cℚ.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)
    let lK := CK.liftCycles (X.ιChainComplex v) 0 (by simp) (by simp)
    have hNat :
        Cℚ.homologyπ 0 ≫ HomologicalComplex.homologyMap chainMap 0 =
          HomologicalComplex.cyclesMap chainMap 0 ≫
            ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj CK).homologyπ 0 :=
      ShortComplex.homologyπ_naturality ((HomologicalComplex.shortComplexFunctor _ _ 0).map chainMap)
    have hMap :
        ((CK.sc 0).map F).homologyπ ≫ ((CK.sc 0).mapHomologyIso F).hom =
          ((CK.sc 0).mapCyclesIso F).hom ≫ F.map (CK.sc 0).homologyπ :=
      ShortComplex.homologyπ_comp_mapHomologyIso_hom (CK.sc 0) F
    calc
      (lQ ≫ Cℚ.homologyπ 0) ≫ extend
        = lQ ≫ (Cℚ.homologyπ 0 ≫ HomologicalComplex.homologyMap chainMap 0) ≫
            ((CK.sc 0).mapHomologyIso F).hom := by
          dsimp only [extend]
          rw [Category.assoc, Category.assoc]
      _ = lQ ≫ (HomologicalComplex.cyclesMap chainMap 0 ≫
            (((CK.sc 0).map F).homologyπ ≫ ((CK.sc 0).mapHomologyIso F).hom)) := by
          exact congrArg (lQ ≫ ·) ((congrArg (· ≫ ((CK.sc 0).mapHomologyIso F).hom) hNat).trans
            (Category.assoc _ _ _))
      _ = (lQ ≫ HomologicalComplex.cyclesMap chainMap 0 ≫ ((CK.sc 0).mapCyclesIso F).hom) ≫
            F.map (CK.homologyπ 0) := by
          exact (congrArg (lQ ≫ ·) (congrArg (HomologicalComplex.cyclesMap chainMap 0 ≫ ·) hMap)).trans
            (Category.assoc _ _ _).symm
      _ = (coeff ≫ F.map lK) ≫ F.map (CK.homologyπ 0) := by
          exact congrArg (· ≫ F.map (CK.homologyπ 0)) hCycles
      _ = coeff ≫ F.map (lK ≫ CK.homologyπ 0) := by
          rw [Category.assoc, ← F.map_comp]
  change (T.singularKronecker (R := ModuleCat.of K K) (M := ModuleCat.of K K) K 0
      (T.singularCohomologyZeroOne (k := K))).hom
    (extend.hom ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) x).hom 1)) = 1
  have hVal :
      extend.hom ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) x).hom 1) =
        (TauCeti.singularHomology₀Section (ModuleCat.of K K) x).hom 1 := by
    have h := congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ F.obj (X.homology (ModuleCat.of K K) 0) =>
      g.hom 1) hExtend
    change extend.hom ((TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) x).hom 1) =
      (TauCeti.singularHomology₀Section (ModuleCat.of K K) x).hom ((algebraMap ℚ K) 1) at h
    simpa only [map_one] using h
  rw [hVal]
  have hEval := TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := K) x
  rw [TauCeti.singularCohomologyZeroEval_apply] at hEval
  exact hEval

end HodgeAtoms
