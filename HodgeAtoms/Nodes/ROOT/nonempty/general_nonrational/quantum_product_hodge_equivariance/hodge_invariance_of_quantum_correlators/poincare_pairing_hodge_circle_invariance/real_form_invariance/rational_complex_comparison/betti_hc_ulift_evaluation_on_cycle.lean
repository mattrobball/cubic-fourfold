module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso

public section

open CategoryTheory AlgebraicTopology.Singular Convexity

namespace HodgeAtoms

/-- Evaluation after the Betti/HC comparison can be computed with a lifted Betti cocycle
on the simplex coefficients of a representative of the given homology class. -/
@[blueprint "betti_hc_ulift_evaluation_on_cycle"]
theorem betti_hc_ulift_evaluation_on_cycle
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsProper Y.hom] [AlgebraicGeometry.IsProjective Y.hom]
    [AlgebraicGeometry.Smooth Y.hom] (K : Type) [Field K] (n : ℕ) :
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let L := T.singularCochainComplex (ModuleCat.of K (ULift K)) K (ModuleCat.of K (ULift K))
    let S := SingularChainComplex K T
    let e := (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n).mapIso
      (Classical.choose (betti_hc_cochain_comparison K) T)
    ∀ (u : L.cycles n) (x : S.cycles n) (z : C(StdSimplex ℝ (Fin (n + 1)), T) →₀ ℤ),
      S.iCycles n x = z.sum (fun σ m =>
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom (m : K)) →
      cohomologyEquivDualHomology K T n
        (e.hom ((actualComplexPointSingularCohomologyULiftIso Y K n).hom (L.homologyπ n u)))
        (S.homologyπ n x) =
      z.sum (fun σ m => (m : K) *
        ((((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K (ULift K))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ) ≫
          (L.iCycles n u : ((TopCat.toSSet.obj T).chainComplex
            (ModuleCat.of K (ULift K))).X n ⟶ ModuleCat.of K (ULift K))).hom (ULift.up 1)).down)) := by
  classical
  intro T L S e u x z hx
  let L₀ := T.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)
  let F := AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} K)
  let eR := (ULift.moduleEquiv : ULift.{0} K ≃ₗ[K] K).toModuleIso
  let eChain : (F.obj (ModuleCat.of K (ULift.{0} K))).obj T ≅
      (F.obj (ModuleCat.of K K)).obj T := (F.mapIso eR).app T
  let cochainUL : CochainComplex (ModuleCat.{0} K) ℕ :=
    ((F.obj (ModuleCat.of K (ULift.{0} K))).obj T).linearYonedaObj K
      (ModuleCat.of K (ULift.{0} K))
  let cochainQ : CochainComplex (ModuleCat.{0} K) ℕ :=
    ((F.obj (ModuleCat.of K K)).obj T).linearYonedaObj K (ModuleCat.of K K)
  let qToUliftChain : CochainComplex (ModuleCat.{0} K) ℕ :=
    ((F.obj (ModuleCat.of K (ULift.{0} K))).obj T).linearYonedaObj K (ModuleCat.of K K)
  let eInput : cochainQ ≅ qToUliftChain := by
    simpa [cochainQ, qToUliftChain, TauCeti.ChainComplex.linearYonedaFunctor_obj] using
      (TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).mapIso eChain.op
  let eOutput : cochainUL ≅ qToUliftChain := {
    hom := ((F.obj (ModuleCat.of K (ULift.{0} K))).obj T).linearYonedaObjMap K eR.hom
    inv := ((F.obj (ModuleCat.of K (ULift.{0} K))).obj T).linearYonedaObjMap K eR.inv
    hom_inv_id := by
      rw [← ChainComplex.linearYonedaObjMap_comp, Iso.hom_inv_id,
        ChainComplex.linearYonedaObjMap_id]
    inv_hom_id := by
      rw [← ChainComplex.linearYonedaObjMap_comp, Iso.inv_hom_id,
        ChainComplex.linearYonedaObjMap_id]
  }
  let eCochain := eOutput ≪≫ eInput.symm
  let v : L₀.cycles n := HomologicalComplex.cyclesMap eCochain.hom n u
  have hactual : actualComplexPointSingularCohomologyULiftIso Y K n =
      (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n).mapIso eCochain := by
    rfl
  have hclass :
      (actualComplexPointSingularCohomologyULiftIso Y K n).hom.hom (L.homologyπ n u) =
        L₀.homologyπ n v := by
    have h := HomologicalComplex.homologyπ_naturality eCochain.hom n
    have h' := congrArg (fun f : L.cycles n ⟶ L₀.homology n => f.hom u) h
    have hactual' :
        (actualComplexPointSingularCohomologyULiftIso Y K n).hom.hom (L.homologyπ n u) =
          (HomologicalComplex.homologyMap eCochain.hom n) (L.homologyπ n u) := by
      rw [hactual]
      rfl
    rw [hactual']
    exact h'
  let b : ∀ (X : TopCat) (j : ℕ),
      (C(StdSimplex ℝ (Fin (j + 1)), X) →₀ K) ≃ₗ[K]
        (SingularChainComplex K X).X j := fun X j =>
    (Finsupp.mapDomain.linearEquiv K K
      (TopCat.toSSetObjEquiv X (.op (SimplexCategory.mk j))).symm).trans
      (CategoryTheory.Limits.IsColimit.coconePointUniqueUpToIso
        (ModuleCat.finsuppCoconeIsColimit K K
          ((TopCat.toSSet.obj X).obj (.op (SimplexCategory.mk j))))
        ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of K K) j)).toLinearEquiv
  have hcomparison := Classical.choose_spec (betti_hc_cochain_comparison K)
  rcases hcomparison with ⟨c, hcochainNat, hchainNat, hbaseAll, hfinalAll⟩
  rcases hbaseAll T with ⟨hbasis, hdiff⟩
  rcases hfinalAll n with ⟨_, ⟨hpairAll, _⟩⟩
  have hpair := hpairAll T
  let φ : LinearMap.ker ((L₀.sc n).g.hom) := (L₀.sc n).moduleCatCyclesIso.hom v
  let zK := z.sum (fun σ m => Finsupp.single σ (m : K))
  have hbmap : b T n zK = z.sum (fun σ m =>
      ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
        ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom (m : K)) := by
    classical
    simp only [zK, Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    exact hbasis n σ (z σ)
  have hchain : b T n zK = S.iCycles n x := by
    rw [hbmap]
    exact hx.symm
  have hcycle : ((SingularChainComplex K T).sc n).g.hom (b T n zK) = 0 := by
    rw [hchain]
    change ((S.sc n).g).hom (((S.sc n).iCycles).hom x) = 0
    exact ConcreteCategory.congr_hom ((S.sc n).iCycles_g) x
  have hp := hpair φ zK hcycle
  have hα : (L₀.sc n).moduleCatHomologyClass φ = L₀.homologyπ n v := by
    have h := ConcreteCategory.congr_hom ((L₀.sc n).moduleCatCyclesIso_inv_π) φ
    change (L₀.sc n).moduleCatHomologyIso.inv.hom
        ((L₀.sc n).moduleCatLeftHomologyData.π.hom φ) =
      (L₀.sc n).homologyπ ((L₀.sc n).moduleCatCyclesIso.inv φ) at h
    calc
      (L₀.sc n).moduleCatHomologyClass φ =
          (L₀.sc n).moduleCatHomologyIso.inv.hom
            ((L₀.sc n).moduleCatLeftHomologyData.π.hom φ) := by rfl
      _ = (L₀.sc n).homologyπ ((L₀.sc n).moduleCatCyclesIso.inv φ) := h.symm
      _ = L₀.homologyπ n v := by
        change (L₀.sc n).homologyπ (ModuleCat.Hom.hom
            ((L₀.sc n).moduleCatCyclesIso.hom ≫ (L₀.sc n).moduleCatCyclesIso.inv) v) =
          (L₀.sc n).homologyπ v
        rw [Iso.hom_inv_id, ModuleCat.id_apply]
  have hEval (σ : C(StdSimplex ℝ (Fin (n + 1)), T)) :
      φ.val.hom (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
        ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1) =
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K (ULift K))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ) ≫
          (L.iCycles n u : ((TopCat.toSSet.obj T).chainComplex
            (ModuleCat.of K (ULift K))).X n ⟶ ModuleCat.of K (ULift K))).hom
            (ULift.up 1)).down := by
    have hA : (eOutput.hom.f n).hom (L.iCycles n u) =
        (L.iCycles n u) ≫ eR.hom :=
      ((F.obj (ModuleCat.of K (ULift K))).obj T).linearYonedaObjMap_f_hom_apply
        K eR.hom n (L.iCycles n u)
    have hB (g : qToUliftChain.X n) :
        (eInput.symm.hom.f n).hom g = eChain.inv.f n ≫ g := by
      change (((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
        eChain.inv.op).f n).hom g = _
      exact TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply
        (X := Opposite.op ((F.obj (ModuleCat.of K (ULift K))).obj T))
        (X' := Opposite.op ((F.obj (ModuleCat.of K K)).obj T))
        K (ModuleCat.of K K) eChain.inv.op n g
    have hι : (TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
        ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ) ≫ eChain.inv.f n =
        eR.inv ≫ (TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K (ULift K))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ) := by
      simp [eChain, F, AlgebraicTopology.singularChainComplexFunctor,
        SSet.chainComplexFunctor, SSet.ιChainComplex]
    have hcomp : (eCochain.hom.f n).hom (L.iCycles n u) =
        eChain.inv.f n ≫ (L.iCycles n u) ≫ eR.hom := by
      change (eInput.symm.hom.f n).hom ((eOutput.hom.f n).hom (L.iCycles n u)) = _
      rw [hB, hA]
      rfl
    have hmap := HomologicalComplex.moduleCat_iCycles_cyclesMap_apply
      (K := L) (L := L₀) n eCochain.hom u
    have hmap' := congrArg
      (fun f : L₀.X n => f.hom
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1)) hmap
    have hι' : (eChain.inv.f n).hom
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1) =
        (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K (ULift K))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom
            (eR.inv.hom 1)) := by
      have hh := ConcreteCategory.congr_hom hι (1 : K)
      change (eChain.inv.f n).hom
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
            ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1) =
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K (ULift K))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom (eR.inv.hom 1) at hh
      exact hh
    change ((L₀.iCycles n v).hom
      (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
        ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1)) = _
    dsimp only [v]
    calc
      ((L₀.iCycles n (HomologicalComplex.cyclesMap eCochain.hom n u)).hom
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
            ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1)) =
          ((eCochain.hom.f n).hom (L.iCycles n u)).hom
            (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
              ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1) := hmap'
      _ = (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K (ULift K))
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ) ≫
          (L.iCycles n u : ((TopCat.toSSet.obj T).chainComplex
            (ModuleCat.of K (ULift K))).X n ⟶ ModuleCat.of K (ULift K))).hom
            (ULift.up 1)).down := by
              rw [hcomp]
              change eR.hom.hom ((L.iCycles n u).hom
                ((eChain.inv.f n).hom
                  (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
                    ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1))) = _
              rw [hι']
              rw [show eR.inv.hom (1 : K) = (ULift.up 1 : ULift K) by rfl]
              rfl
  have hchainRep : (⟨b T n zK, hcycle⟩ : LinearMap.ker ((S.sc n).g.hom)) =
      (S.sc n).moduleCatCyclesIso.hom x := by
    apply Subtype.ext
    change b T n zK = (S.sc n).iCycles.hom x
    exact hchain
  have hpairChain : (S.sc n).moduleCatHomologyClass
      (⟨b T n zK, hcycle⟩ : LinearMap.ker ((S.sc n).g.hom)) = S.homologyπ n x := by
    rw [hchainRep]
    have h := ConcreteCategory.congr_hom ((S.sc n).moduleCatCyclesIso_inv_π)
      ((S.sc n).moduleCatCyclesIso.hom x)
    change (S.sc n).moduleCatHomologyIso.inv.hom
        ((S.sc n).moduleCatLeftHomologyData.π.hom ((S.sc n).moduleCatCyclesIso.hom x)) =
      (S.sc n).homologyπ ((S.sc n).moduleCatCyclesIso.inv ((S.sc n).moduleCatCyclesIso.hom x)) at h
    calc
      (S.sc n).moduleCatHomologyClass ((S.sc n).moduleCatCyclesIso.hom x) =
          (S.sc n).moduleCatHomologyIso.inv.hom
            ((S.sc n).moduleCatLeftHomologyData.π.hom ((S.sc n).moduleCatCyclesIso.hom x)) := by rfl
      _ = (S.sc n).homologyπ ((S.sc n).moduleCatCyclesIso.inv ((S.sc n).moduleCatCyclesIso.hom x)) := h.symm
      _ = S.homologyπ n x := by
        change (S.sc n).homologyπ (ModuleCat.Hom.hom
            ((S.sc n).moduleCatCyclesIso.hom ≫ (S.sc n).moduleCatCyclesIso.inv) x) =
          (S.sc n).homologyπ x
        rw [Iso.hom_inv_id, ModuleCat.id_apply]
  have hEvalSum : φ.val.hom (b T n zK) = z.sum (fun σ m => (m : K) *
      ((((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K (ULift K))
        ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ) ≫
        (L.iCycles n u : ((TopCat.toSSet.obj T).chainComplex
          (ModuleCat.of K (ULift K))).X n ⟶ ModuleCat.of K (ULift K))).hom
          (ULift.up 1)).down)) := by
    classical
    rw [hbmap]
    simp only [Finsupp.sum, map_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    have hgen : ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
        ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom (z σ : K) =
        (z σ : K) • ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom 1 := by
      simpa using (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
        ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk n))).symm σ)).hom).map_smul
          (z σ : K) (1 : K)
    rw [hgen, map_smul, smul_eq_mul, hEval σ]
  rw [hclass, ← hα, ← hpairChain]
  exact (hp.2).trans hEvalSum

end HodgeAtoms
