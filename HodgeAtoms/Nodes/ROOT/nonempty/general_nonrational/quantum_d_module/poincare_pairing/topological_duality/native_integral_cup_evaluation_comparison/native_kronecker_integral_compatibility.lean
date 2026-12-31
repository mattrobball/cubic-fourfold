module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralChains
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular HomologicalComplex

attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- Kronecker evaluation commutes with the integral comparison and coefficient change. -/
@[blueprint "native_kronecker_integral_compatibility"]
theorem nativeKroneckerIntegralCompatibility (K : Type) [Field K] (T : TopCat.{0}) :
    let B := ModuleCat.of ℤ (ULift.{0} ℤ)
    let V := ModuleCat.of ℤ K
    let U := ModuleCat.of K K
    let A := T.singularCochainComplex U K U
    let I := T.singularCochainComplex B ℤ V
    let F := ModuleCat.restrictScalars (algebraMap ℤ K)
    let e := TopCat.singularCochainComplexIntChainsIso K T
    let h (j : ℕ) : F.obj (A.homology j) ≅ I.homology j :=
      ((A.sc j).mapHomologyIso F).symm ≪≫
        (HomologicalComplex.homologyFunctor _ _ j).mapIso e
    let d : ∀ j : ℕ, A.homology j ≃+ I.homology j :=
      fun j => (h j).toLinearEquiv.toAddEquiv
    ∀ (n : ℕ)
        (γ : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) n).obj (Opposite.op T))
        (z : ((TopCat.toSSet.obj T).homology B n : ModuleCat ℤ)),
        (T.singularKronecker K n γ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom K)).2.2.2.1 T n
            ((TauCeti.uliftIntHomologyIso T n).hom z))
          = (@TopCat.singularKronecker (ModuleCat ℤ) _ _ _ B V T ℤ _
              Linear.preadditiveIntLinear n (d n γ)).hom z := by
  intro B V U A I F e h d n γ z
  obtain ⟨a, rfl⟩ := A.moduleCat_homologyπ_surjective n γ
  let zC (j : ℕ) (c : A.cycles j) : I.cycles j :=
    cyclesMap e.hom j (((A.sc j).mapCyclesIso F).inv c)
  have class_image (j : ℕ) (c : A.cycles j) :
      d j (A.homologyπ j c) = I.homologyπ j (zC j c) := by
    let S := A.sc j
    have square := congrArg (fun f => (S.mapCyclesIso F).inv ≫ f ≫
      (S.mapHomologyIso F).inv)
      (ShortComplex.homologyπ_comp_mapHomologyIso_hom S F)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc] at square
    have class_square := ConcreteCategory.congr_hom square c
    have naturality := ConcreteCategory.congr_hom (homologyπ_naturality e.hom j)
      ((S.mapCyclesIso F).inv c)
    change HomologicalComplex.homologyMap e.hom j ((S.mapHomologyIso F).inv (A.homologyπ j c)) = _
    exact (congrArg (HomologicalComplex.homologyMap e.hom j) class_square.symm).trans naturality
  have cochain_image (j : ℕ) (c : A.cycles j) :
      (TopCat.singularCochainComplex B ℤ V T).iCycles j (zC j c) =
        e.hom.f j (A.iCycles j c) := by
    have naturality := ConcreteCategory.congr_hom (cyclesMap_i e.hom j)
      (((A.sc j).mapCyclesIso F).inv c)
    have inclusion := ConcreteCategory.congr_hom
      (ShortComplex.mapCyclesIso_inv_comp_iCycles (A.sc j) F) c
    exact naturality.trans (congrArg (e.hom.f j) inclusion)
  obtain ⟨zc, hzc⟩ := ((TopCat.toSSet.obj T).chainComplex B).moduleCat_homologyπ_surjective n z
  have hRHS : (@TopCat.singularKronecker (ModuleCat ℤ) _ _ _ B V T ℤ _
        Linear.preadditiveIntLinear n (I.homologyπ n (zC n a))).hom z =
      (e.hom.f n (A.iCycles n a)).hom
        (((TopCat.toSSet.obj T).chainComplex B).iCycles n zc) := by
    have hkr := congrArg (fun f => f.hom zc)
      (@TopCat.singularKronecker_homologyπ (ModuleCat ℤ) _ _ _ B V T ℤ _
        Linear.preadditiveIntLinear n (zC n a))
    rw [← hzc]
    change (((TopCat.toSSet.obj T).chainComplex B).homologyπ n ≫
          (@TopCat.singularKronecker (ModuleCat ℤ) _ _ _ B V T ℤ _
            Linear.preadditiveIntLinear n (I.homologyπ n (zC n a)))).hom zc =
        (((TopCat.toSSet.obj T).chainComplex B).iCycles n ≫
          (e.hom.f n (A.iCycles n a))).hom zc
    exact hkr.trans (congrArg (fun F =>
      (((TopCat.toSSet.obj T).chainComplex B).iCycles n ≫ F).hom zc) (cochain_image n a))
  have hLHS : (T.singularKronecker K n (A.homologyπ n a)).hom
        ((generalChainCoefficientChange.1 (Int.castRingHom K)).2.2.2.1 T n
          ((TauCeti.uliftIntHomologyIso T n).hom z)) =
      (e.hom.f n (A.iCycles n a)).hom
        (((TopCat.toSSet.obj T).chainComplex B).iCycles n zc) := by
    let S := TopCat.toSSet.obj T
    let chainMap := ((generalChainCoefficientChange.1 (Int.castRingHom K)).2.1 T)
    let UliftMap : (S.chainComplex B) ⟶ (SingularChainComplex ℤ T) :=
      ((SSet.chainComplexFunctor (ModuleCat ℤ)).map TauCeti.uliftIntIso.hom).app S
    let zc3 := cyclesMap (UliftMap ≫ chainMap) n zc
    let wc : (SingularChainComplex K T).cycles n :=
      (((SingularChainComplex K T).sc n).mapCyclesIso
        (ModuleCat.restrictScalars (Int.castRingHom K))).hom zc3
    have hcontract := generalChainCoefficientChange.2.1 (Int.castRingHom K)
    have h4 := hcontract.2.2.2.1
    have h10 := hcontract.2.2.2.2.2.2.2.2.2.1
    have h11 := hcontract.2.2.2.2.2.2.2.2.2.2.1
    have hulz : (TauCeti.uliftIntHomologyIso T n).hom z =
        (HomologicalComplex.homologyMap UliftMap n).hom
          (((TopCat.toSSet.obj T).chainComplex B).homologyπ n zc) := by
      rw [← hzc]
      rw [TauCeti.uliftIntHomologyIso_hom]
      rfl
    have h2chain : (HomologicalComplex.homologyMap chainMap n).hom
          ((HomologicalComplex.homologyMap UliftMap n).hom
            (((TopCat.toSSet.obj T).chainComplex B).homologyπ n zc)) =
        (((((ModuleCat.restrictScalars (Int.castRingHom K)).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj (SingularChainComplex K T)).homologyπ n).hom zc3) := by
      have nat := congrArg (fun f => f.hom zc)
        (HomologicalComplex.homologyπ_naturality (UliftMap ≫ chainMap) n)
      simp only [ModuleCat.comp_apply] at nat
      have hmc : (HomologicalComplex.homologyMap (UliftMap ≫ chainMap) n).hom
            (((TopCat.toSSet.obj T).chainComplex B).homologyπ n zc) =
          (HomologicalComplex.homologyMap chainMap n).hom
            ((HomologicalComplex.homologyMap UliftMap n).hom
              (((TopCat.toSSet.obj T).chainComplex B).homologyπ n zc)) := by
        simp [HomologicalComplex.homologyMap_comp]
      exact hmc.symm.trans nat
    have h3 : (((SingularChainComplex K T).sc n).mapHomologyIso
          (ModuleCat.restrictScalars (Int.castRingHom K))).hom
          (((((ModuleCat.restrictScalars (Int.castRingHom K)).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj (SingularChainComplex K T)).homologyπ n).hom zc3) =
        ((ModuleCat.restrictScalars (Int.castRingHom K)).map
          ((SingularChainComplex K T).sc n).homologyπ).hom
          ((((SingularChainComplex K T).sc n).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom K))).hom zc3) :=
      ConcreteCategory.congr_hom
        (ShortComplex.homologyπ_comp_mapHomologyIso_hom
          ((SingularChainComplex K T).sc n)
          (ModuleCat.restrictScalars (Int.castRingHom K))) zc3
    have hw : ((generalChainCoefficientChange.1 (Int.castRingHom K)).2.2.2.1 T n)
          ((TauCeti.uliftIntHomologyIso T n).hom z) =
        (SingularChainComplex K T).homologyπ n wc := by
      rw [h11 T n]
      show ((HomologicalComplex.homologyMap chainMap n ≫
          ((Functor.mapHomologicalComplexCompHomologyFunctorIso
            (ModuleCat.restrictScalars (Int.castRingHom K)) (ComplexShape.down ℕ) n).symm).inv.app
            (SingularChainComplex K T))
          ((TauCeti.uliftIntHomologyIso T n).hom z)) =
        (SingularChainComplex K T).homologyπ n wc
      refine (ModuleCat.comp_apply _ _ _).trans ?_
      rw [hulz, h2chain]
      have h10' := h10 (SingularChainComplex K T) n
      exact (congrArg (fun g => g.hom (((((ModuleCat.restrictScalars (Int.castRingHom K)).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj (SingularChainComplex K T)).homologyπ n).hom zc3))
        (congrArg Iso.inv h10')).trans h3
    have hk := congrArg (fun f => f.hom wc)
      (TopCat.singularKronecker_homologyπ T K n a)
    rw [hw]
    have hmap : ((UliftMap ≫ chainMap).f n) = ((SSet.intCastChainMap K S).f n) := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro av
      rw [HomologicalComplex.comp_f]
      have hU : S.ιChainComplex σ ≫ UliftMap.f n =
          TauCeti.uliftIntIso.hom ≫ S.ιChainComplex σ :=
        SSet.ιChainComplex_chainComplexFunctor_map_app_f TauCeti.uliftIntIso.hom σ
      have hCb := h4 T n σ av.down
      have hEb := SSet.intCastChainMap_f_ιChainComplex (k := K) S σ av
      refine (ModuleCat.comp_apply _ _ _).trans ?_
      refine (ModuleCat.comp_apply _ _ _).trans ?_
      refine (ModuleCat.comp_apply _ _ _).trans ?_
      have stepU : (UliftMap.f n) ((S.ιChainComplex (R := B) σ) av) =
          (S.ιChainComplex (R := ModuleCat.of ℤ ℤ) σ) av.down := by
        refine (ModuleCat.comp_apply _ _ _).symm.trans ?_
        refine (ConcreteCategory.congr_hom hU av).trans ?_
        refine (ModuleCat.comp_apply _ _ _).trans ?_
        exact congrArg _ (TauCeti.uliftIntIso_hom_apply av)
      refine (congrArg (chainMap.f n) stepU).trans ?_
      refine hCb.trans ?_
      exact hEb.symm.trans (ModuleCat.comp_apply _ _ _).symm
    have hic : (((TopCat.toSSet.obj T).chainComplex U).iCycles n wc) =
        (((UliftMap ≫ chainMap).f n).hom
          (((TopCat.toSSet.obj T).chainComplex B).iCycles n zc)) := by
      have e1 := ConcreteCategory.congr_hom
        (ShortComplex.mapCyclesIso_hom_iCycles ((SingularChainComplex K T).sc n)
          (ModuleCat.restrictScalars (Int.castRingHom K))) zc3
      have e23 := ConcreteCategory.congr_hom
        (HomologicalComplex.cyclesMap_i (UliftMap ≫ chainMap) n) zc
      simp only [ModuleCat.comp_apply] at e1 e23
      exact e1.trans e23
    have hef : (e.hom.f n (A.iCycles n a)).hom
          (((TopCat.toSSet.obj T).chainComplex B).iCycles n zc) =
        (A.iCycles n a).hom (((TopCat.toSSet.obj T).chainComplex U).iCycles n wc) := by
      have hf := T.singularCochainComplexIntChainsIso_hom_f_apply K n (A.iCycles n a)
      rw [hf, ← hmap, hic]
      refine (ModuleCat.comp_apply _ _ _).trans ?_
      refine (ModuleCat.restrictScalarsAlgebraMapIso_hom_apply K _).trans ?_
      refine (ModuleCat.comp_apply _ _ _).trans ?_
      exact ModuleCat.restrictScalars.map_apply (algebraMap ℤ K) (A.iCycles n a) _
    exact hk.trans hef.symm
  rw [class_image n a]
  exact hLHS.trans hRHS.symm

end HodgeAtoms
