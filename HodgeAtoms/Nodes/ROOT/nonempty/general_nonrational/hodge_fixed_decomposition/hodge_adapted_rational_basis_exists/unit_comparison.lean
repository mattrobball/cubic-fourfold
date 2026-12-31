module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison

public section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory

namespace HodgeAtoms

/-- The inverse of `cochainModelComparison` in degree `0` sends Tau Ceti's degree-zero unit class
`TopCat.singularCohomologyZeroOne` to HodgeConjecture's `Singular.cohomologyUnitZero`. -/
theorem cochainModelComparison_symm_singularCohomologyZeroOne
    (K : Type) [Field K] (T : TopCat.{0}) :
    (cochainModelComparison K T 0).symm.toLinearEquiv
      (TopCat.singularCohomologyZeroOne (k := K) T) =
      Singular.cohomologyUnitZero K T := by
  have hc : Classical.choose (betti_hc_cochain_comparison K) T = bettiHcCochainIso K T := by
    apply Iso.ext
    ext j φ
    exact (Classical.choose_spec (betti_hc_cochain_comparison K)).1 T j φ
  have hcomp_eq : (cochainModelComparison K T 0).symm.toLinearEquiv =
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) 0).mapIso
          (Classical.choose (betti_hc_cochain_comparison K) T))).toLinearEquiv := by
    rw [hc]
    rfl
  rw [hcomp_eq]
  apply (Singular.cohomologyEquivDualHomology K T 0).injective
  rw [Singular.cohomologyEquivDualHomology_cohomologyUnitZero]
  let S := (Singular.SingularChainComplex K T).sc 0
  let A := TopCat.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K) T
  let b : (C(Convexity.StdSimplex ℝ (Fin 1), T) →₀ K) ≃ₗ[K]
      (Singular.SingularChainComplex K T).X 0 :=
    (Finsupp.mapDomain.linearEquiv K K
      (TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk 0))).symm).trans
      (IsColimit.coconePointUniqueUpToIso
        (ModuleCat.finsuppCoconeIsColimit K K
          ((TopCat.toSSet.obj T).obj (.op (SimplexCategory.mk 0))))
        ((TopCat.toSSet.obj T).isColimitChainComplexXCofan (ModuleCat.of K K) 0)).toLinearEquiv
  have hspec := Classical.choose_spec (betti_hc_cochain_comparison K)
  have hb_single : ∀ (σ : C(Convexity.StdSimplex ℝ (Fin 1), T)) (a : K),
      b (Finsupp.single σ a) =
        ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K)
          ((TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk 0))).symm σ)).hom a :=
    fun σ a => (hspec.2.2.2.1 T).1 0 σ a
  have hpair := (hspec.2.2.2.2 0).2.1 T
  let c0 : A.cycles 0 := T.constSingularCocycle K (𝟙 (𝟙_ (ModuleCat.{0} K)))
  let φ0 : LinearMap.ker (A.sc 0).g.hom := (A.sc 0).moduleCatCyclesIso.hom.hom c0
  have hφ0_val : φ0.val = (TopCat.toSSet.obj T).constCochain (𝟙 (ModuleCat.of K K)) := by
    have hi : ((A.sc 0).moduleCatCyclesIso.hom ≫ (A.sc 0).moduleCatCyclesIso.inv ≫
        (A.sc 0).iCycles).hom c0 = (A.iCycles 0).hom c0 := by
      rw [Iso.hom_inv_id_assoc]
      rfl
    have hval : (A.sc 0).iCycles.hom ((A.sc 0).moduleCatCyclesIso.inv.hom φ0) = φ0.val := by
      exact ConcreteCategory.congr_hom (A.sc 0).moduleCatCyclesIso_inv_iCycles φ0
    rw [← hval]
    have hhi : (A.sc 0).iCycles.hom ((A.sc 0).moduleCatCyclesIso.inv.hom φ0) = (A.iCycles 0).hom c0 := hi
    rw [hhi]
    exact TopCat.iCycles_constSingularCocycle T K (𝟙 (𝟙_ (ModuleCat.{0} K)))
  have hclass_eq : ∀ (C : ShortComplex (ModuleCat.{0} K)) (y : LinearMap.ker C.g.hom),
      C.moduleCatHomologyClass y = C.homologyπ.hom (C.moduleCatCyclesIso.inv.hom y) :=
    fun C y => (C.moduleCatCyclesIso_inv_π_apply y).symm
  have hunit_class : TopCat.singularCohomologyZeroOne (k := K) T =
      (A.sc 0).moduleCatHomologyClass φ0 := by
    rw [hclass_eq (A.sc 0) φ0]
    have hinv : (A.sc 0).moduleCatCyclesIso.inv.hom φ0 = c0 :=
      ConcreteCategory.congr_hom (A.sc 0).moduleCatCyclesIso.hom_inv_id c0
    rw [hinv]
    exact TopCat.singularCohomologyZeroOne_def T
  ext x
  obtain ⟨⟨c, hc_ker⟩, rfl⟩ := ShortComplex.moduleCatHomologyClass_surjective S x
  obtain ⟨z, rfl⟩ := b.surjective c
  rw [hunit_class]
  have hL : Singular.cohomologyEquivDualHomology K T 0
      (((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) 0).mapIso
          (Classical.choose (betti_hc_cochain_comparison K) T))).toLinearEquiv
        ((A.sc 0).moduleCatHomologyClass φ0))
      (S.moduleCatHomologyClass ⟨b z, hc_ker⟩) = φ0.val.hom (b z) :=
    (hpair φ0 z hc_ker).2
  change Singular.cohomologyEquivDualHomology K T 0 _ (S.moduleCatHomologyClass ⟨b z, hc_ker⟩) =
    (T.singularHomology₀ε (ModuleCat.of K K)).hom (S.moduleCatHomologyClass ⟨b z, hc_ker⟩)
  rw [hL]
  have hd0 : ∀ y : (Singular.SingularChainComplex K T).X 0, S.g.hom y = 0 := by
    intro y
    have hzero : S.g = 0 := by
      dsimp [S]
      exact (Singular.SingularChainComplex K T).shape 0 _ (by simp)
    rw [hzero]
    rfl
  have h_eval_eq : ∀ z' : C(Convexity.StdSimplex ℝ (Fin 1), T) →₀ K,
      ((TopCat.toSSet.obj T).constCochain (𝟙 (ModuleCat.of K K))).hom (b z') =
        (T.singularHomology₀ε (ModuleCat.of K K)).hom
          (S.moduleCatHomologyClass ⟨b z', hd0 (b z')⟩) := by
    intro z'
    induction z' using Finsupp.induction_linear with
    | zero =>
      have h0 : S.moduleCatHomologyClass ⟨b 0, hd0 (b 0)⟩ = 0 := by
        have hsub : (⟨b 0, hd0 (b 0)⟩ : LinearMap.ker S.g.hom) = 0 := by
          apply Subtype.ext
          exact map_zero b
        rw [hsub, map_zero]
      rw [h0, map_zero]
      exact (LinearMap.map_zero _).trans (LinearMap.map_zero _).symm
    | add f g hf hg =>
      have hadd : S.moduleCatHomologyClass ⟨b (f + g), hd0 (b (f + g))⟩ =
          S.moduleCatHomologyClass ⟨b f, hd0 (b f)⟩ +
          S.moduleCatHomologyClass ⟨b g, hd0 (b g)⟩ := by
        have hsum : (⟨b (f + g), hd0 (b (f + g))⟩ : LinearMap.ker S.g.hom) =
            ⟨b f, hd0 (b f)⟩ + ⟨b g, hd0 (b g)⟩ := by
          apply Subtype.ext
          exact map_add b f g
        rw [hsum, map_add]
      rw [hadd, map_add]
      exact (LinearMap.map_add _ _ _).trans
        ((congrArg₂ (· + ·) hf hg).trans (LinearMap.map_add _ _ _).symm)
    | single σ a =>
      rw [hb_single σ a]
      set τ := (TopCat.toSSetObjEquiv T (.op (SimplexCategory.mk 0))).symm σ
      have hLHS : ((TopCat.toSSet.obj T).constCochain (𝟙 (ModuleCat.of K K))).hom
          (((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ).hom a) = a := by
        have hcomp := ConcreteCategory.congr_hom
          (SSet.ιChainComplex_constCochain (TopCat.toSSet.obj T) (𝟙 (ModuleCat.of K K)) τ) a
        exact hcomp
      have hRHS : (T.singularHomology₀ε (ModuleCat.of K K)).hom
          (S.moduleCatHomologyClass ⟨((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ).hom a,
            hd0 _⟩) = a := by
        rw [hclass_eq S]
        let C0 := (TopCat.toSSet.obj T).chainComplex (ModuleCat.of K K)
        have hcy : S.moduleCatCyclesIso.inv.hom
            ⟨((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ).hom a, hd0 _⟩ =
            (C0.liftCycles
              ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ) 0 (by simp) (by simp)).hom a := by
          apply (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance
          have hl : S.iCycles.hom (S.moduleCatCyclesIso.inv.hom
              ⟨((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ).hom a, hd0 _⟩) =
              ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ).hom a :=
            ConcreteCategory.congr_hom S.moduleCatCyclesIso_inv_iCycles _
          have hr : S.iCycles.hom ((C0.liftCycles
              ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ) 0 (by simp) (by simp)).hom a) =
              ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ).hom a :=
            ConcreteCategory.congr_hom
              (C0.liftCycles_i
                ((TopCat.toSSet.obj T).ιChainComplex (R := ModuleCat.of K K) τ) 0 (by simp) (by simp)) a
          rw [hl, hr]
        rw [hcy]
        have hcomp := ConcreteCategory.congr_hom
          (SSet.liftCycles_ιChainComplex_homologyπ_homology₀ε (TopCat.toSSet.obj T) (ModuleCat.of K K) τ) a
        exact hcomp
      rw [hLHS, hRHS]
  rw [hφ0_val]
  exact h_eval_eq z

end HodgeAtoms
