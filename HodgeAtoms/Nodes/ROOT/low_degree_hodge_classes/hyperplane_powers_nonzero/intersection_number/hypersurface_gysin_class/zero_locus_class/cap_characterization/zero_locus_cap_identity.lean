module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.zero_locus_cap_identity_real_transport
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.zero_locus_cap_identity_complex_sign
import HodgeAtoms.Nodes.change.euler_zero_locus_cap_pushforward_rank_two
import HodgeAtoms.Nodes.change.euler_zero_locus_cap_rank_two_cap_standard
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import HodgeConjecture.Lemmas.LinearAlgebra.ComplexOrientation

public section

open CategoryTheory TopologicalSpace Bundle AlgebraicTopology AlgebraicTopology.Singular MonoidalCategory
open scoped Manifold ContDiff

attribute [local instance 10000] NormedSpace.complexToReal

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- The signed integral cap identity for a regular holomorphic line-bundle section:
the chart-normalized Euler class, capped with the chart-normalized fundamental class
of the ambient complex fivefold, is the pushforward of the chart-normalized
fundamental class of the holomorphic embedding onto its zero set. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.zero_locus_cap_identity"]
theorem zeroLocusCap_identity
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
    [ChartedSpace (Fin 5 → ℂ) M] [ChartedSpace (Fin 4 → ℂ) N]
    [IsManifold 𝓘(ℂ, Fin 5 → ℂ) ω M] [IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω N]
    {L : M → Type} [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    [∀ x, FiniteDimensional ℂ (L x)]
    [∀ x, TopologicalSpace (L x)] [TopologicalSpace (Bundle.TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin 5 → ℂ)]
    (s : ContMDiffSection 𝓘(ℂ, Fin 5 → ℂ) ℂ ω L)
    (ι : TopCat.of N ⟶ TopCat.of M)
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω ι)
    (hzero : {z : M | s z = 0} = Set.range ι)
    (hreg : TauCeti.IsRegularSectionParameter (Fin 5 → ℂ) (Λ := Unit) (M := M) (B := M)
      (F := ℂ) (E := L) (fun z : M × Unit => z.1) (fun z : M × Unit => s z.1) ())
    (cM : Homology ℤ (TopCat.of M) (2 * 5))
    (hcM : ∀ (x : M) (φ : OpenPartialHomeomorph M (Fin 5 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 5 → ℂ) ω M → ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 5)).hom cM =
          chartLocalClass 5 φ x hx)
    (cN : Homology ℤ (TopCat.of N) (2 * 4))
    (hcN : ∀ (x : N) (φ : OpenPartialHomeomorph N (Fin 4 → ℂ)),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 4 → ℂ) ω N → ∀ hx : x ∈ φ.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) (2 * 4)).hom cN =
          chartLocalClass 4 φ x hx) :
    standardCapCohomologyLinear ℤ (TopCat.of M) 2 8
        ((cochainModelComparison ℤ (TopCat.of M) 2).inv
          (-((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ (TopCat.of M)).1).hom
              (((TauCeti.VectorBundleOrientation.complex ℂ L).reindex
                (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))).eulerClass
                Complex.finrank_real_complex)))
        cM = homologyMap ℤ 8 ι cN := by
  letI : ChartedSpace (Fin 10 → ℝ) M :=
    (((Complex.piBasisOneI 5).reindex (finCongr (by ring))).equivFunL).toHomeomorph.chartedSpaceComp M
  letI : ChartedSpace (Fin 8 → ℝ) N :=
    (((Complex.piBasisOneI 4).reindex (finCongr (by ring))).equivFunL).toHomeomorph.chartedSpaceComp N
  obtain ⟨hManM, hBundle, sR, hsR, hregR, hManM1, oSmoothM, hOM, hManN1, oSmoothN, hON,
    Z, hZ, e, he, hchartZ, hManZ, iEmb, hi, hKer, hManZ1, hCompactZ, oSmoothZ,
    hNormalFirst, hZfund⟩ := zeroLocusCap_realTransport s ι hι hzero hreg
  letI := hchartZ
  letI := hManM
  letI := hManZ
  letI := hBundle
  letI := hCompactZ
  set o : TauCeti.VectorBundleOrientation ℂ L (Fin (1 + 1)) :=
    (TauCeti.VectorBundleOrientation.complex ℂ L).reindex
      (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1)) with ho
  set oM : TauCeti.HomologicalOrientation M (Fin 10 → ℝ) 10 :=
    Eq.mp (congrArg (TauCeti.HomologicalOrientation M (Fin 10 → ℝ)) (by omega : (10 - 1) + 1 = 10))
      ((oSmoothM.reindex (finCongr (by omega : 10 = (10 - 1) + 1))).toHomologicalOrientation
        ((Module.finrank_fin_fun ℝ).trans (by omega : 10 = (10 - 1) + 1))) with hoM
  set oZ8 : TauCeti.HomologicalOrientation ↥Z (Fin (10 - (1 + 1)) → ℝ) (10 - (1 + 1)) :=
    Eq.mp (congrArg (TauCeti.HomologicalOrientation ↥Z (Fin (10 - (1 + 1)) → ℝ))
        (by omega : ((10 - (1 + 1)) - 1) + 1 = 10 - (1 + 1)))
      ((oSmoothZ.reindex (finCongr (by omega :
          10 - (1 + 1) = ((10 - (1 + 1)) - 1) + 1))).toHomologicalOrientation
        ((Module.finrank_fin_fun ℝ).trans (by omega :
          10 - (1 + 1) = ((10 - (1 + 1)) - 1) + 1))) with hoZ8
  set oN8 : TauCeti.HomologicalOrientation N (Fin 8 → ℝ) 8 :=
    Eq.mp (congrArg (TauCeti.HomologicalOrientation N (Fin 8 → ℝ)) (by omega : (8 - 1) + 1 = 8))
      ((oSmoothN.reindex (finCongr (by omega : 8 = (8 - 1) + 1))).toHomologicalOrientation
        ((Module.finrank_fin_fun ℝ).trans (by omega : 8 = (8 - 1) + 1))) with hoN8
  set g : TopCat.of ↥Z ⟶ TopCat.of M :=
    TopCat.ofHom ⟨(iEmb : ↥Z → M), iEmb.toContinuousMap.continuous⟩ with hg
  have hSignM : (TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom
      (oM.fundamentalClass (Module.finrank_fin_fun ℝ)) = -cM :=
    zeroLocusCap_complexSign.1 cM hcM hManM1 oSmoothM hOM
  have hSignN : (TauCeti.uliftIntHomologyIso (TopCat.of N) 8).hom
      (oN8.fundamentalClass (Module.finrank_fin_fun ℝ)) = cN :=
    zeroLocusCap_complexSign.2 cN hcN hManN1 oSmoothN hON
  have hZfund' : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 8).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom (⟨e, e.continuous⟩ : C(N, ↥Z)))).hom
        (oN8.fundamentalClass (Module.finrank_fin_fun ℝ)) =
      oZ8.fundamentalClass (Module.finrank_fin_fun ℝ) := hZfund
  have hZPos : ∀ (hd : 0 < 10 - (1 + 1)) (z : ↥Z), oZ8 z =
      Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z)
          (by omega : (10 - (1 + 1) - 1) + 1 = 10 - (1 + 1)))
        (TauCeti.localOrientationOfManifoldOrientation
          (oSmoothZ.reindex (finCongr (by omega : 10 - (1 + 1) = (10 - (1 + 1) - 1) + 1)))
          ((Module.finrank_fin_fun ℝ).trans (by omega :
            10 - (1 + 1) = (10 - (1 + 1) - 1) + 1)) z) := by
    intro hd z
    rw [hoZ8]
    exact TauCeti.Manifold.Orientation.toHomologicalOrientation_apply _ _ _
  have hZZero : ∀ (hd : 10 - (1 + 1) = 0) (z : ↥Z),
      let positive := TauCeti.localOrientationOfZeroDimChart
        (chartAt (Fin (10 - (1 + 1)) → ℝ) z) (mem_chart_source _ z)
        ((Module.finrank_fin_fun ℝ).trans hd)
      let signed := @ite _ (oSmoothZ.orientationAt z =
          (Pi.basisFun ℝ (Fin (10 - (1 + 1)))).orientation)
        (Classical.propDecidable _) positive (-positive)
      oZ8 z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm) signed :=
    fun hd z => absurd hd (by norm_num)
  have hZ' : Z = {x : M | sR x = 0} := by
    rw [hZ]
    ext x
    simp only [Set.mem_setOf_eq]
    rw [hsR x]
  have hRank := eulerZeroLocusCapPushforward_rankTwo (n := 10) (by omega) oSmoothM o
    Complex.finrank_real_complex sR hregR Z hZ' iEmb hi hKer oSmoothZ hNormalFirst oZ8
    hZPos hZZero
  have hRank' : (((TopCat.of M).singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom (1 + 1) (10 - (1 + 1)) 10 (by omega)
        (o.eulerClass Complex.finrank_real_complex)).hom
        (oM.fundamentalClass (Module.finrank_fin_fun ℝ))) =
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (10 - (1 + 1))).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map g).hom
        (oZ8.fundamentalClass (Module.finrank_fin_fun ℝ))) := hRank
  have hCap := eulerZeroLocusCapRankTwoCapStandard (TopCat.of M) (1 + 1) (10 - (1 + 1)) 10
    (by omega) (o.eulerClass Complex.finrank_real_complex)
    (oM.fundamentalClass (Module.finrank_fin_fun ℝ))
  have hCapEq := hCap.symm
  rw [hRank'] at hCapEq
  have hEu : Eq.mp (congrArg (fun k => (Cohomology ℤ (TopCat.of M) k : Type))
        (by omega : (1 + 1) = 10 - (10 - (1 + 1))))
        ((cochainModelComparison ℤ (TopCat.of M) (1 + 1)).inv
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ (TopCat.of M)).1
            (1 + 1)).hom (o.eulerClass Complex.finrank_real_complex))) =
      ((cochainModelComparison ℤ (TopCat.of M) 2).inv
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℤ (TopCat.of M)).1).hom
          (o.eulerClass Complex.finrank_real_complex))) := by
    show ((cochainModelComparison ℤ (TopCat.of M) (1 + 1)).inv
        ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ (TopCat.of M)).1
          (1 + 1)).hom (o.eulerClass Complex.finrank_real_complex))) = _
    rw [HomologicalComplex.homologyMapIso_hom, CategoryTheory.Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
  have hGenC : Eq.mp (congrArg (fun V : ModuleCat ℤ => (V : Type))
        (congrArg (fun j => Homology ℤ (TopCat.of M) j)
          (Nat.sub_add_cancel (by omega : (10 - (1 + 1)) ≤ 10)).symm))
        ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 (TopCat.of M) 10
          ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom
            (oM.fundamentalClass (Module.finrank_fin_fun ℝ)))) = -cM := by
    show (generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 (TopCat.of M) 10
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom
          (oM.fundamentalClass (Module.finrank_fin_fun ℝ))) = -cM
    rw [← coefficientFundamentalClass_value ℤ 10 M oM, coefficientFundamentalClass.eq_def,
      TauCeti.HomologicalOrientation.fundamentalClassOver_int]
    rw [TauCeti.HomologicalOrientation.intFundamentalClass_def,
      ← TauCeti.uliftIntHomologyIso_hom]
    exact hSignM
  have hRHS : (TauCeti.uliftIntHomologyIso (TopCat.of M) (10 - (1 + 1))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (10 - (1 + 1))).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map g).hom
          (oZ8.fundamentalClass (Module.finrank_fin_fun ℝ))) =
      homologyMap ℤ 8 ι cN := by
    have hcomp : (TopCat.ofHom (⟨e, e.continuous⟩ : C(N, ↥Z))) ≫ g = ι := by
      ext n
      rw [hg]
      show iEmb (e n) = (ConcreteCategory.hom ι) n
      rw [hi (e n), he n]
    have step1 : ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (10 - (1 + 1))).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map g).hom
          (oZ8.fundamentalClass (Module.finrank_fin_fun ℝ))) =
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 8).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map ι).hom
          (oN8.fundamentalClass (Module.finrank_fin_fun ℝ))) := by
      show ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 8).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map g).hom
            (oZ8.fundamentalClass (Module.finrank_fin_fun ℝ))) =
          ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 8).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).map ι).hom
            (oN8.fundamentalClass (Module.finrank_fin_fun ℝ)))
      rw [← hZfund', ← hcomp, CategoryTheory.Functor.map_comp]
      exact rfl
    rw [step1]
    have hnat := ConcreteCategory.congr_hom
      (TauCeti.homologyMap_comp_uliftIntHomologyIso_hom ι 8)
      (oN8.fundamentalClass (Module.finrank_fin_fun ℝ))
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at hnat
    rw [hSignN] at hnat
    exact hnat
  have hcM' : cM = -Eq.mp (congrArg (fun V : ModuleCat ℤ => (V : Type))
        (congrArg (fun j => Homology ℤ (TopCat.of M) j)
          (Nat.sub_add_cancel (by omega : (10 - (1 + 1)) ≤ 10)).symm))
        ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 (TopCat.of M) 10
          ((TauCeti.uliftIntHomologyIso (TopCat.of M) 10).hom
            (oM.fundamentalClass (Module.finrank_fin_fun ℝ)))) := by
    rw [hGenC, neg_neg]
  have key : standardCapCohomologyLinear ℤ (TopCat.of M) 2 8
        ((cochainModelComparison ℤ (TopCat.of M) 2).inv
          (-((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso ℤ (TopCat.of M)).1).hom
              (o.eulerClass Complex.finrank_real_complex)))
        cM = homologyMap ℤ 8 ι cN := by
    rw [map_neg, ← hEu, hcM']
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
    rw [hCapEq]
    exact hRHS
  exact key

end HodgeAtoms
