module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
public import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.absolute_dual_class
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.dual_cap
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.cap_standard
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual.integral_cochain_comparison

@[expose] public section

open AlgebraicTopology.Singular Bundle CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "ℤₗ" => ModuleCat.of ℤ (ULift ℤ)

/-- The absolute image of a class which restricts to the oriented Thom class on
a compatible tubular neighborhood is dual to the embedded fundamental class. -/
@[blueprint "oriented_tube_thom_poincare_dual_rank_two"]
theorem orientedTubeThomPoincareDual_rankTwo
    {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin n → ℝ) M (Fin n))
    (Z : Set M)
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    (i : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    [CompactSpace ↥Z]
    (hi : ∀ z : ↥Z, i z = (z : M))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : ↥Z → Type} [∀ z, AddCommGroup (N z)] [∀ z, Module ℝ (N z)]
    [∀ z, FiniteDimensional ℝ (N z)]
    [∀ z, TopologicalSpace (N z)] [TopologicalSpace (TotalSpace F N)]
    [FiberBundle F N] [VectorBundle ℝ F N]
    (oN : TauCeti.VectorBundleOrientation F N (Fin 2))
    (hF : Module.finrank ℝ F = 1 + 1)
    (hN : ∀ z : ↥Z, Module.finrank ℝ (N z) = 1 + 1)
    (τ : TauCeti.thomPair F N ⟶ TopPair.ofSubset (Zᶜ : Set (TopCat.of M)))
    (hOpen : Topology.IsOpenEmbedding (TopPair.Hom.fst τ))
    (hZero : ∀ z : ↥Z, (TopPair.Hom.fst τ) (zeroSection F N z) = i z)
    (hSupport : ∀ y : TotalSpace F N, (TopPair.Hom.fst τ) y ∈ Z ↔ y.2 = 0)
    (q : ∀ z : ↥Z, TangentSpace 𝓘(ℝ, Fin n → ℝ) (i z) →ₗ[ℝ] N z)
    (hDeriv : ∀ z : ↥Z, ∃ d : F →L[ℝ] (Fin n → ℝ),
        HasMFDerivAt (M := F) (M' := M) 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ)
          (fun v : F => (TopPair.Hom.fst τ (TotalSpace.mk' F z
            ((trivializationAt F N z).symmL ℝ z v)) : M)) 0 d ∧
        ∀ v : F, q z (d v) = (trivializationAt F N z).symmL ℝ z v)
    (hExact : ∀ z : ↥Z,
      Function.Exact
        (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap (q z))
    (hSurj : ∀ z : ↥Z, Function.Surjective (q z))
    (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (n - 2) → ℝ) ↥Z (Fin (n - 2)))
    (hNormalFirst : ∀ z : ↥Z,
      have hi' : Function.Injective
          (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) i z).toLinearMap :=
        (i.isImmersion.isDiffImmersionAt (by simp) z).mfderiv_injective
      oSmoothZ.orientationAt z =
        kerOrientationQuotientFirst hi' (hExact z) (hSurj z)
          (Orientation.reindex ℝ _ (finCongr (by omega : n = 2 + (n - 2)))
            (oSmoothM.orientationAt (i z)))
          (oN z) (Module.finrank_fin_fun ℝ) (hN z))
    (oZ : TauCeti.HomologicalOrientation ↥Z (Fin (n - 2) → ℝ) (n - 2))
    (hZPos : ∀ (hd : 0 < n - 2) (z : ↥Z), oZ z =
      Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z)
          (by omega : (n - 2 - 1) + 1 = n - 2))
        (TauCeti.localOrientationOfManifoldOrientation
          (oSmoothZ.reindex (finCongr (by omega : n - 2 = (n - 2 - 1) + 1)))
          ((Module.finrank_fin_fun ℝ).trans (by omega : n - 2 = (n - 2 - 1) + 1)) z))
    (hZZero : ∀ (hd : n - 2 = 0) (z : ↥Z),
      let positive := TauCeti.localOrientationOfZeroDimChart
        (chartAt (Fin (n - 2) → ℝ) z) (mem_chart_source _ z)
        ((Module.finrank_fin_fun ℝ).trans hd)
      let signed := @ite _ (oSmoothZ.orientationAt z = (Pi.basisFun ℝ (Fin (n - 2))).orientation)
        (Classical.propDecidable _) positive (-positive)
      oZ z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm) signed)
    (a : (TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomology ℤₗ ℤ ℤₗ 2)
    (ha : TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ) τ 2 a =
      oN.thomClass hF) :
    let oM := Eq.mp
      (congrArg (TauCeti.HomologicalOrientation M (Fin n → ℝ)) (by omega : (n - 1) + 1 = n))
      ((oSmoothM.reindex (finCongr (by omega : n = (n - 1) + 1))).toHomologicalOrientation
        ((Module.finrank_fin_fun ℝ).trans (by omega : n = (n - 1) + 1)))
    let T := TopCat.of M
    let e := (TopPair.ofSubset (Zᶜ : Set T)).singularCohomologyπ ℤₗ ℤ ℤₗ 2 a
    let changeChains := T.singularCohomologyChainCoefficientIso ℤ ℤₗ TauCeti.uliftIntIso.symm 2
    let changeValues := HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
        ℤ TauCeti.uliftIntIso.hom) 2
    Eq.mp
        (congrArg (fun k => (Cohomology ℤ T k : Type)) (by omega : n - (n - 2) = 2))
        (poincareDual ℤ n M oM (n - 2) (Nat.sub_le n 2)
          ((TauCeti.uliftIntHomologyIso T (n - 2)).hom
            (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) i.toContinuousMap))) =
      (cochainModelComparison ℤ T 2).inv (changeValues (changeChains.hom e)) := by
  haveI : FiniteDimensional ℝ F :=
    FiniteDimensional.of_finrank_pos (by rw [hF]; exact Nat.succ_pos 1)
  haveI : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℝ) M
  haveI : SecondCountableTopology ↥Z :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (n - 2) → ℝ) ↥Z
  have hninf : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hdim : Module.finrank ℝ F =
      Module.finrank ℝ (Fin n → ℝ) - Module.finrank ℝ (Fin (n - 2) → ℝ) := by
    simp [hF]; omega
  have hf : IsClosed (Set.range ⇑i) :=
    isCompact_range (map_continuous i.toContinuousMap) |>.isClosed
  have habs :=
    orientedTubeThomPoincareDual_absoluteDualClass_rankTwo hn M oSmoothM Z i hi hninf hdim hf
      oN hF hN τ hOpen hZero hSupport q hDeriv hExact hSurj oSmoothZ hNormalFirst a ha
  -- Cap of absolute image = mapped fundamental class via dualCap, after habs.
  have hcap :
      ((TopCat.of M).singularCap ℤ (ρ_ ℤₗ).inv (ρ_ ℤₗ).hom 2 (n - 2) n (by omega)
          ((TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomologyπ ℤₗ ℤ ℤₗ 2 a)).hom
        ((Eq.mp
            (congrArg (TauCeti.HomologicalOrientation M (Fin n → ℝ))
              (by omega : (n - 1) + 1 = n))
            ((oSmoothM.reindex (finCongr (by omega : n = (n - 1) + 1))).toHomologicalOrientation
              ((Module.finrank_fin_fun ℝ).trans (by omega : n = (n - 1) + 1)))).fundamentalClass
          (Module.finrank_fin_fun ℝ)) =
        oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) i.toContinuousMap := by
    letI := i.normalSpaceFiberBundle hninf hdim
    letI := i.normalSpaceVectorBundle hninf hdim
    have hcapDual :=
      orientedTubeThomPoincareDual_dualCap_rankTwo hn M oSmoothM Z i (P := F) hF hninf hdim hf
        oSmoothZ oZ hZPos hZZero
    rw [habs]
    exact hcapDual
  have hstd :=
    orientedTubeThomPoincareDual_capStandard_rankTwo hn M
      (Eq.mp
        (congrArg (TauCeti.HomologicalOrientation M (Fin n → ℝ)) (by omega : (n - 1) + 1 = n))
        ((oSmoothM.reindex (finCongr (by omega : n = (n - 1) + 1))).toHomologicalOrientation
          ((Module.finrank_fin_fun ℝ).trans (by omega : n = (n - 1) + 1))))
      ((TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomologyπ ℤₗ ℤ ℤₗ 2 a)
      (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) i.toContinuousMap) hcap
  -- singularCochainULiftIso = changeChains then changeValues.
  have hULift :
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ (TopCat.of M)).1 2).hom
          ((TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomologyπ ℤₗ ℤ ℤₗ 2 a) =
        HomologicalComplex.homologyMap
            (((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
              ℤ TauCeti.uliftIntIso.hom) 2
          (((TopCat.of M).singularCohomologyChainCoefficientIso ℤ ℤₗ TauCeti.uliftIntIso.symm 2).hom
            ((TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomologyπ ℤₗ ℤ ℤₗ 2 a)) := by
    rw [singularCochainULiftIso_int_hom]
    exact ConcreteCategory.comp_apply _ _
      ((TopPair.ofSubset (Zᶜ : Set (TopCat.of M))).singularCohomologyπ ℤₗ ℤ ℤₗ 2 a)
  rw [hULift] at hstd
  exact hstd

end HodgeAtoms
