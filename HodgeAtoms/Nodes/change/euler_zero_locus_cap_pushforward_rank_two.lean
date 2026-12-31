module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import HodgeAtoms.Nodes.change.euler_zero_locus_cap_rank_two_cap_standard
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual

public section

open AlgebraicTopology AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits MonoidalCategory Bundle

open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

local notation "ZZ" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- The forward morphism of the chain-coefficient isomorphism in degree `1 + 1`, formed with
the ring and linear instances coming from the commutative ring structure on `ℤ`
(`Int.instCommRing.toRing` and `ModuleCat.instLinear`), equals the same morphism formed
with the canonical ring and linear instances on `ℤ`-modules. -/
private theorem chainCoeffIsoHom_explicit_eq_canonical (X : TopCat.{0}) :
    (@TopCat.singularCohomologyChainCoefficientIso (ModuleCat ℤ) _ _ _ _ _
        X ℤ Int.instCommRing.toRing (@ModuleCat.instLinear ℤ Int.instCommRing)
        (ModuleCat.of ℤ (ULift ℤ)) TauCeti.uliftIntIso.symm (1 + 1)).hom =
      (X.singularCohomologyChainCoefficientIso ℤ (ModuleCat.of ℤ (ULift ℤ))
        TauCeti.uliftIntIso.symm (1 + 1)).hom := by
  simp only [TopCat.singularCohomologyChainCoefficientIso_hom]
  show HomologicalComplex.homologyMap _ (1 + 1) = HomologicalComplex.homologyMap _ (1 + 1)
  refine congrArg (fun F => HomologicalComplex.homologyMap F (1 + 1)) ?_
  ext n g
  exact (@TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply (ModuleCat ℤ) _ _ _ _ ℤ
        Int.instCommRing.toRing _ (@ModuleCat.instLinear ℤ Int.instCommRing)
        (ModuleCat.of ℤ (ULift ℤ)) _ _
        (((SSet.chainComplexFunctor (ModuleCat ℤ)).map TauCeti.uliftIntIso.inv).app
          (TopCat.toSSet.obj X)).op n g).trans
      (@TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply (ModuleCat ℤ) _ _ _ _ ℤ
        Int.instRing _ CategoryTheory.Linear.preadditiveIntLinear
        (ModuleCat.of ℤ (ULift ℤ)) _ _
        (((SSet.chainComplexFunctor (ModuleCat ℤ)).map TauCeti.uliftIntIso.inv).app
          (TopCat.toSSet.obj X)).op n g).symm

/-- For a transverse smooth section of an oriented real rank-two vector bundle on a compact
oriented smooth manifold, the integral Euler class capped with the fundamental class is the
pushforward of the fundamental class of the zero locus with its normal-first orientation. This is
the integral Thom cap identity for the zero locus. -/
@[blueprint "euler_zero_locus_cap_pushforward_rank_two"]
theorem eulerZeroLocusCapPushforward_rankTwo
    {n : ℕ} (hr : (1+1) + (n - (1+1)) = n)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace (Fin n → ℝ) M]
      [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin n → ℝ) M (Fin n))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, FiniteDimensional ℝ (E x)]
      [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
      [FiberBundle F E] [VectorBundle ℝ F E]
      [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, Fin n → ℝ)]
    (o : TauCeti.VectorBundleOrientation F E (Fin (1+1)))
    (hF : Module.finrank ℝ F = 1 + 1)
    (s : ContMDiffSection 𝓘(ℝ, Fin n → ℝ) F ∞ E)
    (hreg : TauCeti.IsRegularSectionParameter (X := Fin n → ℝ) (Λ := Unit) (M := M) (B := M)
      (F := F) (E := E)
      (fun z : M × Unit => z.1) (fun z : M × Unit => s z.1) ())
    (Z : Set M) (hZ : Z = {x : M | s x = 0})
    [ChartedSpace (Fin (n - (1+1)) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - (1+1)) → ℝ) ∞ ↥Z]
    [T2Space ↥Z] [CompactSpace ↥Z]
    (iEmb : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - (1+1)) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    (hi : ∀ z : ↥Z, iEmb z = (z : M))
    (hKer : ∀ z : ↥Z,
      iEmb.isImmersion.tangentRange z (by simp) =
        LinearMap.ker (TauCeti.sectionLinearization (F := F)
          𝓘(ℝ, Fin n → ℝ) (fun y : M => y) (fun y => (s y : E y)) (iEmb z)).toLinearMap)
    (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (n - (1+1)) → ℝ) ↥Z (Fin (n - (1+1))))
    (hNormalFirst : ∀ z : ↥Z,
      let ds := (TauCeti.sectionLinearization (F := F)
        𝓘(ℝ, Fin n → ℝ) (fun y : M => y) (fun y => (s y : E y)) (iEmb z)).toLinearMap
      let di := (mfderiv 𝓘(ℝ, Fin (n - (1+1)) → ℝ) 𝓘(ℝ, Fin n → ℝ) iEmb z).toLinearMap
      have hi' : Function.Injective di :=
        (iEmb.isImmersion.isDiffImmersionAt (by simp) z).mfderiv_injective
      have hexact : Function.Exact di ds := LinearMap.exact_iff.mpr (hKer z).symm
      have hsurj : Function.Surjective ds := by
        apply (TauCeti.isRegularSectionParameter_iff.mp hreg) (iEmb z)
        change s (iEmb z) = 0
        rw [hi z]
        exact (Set.ext_iff.mp hZ (z : M)).mp z.property
      oSmoothZ.orientationAt z =
        kerOrientationQuotientFirst hi' hexact hsurj
          (Orientation.reindex ℝ _ (finCongr (by omega : n = (1+1) + (n - (1+1))))
            (oSmoothM.orientationAt (iEmb z)))
          (o (iEmb z))
          (Module.finrank_fin_fun ℝ) (((trivializationAt F E (iEmb z)).continuousLinearEquivAt ℝ (iEmb z)
            (FiberBundle.mem_baseSet_trivializationAt' (iEmb z))).toLinearEquiv.finrank_eq.trans hF))
    (oZ : TauCeti.HomologicalOrientation ↥Z (Fin (n - (1+1)) → ℝ) (n - (1+1)))
    (hZPos : ∀ (hd : 0 < n - (1+1)) (z : ↥Z), oZ z =
      Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z)
          (by omega : (n - (1+1) - 1) + 1 = n - (1+1)))
        (TauCeti.localOrientationOfManifoldOrientation
          (oSmoothZ.reindex (finCongr (by omega : n - (1+1) = (n - (1+1) - 1) + 1)))
          ((Module.finrank_fin_fun ℝ).trans (by omega : n - (1+1) = (n - (1+1) - 1) + 1)) z))
    (hZZero : ∀ (hd : n - (1+1) = 0) (z : ↥Z),
      let positive := TauCeti.localOrientationOfZeroDimChart
        (chartAt (Fin (n - (1+1)) → ℝ) z) (mem_chart_source _ z)
        ((Module.finrank_fin_fun ℝ).trans hd)
      let signed := @ite _ (oSmoothZ.orientationAt z = (Pi.basisFun ℝ (Fin (n - (1+1)))).orientation)
        (Classical.propDecidable _) positive (-positive)
      oZ z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm) signed) :
    let oM := Eq.mp
      (congrArg (TauCeti.HomologicalOrientation M (Fin n → ℝ)) (by omega : (n - 1) + 1 = n))
      ((oSmoothM.reindex (finCongr (by omega : n = (n - 1) + 1))).toHomologicalOrientation
        ((Module.finrank_fin_fun ℝ).trans (by omega : n = (n - 1) + 1)))
    let cap := (TopCat.of M).singularCap ℤ (ρ_ ZZ).inv (ρ_ ZZ).hom (1 + 1) (n - (1 + 1)) n hr
    let g : TopCat.of ↥Z ⟶ TopCat.of M :=
      TopCat.ofHom ⟨(iEmb : ↥Z → M), iEmb.toContinuousMap.continuous⟩
    (cap (o.eulerClass hF)).hom (oM.fundamentalClass (Module.finrank_fin_fun ℝ)) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (n - (1 + 1))).obj ZZ).map g).hom
        (oZ.fundamentalClass (Module.finrank_fin_fun ℝ)) := by
  intro oM cap g
  have h1 := eulerZeroLocusCapRankTwoCapStandard (TopCat.of M) (1 + 1) (n - (1 + 1)) n hr
    (o.eulerClass hF) (oM.fundamentalClass (Module.finrank_fin_fun ℝ))
  have h3Raw := (orientedRankTwoEulerZeroLocusPoincareDual (by omega : 2 ≤ n) M oSmoothM E o hF s
    hreg Z hZ iEmb hi hKer oSmoothZ hNormalFirst oZ hZPos hZZero).symm
  have h3old : Eq.mp (congrArg (fun k => (Cohomology ℤ (TopCat.of M) k : Type))
          (by omega : n - (n - (1 + 1)) = 2).symm)
        ((cochainModelComparison ℤ (TopCat.of M) 2).inv
          (HomologicalComplex.homologyMap
            (((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
              ℤ TauCeti.uliftIntIso.hom) 2
            (((TopCat.of M).singularCohomologyChainCoefficientIso ℤ (ModuleCat.of ℤ (ULift ℤ))
              TauCeti.uliftIntIso.symm 2).hom (o.eulerClass hF)))) =
      poincareDual ℤ n M oM (n - (1 + 1)) (Nat.sub_le n (1 + 1))
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
          (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) iEmb.toContinuousMap)) := by
    simpa [oM] using congrArg
      (Eq.mp (congrArg (fun k => (Cohomology ℤ (TopCat.of M) k : Type))
        (by omega : n - (n - (1 + 1)) = 2).symm)) h3Raw
  have h3 :
      Eq.mp (congrArg (fun k => (Cohomology ℤ (TopCat.of M) k : Type))
          (by omega : (1 + 1) = n - (n - (1 + 1))))
        ((cochainModelComparison ℤ (TopCat.of M) (1 + 1)).inv
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ (TopCat.of M)).1 (1 + 1)).hom
            (o.eulerClass hF))) =
      poincareDual ℤ n M oM (n - (1 + 1)) (Nat.sub_le n (1 + 1))
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
          (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) iEmb.toContinuousMap)) := by
    have h3old : Eq.mp (congrArg (fun k => (Cohomology ℤ (TopCat.of M) k : Type))
          (by omega : n - (n - (1 + 1)) = 2).symm)
        ((cochainModelComparison ℤ (TopCat.of M) 2).inv
          (HomologicalComplex.homologyMap
            (((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
              ℤ TauCeti.uliftIntIso.hom) 2
            (((TopCat.of M).singularCohomologyChainCoefficientIso ℤ (ModuleCat.of ℤ (ULift ℤ))
              TauCeti.uliftIntIso.symm 2).hom (o.eulerClass hF)))) =
      poincareDual ℤ n M oM (n - (1 + 1)) (Nat.sub_le n (1 + 1))
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
          (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) iEmb.toContinuousMap)) := by
      simpa [oM] using congrArg
        (Eq.mp (congrArg (fun k => (Cohomology ℤ (TopCat.of M) k : Type))
          (by omega : n - (n - (1 + 1)) = 2).symm)) h3Raw
    have hbridge : ((cochainModelComparison ℤ (TopCat.of M) (1 + 1)).inv
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ (TopCat.of M)).1 (1 + 1)).hom
            (o.eulerClass hF))) =
        ((cochainModelComparison ℤ (TopCat.of M) (1 + 1)).inv
          (HomologicalComplex.homologyMap
            (@ChainComplex.linearYonedaObjMap (ModuleCat ℤ) _ _ _ _ ℤ Int.instCommRing.toRing _
              (@ModuleCat.instLinear ℤ Int.instCommRing)
              ((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)) _ _
              TauCeti.uliftIntIso.hom) (1 + 1)
            (((@TopCat.singularCohomologyChainCoefficientIso (ModuleCat ℤ) _ _ _ _ _
                (TopCat.of M) ℤ Int.instCommRing.toRing (@ModuleCat.instLinear ℤ Int.instCommRing)
                (ModuleCat.of ℤ (ULift ℤ)) TauCeti.uliftIntIso.symm (1 + 1)).hom
              (o.eulerClass hF))))) := by
      have hIsoEq : TauCeti.uliftIntIso =
          (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso := by
        apply CategoryTheory.Iso.ext
        ext x
        rw [TauCeti.uliftIntIso_hom_apply]
        simp
      have hb := transBridge ℤ (TopCat.of M) (1 + 1)
      rw [← hIsoEq] at hb
      have hb' := congrArg (fun f => ((cochainModelComparison ℤ (TopCat.of M) (1 + 1)).inv
        (f (o.eulerClass hF)))) hb
      rw [← CategoryTheory.ConcreteCategory.comp_apply]
      exact hb'
    have hA : (@ChainComplex.linearYonedaObjMap (ModuleCat ℤ) _ _ _ _ ℤ Int.instCommRing.toRing _
          (@ModuleCat.instLinear ℤ Int.instCommRing)
          ((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)) _ _
          TauCeti.uliftIntIso.hom) =
        (((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
          ℤ TauCeti.uliftIntIso.hom) := by
      ext n f
      exact (@ChainComplex.linearYonedaObjMap_f_hom_apply (ModuleCat ℤ) _ _ _ _ ℤ
            Int.instCommRing.toRing _ (@ModuleCat.instLinear ℤ Int.instCommRing)
            ((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)) _ _
            TauCeti.uliftIntIso.hom n f).trans
          (@ChainComplex.linearYonedaObjMap_f_hom_apply (ModuleCat ℤ) _ _ _ _ ℤ _ _ _
            ((TopCat.toSSet.obj (TopCat.of M)).chainComplex (ModuleCat.of ℤ ℤ)) _ _
            TauCeti.uliftIntIso.hom n f).symm
    have hB := chainCoeffIsoHom_explicit_eq_canonical (TopCat.of M)
    rw [hbridge, hA, hB]
    exact h3old
  have h4 := (Classical.choose_spec (poincareDualExistsUnique ℤ n M oM (n - (1 + 1))
    (Nat.sub_le n (1 + 1))
    ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
      (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) iEmb.toContinuousMap)))).1
  have h4' : standardCapCohomologyLinear ℤ (TopCat.of M) (n - (n - (1 + 1))) (n - (1 + 1))
      (poincareDual ℤ n M oM (n - (1 + 1)) (Nat.sub_le n (1 + 1))
        ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
          (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) iEmb.toContinuousMap)))
      (Eq.mp (congrArg (fun V : ModuleCat ℤ => (V : Type))
          (congrArg (fun j => Homology ℤ (TopCat.of M) j)
            (Nat.sub_add_cancel (Nat.sub_le n (1 + 1))).symm))
        (coefficientFundamentalClass ℤ n M oM)) =
    (TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
      (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) iEmb.toContinuousMap) := h4
  have step : (TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
        ((cap (o.eulerClass hF)).hom (oM.fundamentalClass (Module.finrank_fin_fun ℝ))) =
      (TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (n - (1 + 1))).obj ZZ).map g).hom
          (oZ.fundamentalClass (Module.finrank_fin_fun ℝ))) := by
    have hfund : ((generalChainCoefficientChange.1 (Int.castRingHom ℤ)).2.2.2.1 (TopCat.of M) n
          ((TauCeti.uliftIntHomologyIso (TopCat.of M) n).hom
            (oM.fundamentalClass (Module.finrank_fin_fun ℝ)))) =
        coefficientFundamentalClass ℤ n M oM :=
      (coefficientFundamentalClass_value ℤ n M oM).symm
    rw [h1, h3, hfund]
    refine h4'.trans ?_
    exact congrArg (TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom
      (oZ.mapFundamentalClass_def (Module.finrank_fin_fun ℝ) iEmb.toContinuousMap)
  have hcancel : Function.Injective
      (((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom).hom) := by
    intro x y hxy
    have e : ∀ z, ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).inv.hom)
        (((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).hom).hom z) = z := by
      intro z
      simp only [← LinearMap.comp_apply, ← ModuleCat.hom_comp, CategoryTheory.Iso.hom_inv_id,
        ModuleCat.hom_id, LinearMap.id_apply]
    have hinv := congrArg (fun z => ((TauCeti.uliftIntHomologyIso (TopCat.of M) (n - (1 + 1))).inv.hom) z) hxy
    rw [e, e] at hinv
    exact hinv
  exact hcancel step

end HodgeAtoms
