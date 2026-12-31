module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.ambient_data
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization.zero_locus_data
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric

public section

open AlgebraicTopology Bundle CategoryTheory MonoidalCategory TauCeti

open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)
local notation "Z'" => ModuleCat.of ℤ (ULift ℤ : Type)

/-- Real smooth data realizing the coordinate hyperplane of `P^(m+1)(ℂ)` as the transverse zero
locus of the section `x_(m+1)` of `O(1)`, with orientations whose fundamental classes are the
complex-oriented classes of `P^(m+1)` and `P^m`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual.real_realization"]
theorem projectiveHyperplaneRealRealization (m : ℕ) :
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := m + 1) 1
    letI : VectorBundle ℝ ℂ V.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ V.Fiber
    haveI : ∀ x, FiniteDimensional ℝ (V.Fiber x) := fun _ =>
      inferInstanceAs (FiniteDimensional ℝ ℂ)
    let o : VectorBundleOrientation ℂ V.Fiber (Fin (1 + 1)) :=
      VectorBundleOrientation.reindex (finCongr (by simp))
        (VectorBundleOrientation.complex ℂ V.Fiber)
    ∃ (_ : ChartedSpace (Fin (2 * (m + 1)) → ℝ) (CP (m + 1)))
      (_ : IsManifold 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ (CP (m + 1)))
      (_ : ContMDiffVectorBundle ∞ ℂ V.Fiber 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ))
      (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (CP (m + 1))
        (Fin (2 * (m + 1))))
    (s : ContMDiffSection 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ℂ ∞ V.Fiber)
    (hreg : TauCeti.IsRegularSectionParameter (X := Fin (2 * (m + 1)) → ℝ) (Λ := Unit) (M := (CP (m + 1))) (B := (CP (m + 1)))
      (F := ℂ) (E := V.Fiber)
      (fun z : (CP (m + 1)) × Unit => z.1) (fun z : (CP (m + 1)) × Unit => s z.1) ())
    (Z : Set (CP (m + 1))) (hZ : Z = {x : (CP (m + 1)) | s x = 0})
    (_ : ChartedSpace (Fin ((2 * (m + 1)) - (1+1)) → ℝ) ↥Z)
    (_ : IsManifold 𝓘(ℝ, Fin ((2 * (m + 1)) - (1+1)) → ℝ) ∞ ↥Z)
    (_ : CompactSpace ↥Z)
    (iEmb : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin ((2 * (m + 1)) - (1+1)) → ℝ) 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) ∞ ↥Z (CP (m + 1)))
    (hi : ∀ z : ↥Z, iEmb z = (z : (CP (m + 1))))
    (hKer : ∀ z : ↥Z,
      iEmb.isImmersion.tangentRange z (by simp) =
        LinearMap.ker (TauCeti.sectionLinearization (F := ℂ)
          𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (fun y : (CP (m + 1)) => y) (fun y => (s y : V.Fiber y)) (iEmb z)).toLinearMap)
    (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin ((2 * (m + 1)) - (1+1)) → ℝ) ↥Z (Fin ((2 * (m + 1)) - (1+1))))
    (hNormalFirst : ∀ z : ↥Z,
      let ds := (TauCeti.sectionLinearization (F := ℂ)
        𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) (fun y : (CP (m + 1)) => y) (fun y => (s y : V.Fiber y)) (iEmb z)).toLinearMap
      let di := (mfderiv 𝓘(ℝ, Fin ((2 * (m + 1)) - (1+1)) → ℝ) 𝓘(ℝ, Fin (2 * (m + 1)) → ℝ) iEmb z).toLinearMap
      have hi' : Function.Injective di :=
        (iEmb.isImmersion.isDiffImmersionAt (by simp) z).mfderiv_injective
      have hexact : Function.Exact di ds := LinearMap.exact_iff.mpr (hKer z).symm
      have hsurj : Function.Surjective ds := by
        apply (TauCeti.isRegularSectionParameter_iff.mp hreg) (iEmb z)
        change s (iEmb z) = 0
        rw [hi z]
        exact (Set.ext_iff.mp hZ (z : (CP (m + 1)))).mp z.property
      oSmoothZ.orientationAt z =
        kerOrientationQuotientFirst hi' hexact hsurj
          (Orientation.reindex ℝ _ (finCongr (by omega : (2 * (m + 1)) = (1+1) + ((2 * (m + 1)) - (1+1))))
            (oSmoothM.orientationAt (iEmb z)))
          (o (iEmb z))
          (Module.finrank_fin_fun ℝ) (((trivializationAt ℂ V.Fiber (iEmb z)).continuousLinearEquivAt ℝ (iEmb z)
            (FiberBundle.mem_baseSet_trivializationAt' (iEmb z))).toLinearEquiv.finrank_eq.trans Complex.finrank_real_complex))
    (oZ : TauCeti.HomologicalOrientation ↥Z (Fin ((2 * (m + 1)) - (1+1)) → ℝ) ((2 * (m + 1)) - (1+1)))
    (hZPos : ∀ (hd : 0 < (2 * (m + 1)) - (1+1)) (z : ↥Z), oZ z =
      Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z)
          (by omega : ((2 * (m + 1)) - (1+1) - 1) + 1 = (2 * (m + 1)) - (1+1)))
        (TauCeti.localOrientationOfManifoldOrientation
          (oSmoothZ.reindex (finCongr (by omega : (2 * (m + 1)) - (1+1) = ((2 * (m + 1)) - (1+1) - 1) + 1)))
          ((Module.finrank_fin_fun ℝ).trans (by omega : (2 * (m + 1)) - (1+1) = ((2 * (m + 1)) - (1+1) - 1) + 1)) z))
    (hZZero : ∀ (hd : (2 * (m + 1)) - (1+1) = 0) (z : ↥Z),
      let positive := TauCeti.localOrientationOfZeroDimChart
        (chartAt (Fin ((2 * (m + 1)) - (1+1)) → ℝ) z) (mem_chart_source _ z)
        ((Module.finrank_fin_fun ℝ).trans hd)
      let signed := @ite _ (oSmoothZ.orientationAt z = (Pi.basisFun ℝ (Fin ((2 * (m + 1)) - (1+1)))).orientation)
        (Classical.propDecidable _) positive (-positive)
      oZ z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm) signed)
      ,
      let oM := Eq.mp
        (congrArg (TauCeti.HomologicalOrientation (CP (m + 1)) (Fin (2 * (m + 1)) → ℝ))
          (by omega : (2 * (m + 1) - 1) + 1 = 2 * (m + 1)))
        ((oSmoothM.reindex (finCongr (by omega : 2 * (m + 1) = (2 * (m + 1) - 1) + 1))).toHomologicalOrientation
          ((Module.finrank_fin_fun ℝ).trans (by omega : 2 * (m + 1) = (2 * (m + 1) - 1) + 1)))
      let f := Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (m + 1) → Fin (m + 2))
      let hf : Function.Injective f := by
        intro v w h
        funext i
        have hi := congrFun h i.castSucc
        change Function.extend Fin.castSucc v 0 i.castSucc =
          Function.extend Fin.castSucc w 0 i.castSucc at hi
        rwa [Function.Injective.extend_apply (Fin.castSucc_injective _),
          Function.Injective.extend_apply (Fin.castSucc_injective _)] at hi
      let j : C(CP m, CP (m + 1)) :=
        ⟨Projectivization.map f hf, (Projectivization.contMDiff_map f hf 0).continuous⟩
      let g := (TopCat.ofHom ⟨(iEmb : ↥Z → (CP (m + 1))), iEmb.toContinuousMap.continuous⟩ :
        (TopCat.of ↥Z) ⟶ (TopCat.of (CP (m + 1))))
      oM.fundamentalClass (Module.finrank_fin_fun ℝ) = projectiveComplexFundamentalClass (m + 1) ∧
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * (m + 1) - (1 + 1))).obj (Z')).map g).hom
          (oZ.fundamentalClass (Module.finrank_fin_fun ℝ)) =
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * m)).obj (Z')).map
          (TopCat.ofHom j)).hom (projectiveComplexFundamentalClass m) := by
  let Phi : (Fin (m + 1) → ℂ) ≃L[ℝ] (Fin (2 * (m + 1)) → ℝ) :=
    ((Complex.piBasisOneI (m + 1)).reindex (finCongr (by ring))).equivFunL
  let e := Phi.toHomeomorph.chartedSpaceComp (CP (m + 1))
  obtain ⟨hmanifold, hbundle, oSmoothM, hComplexOrientation, hPhi, s, hreg, hs⟩ :=
    projectiveHyperplaneAmbientDataRealModel m
  refine ⟨e, hmanifold, hbundle, oSmoothM, s, hreg, ?_⟩
  obtain ⟨Z, hZ, hZImage, hChartZ, hManifoldZ, hCompactZ, iEmb, hi, hKer,
      oSmoothZ, hNormalFirst, oZ, hZPos, hZZero, hClasses⟩ :=
    projectiveHyperplaneZeroLocusData m hmanifold hbundle oSmoothM
      hComplexOrientation hPhi s hreg hs
  have hZZeroOld : ∀ (hd : (2 * (m + 1)) - (1+1) = 0) (z : ↥Z),
      let positive := TauCeti.localOrientationOfZeroDimChart
        (chartAt (Fin ((2 * (m + 1)) - (1+1)) → ℝ) z) (mem_chart_source _ z)
        ((Module.finrank_fin_fun ℝ).trans hd)
      let signed := @ite _ (oSmoothZ.orientationAt z = (Pi.basisFun ℝ (Fin ((2 * (m + 1)) - (1+1)))).orientation)
        (Classical.propDecidable _) positive (-positive)
      oZ z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm) signed := by
    intro hd z
    show oZ z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm)
      (@ite _ (oSmoothZ.orientationAt z = (Pi.basisFun ℝ (Fin ((2 * (m + 1)) - (1+1)))).orientation)
        (Classical.propDecidable _)
        (TauCeti.localOrientationOfZeroDimChart
          (chartAt (Fin ((2 * (m + 1)) - (1+1)) → ℝ) z) (mem_chart_source _ z)
          ((Module.finrank_fin_fun ℝ).trans hd))
        (-(TauCeti.localOrientationOfZeroDimChart
          (chartAt (Fin ((2 * (m + 1)) - (1+1)) → ℝ) z) (mem_chart_source _ z)
          ((Module.finrank_fin_fun ℝ).trans hd))))
    have hpos : _root_.Orientation.reindex ℝ _ (finCongr hd)
        ((Pi.basisFun ℝ (Fin ((2 * (m + 1)) - (1+1)))).orientation) =
        Module.Oriented.positiveOrientation := by
      rw [← Module.Basis.orientation_reindex, Module.Basis.orientation_isEmpty]
    have hkey : (_root_.Orientation.reindex ℝ _ (finCongr hd) (oSmoothZ.orientationAt z) =
        Module.Oriented.positiveOrientation) ↔
        (oSmoothZ.orientationAt z = (Pi.basisFun ℝ (Fin ((2 * (m + 1)) - (1+1)))).orientation) := by
      constructor
      · intro h
        exact (_root_.Orientation.reindex ℝ _ (finCongr hd)).injective (h.trans hpos.symm)
      · intro h
        rw [h]
        exact hpos
    rw [hZZero hd z]
    congr 1
    rw [TauCeti.Manifold.Orientation.localOrientationOfZeroDim_eq_ite
      (oSmoothZ.reindex (finCongr hd))
      (chartAt (Fin ((2 * (m + 1)) - (1+1)) → ℝ) z) (mem_chart_source _ z)
      ((Module.finrank_fin_fun ℝ).trans hd)]
    rw [TauCeti.Manifold.Orientation.orientationAt_reindex]
    rw [hkey]
  exact ⟨Z, hZ, hChartZ, hManifoldZ, hCompactZ, iEmb, hi, hKer,
    oSmoothZ, hNormalFirst, oZ, hZPos, hZZeroOld, hClasses⟩

end HodgeAtoms
