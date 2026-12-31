module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Parametric
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.transverse_section_tube
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.transverse_section_thom_on_tube
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.oriented_tube_thom_poincare_dual
public import HodgeAtoms.Nodes.«def».concept.poincare_dual_public.poincareDual

@[expose] public section

open AlgebraicTopology.Singular Bundle

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The integral Euler class of an oriented real rank-two bundle on a compact oriented
boundaryless manifold of dimension at least 2 equals the Poincaré dual of the image
fundamental class of a transverse zero locus, oriented normal-first.

`Z` is the zero locus of the smooth section `s`, included by the smooth embedding `iEmb`.
`hKer` says that the vertical differential of `s` cuts out the tangent spaces of `Z`, so
the normal spaces are identified with the fibres of `E` by the first isomorphism theorem.
`hNormalFirst` expresses the normal-first orientation using the exact tangent sequence.
The kernel-first convention of `Orientation.kerOfExact` gives the same orientation because the
normal rank is two. The homological orientations agree with the smooth ones, using signed point
classes in dimension zero. Both sides are classes of absolute integral singular cohomology
`H²(M; ℤ)`. The canonical Euler class of the oriented bundle is transported from
Tau Ceti to this group by the integral coefficient isomorphisms and `cochainModelComparison`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual"]
theorem orientedRankTwoEulerZeroLocusPoincareDual
    {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    (oSmoothM : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin n → ℝ) M (Fin n))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (E : M → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [∀ x, FiniteDimensional ℝ (E x)]
    [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E]
    [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, Fin n → ℝ)]
    (oE : TauCeti.VectorBundleOrientation F E (Fin 2))
    (hF : Module.finrank ℝ F = 1 + 1)
    (s : ContMDiffSection 𝓘(ℝ, Fin n → ℝ) F ∞ E)
    (hreg : TauCeti.IsRegularSectionParameter (X := Fin n → ℝ) (Λ := Unit) (M := M) (B := M)
      (F := F) (E := E)
      (fun z : M × Unit => z.1) (fun z : M × Unit => s z.1) ())
    (Z : Set M) (hZ : Z = {x : M | s x = 0})
    [ChartedSpace (Fin (n - 2) → ℝ) ↥Z]
    [IsManifold 𝓘(ℝ, Fin (n - 2) → ℝ) ∞ ↥Z]
    [T2Space ↥Z] [CompactSpace ↥Z]
    (iEmb : TauCeti.SmoothEmbedding 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ ↥Z M)
    (hi : ∀ z : ↥Z, iEmb z = (z : M))
    (hKer : ∀ z : ↥Z,
      iEmb.isImmersion.tangentRange z (by simp) =
        LinearMap.ker (TauCeti.sectionLinearization (F := F)
          𝓘(ℝ, Fin n → ℝ) (fun y : M => y) (fun y => (s y : E y)) (iEmb z)).toLinearMap)
    (oSmoothZ : TauCeti.Manifold.Orientation 𝓘(ℝ, Fin (n - 2) → ℝ) ↥Z (Fin (n - 2)))
    (hNormalFirst : ∀ z : ↥Z,
      let ds := (TauCeti.sectionLinearization (F := F)
        𝓘(ℝ, Fin n → ℝ) (fun y : M => y) (fun y => (s y : E y)) (iEmb z)).toLinearMap
      let di := (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) iEmb z).toLinearMap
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
          (Orientation.reindex ℝ _ (finCongr (by omega : n = (1+1) + (n-(1+1))))
            (oSmoothM.orientationAt (iEmb z)))
          (oE (iEmb z))
          (Module.finrank_fin_fun ℝ)
          (((trivializationAt F E (iEmb z)).continuousLinearEquivAt ℝ (iEmb z)
            (FiberBundle.mem_baseSet_trivializationAt' (iEmb z))).toLinearEquiv.finrank_eq.trans hF))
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
      oZ z = Eq.mp (congrArg (TauCeti.LocalOrientation ↥Z z) hd.symm) signed) :
    let oM := Eq.mp
      (congrArg (TauCeti.HomologicalOrientation M (Fin n → ℝ)) (by omega : (n - 1) + 1 = n))
      ((oSmoothM.reindex (finCongr (by omega : n = (n - 1) + 1))).toHomologicalOrientation
        ((Module.finrank_fin_fun ℝ).trans (by omega : n = (n - 1) + 1)))
    let T := TopCat.of M
    let e := oE.eulerClass hF
    let changeChains := T.singularCohomologyChainCoefficientIso ℤ
      (ModuleCat.of ℤ (ULift ℤ)) TauCeti.uliftIntIso.symm 2
    let changeValues := HomologicalComplex.homologyMap
      (((TopCat.toSSet.obj T).chainComplex (ModuleCat.of ℤ ℤ)).linearYonedaObjMap
        ℤ TauCeti.uliftIntIso.hom) 2
    Eq.mp
        (congrArg (fun k => (Cohomology ℤ T k : Type)) (by omega : n - (n - 2) = 2))
        (poincareDual ℤ n M oM (n - 2) (Nat.sub_le n 2)
          ((TauCeti.uliftIntHomologyIso T (n - 2)).hom
            (oZ.mapFundamentalClass (Module.finrank_fin_fun ℝ) iEmb.toContinuousMap))) =
      (cochainModelComparison ℤ T 2).inv (changeValues (changeChains.hom e)) := by
  intro oM T e changeChains changeValues
  have hs : Continuous (fun b : M => TotalSpace.mk' F b (s b)) :=
    s.contMDiff.continuous
  have hne : ∀ b ∉ Z, s b ≠ 0 := by
    intro b hb hzero
    exact hb ((Set.ext_iff.mp hZ b).mpr hzero)
  let R := ModuleCat.of ℤ (ULift ℤ)
  let Q := TopPair.ofSubset (Zᶜ : Set T)
  let σ := TauCeti.thomPairMapOfNeZero ⟨_, hs⟩ hne
  let u := oE.thomClass hF
  let a := TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := R) σ 2 u
  have hImage : e = Q.singularCohomologyπ R ℤ R 2 a := by
    change oE.eulerClass hF = _
    rw [TauCeti.VectorBundleOrientation.eulerClass_def]
    change (TauCeti.eulerClass R ℤ R F E 2).hom u = _
    rw [TauCeti.eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero F E hs hne]
    rfl
  rw [hImage]
  have hzero (z : ↥Z) : s (iEmb z) = 0 := by
    rw [hi z]
    exact (Set.ext_iff.mp hZ (z : M)).mp z.property
  let ds := fun z : ↥Z => (TauCeti.sectionLinearization (F := F)
    𝓘(ℝ, Fin n → ℝ) (fun x : M => x) (fun x : M => (s x : E x)) (iEmb z)).toLinearMap
  have hSurj (z : ↥Z) : Function.Surjective (ds z) :=
    (TauCeti.isRegularSectionParameter_iff.mp hreg) (iEmb z) (hzero z)
  obtain ⟨τ, hOpen, hZero, hSupport, hDeriv⟩ :=
    transverseSectionTube_rankTwo hn s Z iEmb hi hZ hSurj hKer
  have ha := transverseSectionThomOnTube (r := 1) s oE hF
    Z iEmb.toContinuousMap hzero hne τ hZero hDeriv
  let N := (⇑iEmb.toContinuousMap) *ᵖ E
  let _ : ∀ z : ↥Z, FiniteDimensional ℝ (N z) :=
    fun z => inferInstanceAs (FiniteDimensional ℝ (E (iEmb z)))
  have hExact (z : ↥Z) : Function.Exact
      (mfderiv 𝓘(ℝ, Fin (n - 2) → ℝ) 𝓘(ℝ, Fin n → ℝ) iEmb z).toLinearMap (ds z) :=
    LinearMap.exact_iff.mpr (hKer z).symm
  refine orientedTubeThomPoincareDual_rankTwo (N := N) hn M oSmoothM Z iEmb hi
    (oE.pullback iEmb.toContinuousMap) hF
    (fun z => (((trivializationAt F E (iEmb z)).continuousLinearEquivAt ℝ (iEmb z)
      (FiberBundle.mem_baseSet_trivializationAt' (iEmb z))).toLinearEquiv.finrank_eq.trans hF))
    τ hOpen hZero hSupport ds hDeriv hExact
    hSurj oSmoothZ ?_ oZ hZPos hZZero a ha
  intro z
  have horient :
      (oE.pullback iEmb.toContinuousMap) z = oE (iEmb z) :=
    TauCeti.VectorBundleOrientation.pullback_apply iEmb.toContinuousMap _ z
  dsimp only
  rw [horient]
  exact hNormalFirst z

end HodgeAtoms
