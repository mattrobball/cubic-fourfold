module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Topology.GDelta.MetrizableSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff Bundle

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Let `f : X ⟶ Y` be a morphism of complex schemes, smooth of relative dimensions `d` and `e`,
whose map on complex points is holomorphic. Let `Z` be a holomorphic rank-one bundle core on
`Y(ℂ)` whose pullback along `f` is a holomorphic bundle, and `W` a holomorphic rank-one bundle core
on `X(ℂ)`. Holomorphic nowhere-zero scalar functions on the overlaps of the pulled-back charts of
`Z` with the charts of `W`, compatible with both families of coordinate changes, are the chart
formula of a holomorphic diffeomorphism from the total space of the pullback of `Z` to the total
space of `W`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.scalar_pullback_bundle_diffeomorph"]
theorem pullbackBundle_diffeomorph_of_scalarCoefficients
    (X Y : Over (Spec ↧ℂ)) (f : X ⟶ Y) (d e : ℕ)
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω
      (Point.map f : ComplexPoint X → ComplexPoint Y))
    {ι κ : Type} (Z : VectorBundleCore ℂ (ComplexPoint Y) ℂ ι)
    (W : VectorBundleCore ℂ (ComplexPoint X) ℂ κ)
    [hZ : Z.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω] [W.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω]
    [ContMDiffVectorBundle ω ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y)
      *ᵖ Z.Fiber) 𝓘(ℂ, Fin d → ℂ)]
    (coeff : ι → κ → ComplexPoint X → ℂ)
    (hsmooth : ∀ i j, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω (coeff i j)
      ((Point.map f) ⁻¹' Z.baseSet i ∩ W.baseSet j))
    (hne : ∀ i j x, Point.map f x ∈ Z.baseSet i → x ∈ W.baseSet j → coeff i j x ≠ 0)
    (hcompat : ∀ i i' j j' x, Point.map f x ∈ Z.baseSet i → Point.map f x ∈ Z.baseSet i' →
      x ∈ W.baseSet j → x ∈ W.baseSet j' → ∀ v : ℂ,
      W.coordChange j j' x (coeff i j x * v) =
        coeff i' j' x * Z.coordChange i i' (Point.map f x) v) :
    ∃ Φ : Diffeomorph ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
        (Bundle.TotalSpace ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y)
          *ᵖ Z.Fiber)) (Bundle.TotalSpace ℂ W.Fiber) ω,
      ∀ (i : ι) (j : κ)
        (p : Bundle.TotalSpace ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y)
          *ᵖ Z.Fiber)),
        Point.map f p.proj ∈ Z.baseSet i → p.proj ∈ W.baseSet j →
        W.localTriv j (Φ p) =
          (p.proj, coeff i j p.proj * ((Z.localTriv i).pullback (Point.continuousMap f) p).2) := by
  classical
  let P : VectorBundleCore ℂ (ComplexPoint X) ℂ ι :=
    { baseSet := fun i => Point.map f ⁻¹' Z.baseSet i
      isOpen_baseSet := fun i => (Z.isOpen_baseSet i).preimage hf.continuous
      indexAt := fun x => Z.indexAt (Point.map f x)
      mem_baseSet_at := fun x => Z.mem_baseSet_at _
      coordChange := fun i j x => Z.coordChange i j (Point.map f x)
      coordChange_self := fun i x hx v => Z.coordChange_self i _ hx v
      continuousOn_coordChange := fun i j =>
        (Z.continuousOn_coordChange i j).comp hf.continuous.continuousOn (fun _ hx => hx)
      coordChange_comp := fun i j k x hx v => Z.coordChange_comp i j k _ hx v }
  have hP : P.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    ⟨fun i j => (hZ.contMDiffOn_coordChange i j).comp hf.contMDiffOn (fun _ hx => hx)⟩
  obtain ⟨e₁, he₁, -⟩ := generalAnalyticLineBundle_restriction_identification
    X Y f d ι Z P (fun _ => rfl) (fun _ _ _ => rfl)
  obtain ⟨a, hop⟩ : ∃ a : VectorBundleCore.CoordinateHom P W,
      ∀ (i : ι) (j : κ) (z : ↥(P.baseSet i ∩ W.baseSet j)),
        a.operator i j z = coeff i j z • ContinuousLinearMap.id ℂ ℂ := by
    let op (i : ι) (j : κ) : C(↥(P.baseSet i ∩ W.baseSet j), ℂ →L[ℂ] ℂ) :=
      ⟨(P.baseSet i ∩ W.baseSet j).domRestrict
          (fun z => coeff i j z • ContinuousLinearMap.id ℂ ℂ),
        (((hsmooth i j).continuousOn).smul continuousOn_const).domRestrict⟩
    refine ⟨{ operator := op, compatible := ?_ }, fun _ _ _ => rfl⟩
    intro i i' j j' x hi hi' hj hj' v
    simpa [op, P] using hcompat i i' j j' x hi hi' hj hj' v
  have ha : ∀ (i : ι) (j : κ),
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
        (fun x => P.inChartCoordinates W i j x (a.fiberMap x))
        (P.baseSet i ∩ W.baseSet j) := by
    intro i j
    have hs : ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ →L[ℂ] ℂ) ω
        (fun x => coeff i j x • ContinuousLinearMap.id ℂ ℂ)
        (P.baseSet i ∩ W.baseSet j) :=
      (hsmooth i j).smul (contMDiffOn_const (c := ContinuousLinearMap.id ℂ ℂ))
    refine hs.congr ?_
    intro z hz
    rw [← a.operator_eq i j ⟨z, hz⟩, hop]
  have hbij : ∀ x, Function.Bijective (a.fiberMap x) := by
    intro x
    have hne' := hne (P.indexAt x) (W.indexAt x) x (P.mem_baseSet_at x) (W.mem_baseSet_at x)
    have hfm : a.fiberMap x = coeff (P.indexAt x) (W.indexAt x) x • ContinuousLinearMap.id ℂ ℂ := by
      rw [VectorBundleCore.CoordinateHom.fiberMap_def, hop]
    rw [hfm]
    have hScale : (⇑(coeff (P.indexAt x) (W.indexAt x) x • ContinuousLinearMap.id ℂ ℂ) : ℂ → ℂ) =
        ⇑(LinearEquiv.smulOfNeZero ℂ ℂ _ hne') := by
      funext v
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        LinearEquiv.smulOfNeZero_apply]
    rw [hScale]
    exact (LinearEquiv.smulOfNeZero ℂ ℂ _ hne').bijective
  let e₂ := a.toDiffeomorph ha hbij
  refine ⟨e₁.trans e₂, ?_⟩
  intro i j p hi hj
  have h₁ := he₁ i p hi
  have hproj : (e₁ p).proj = p.proj := congrArg Prod.fst h₁
  have hi' : (e₁ p).proj ∈ P.baseSet i := by
    change Point.map f (e₁ p).proj ∈ Z.baseSet i
    rw [hproj]
    exact hi
  have hj' : (e₁ p).proj ∈ W.baseSet j := by
    rw [hproj]
    exact hj
  have he : (e₁.trans e₂) p = a.totalSpaceMap (e₁ p) :=
    congrFun (a.coe_toDiffeomorph ha hbij) (e₁ p)
  refine Prod.ext ?_ ?_
  · exact (congrArg Bundle.TotalSpace.proj he).trans ((a.totalSpaceMap_proj _).trans hproj)
  · refine (congrArg (fun q => (W.localTriv j q).2) he).trans
      ((a.localTriv_fiberMap i j (e₁ p) hi' hj').trans ?_)
    rw [hop]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    exact congrArg₂ (· * ·) (congrArg (coeff i j) hproj) (congrArg Prod.snd h₁)

end HodgeAtoms
