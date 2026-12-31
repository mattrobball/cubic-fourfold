module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Other.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance
public import Other.AlgebraicTopology.LocalHomology.ChartPointClassNormalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.proper_degree_formula.relative_local_degree_sign_sum.local_diffeo_local_degree.positive_local_generator.real_integral_local_degree_sign.neighborhood_excision_bijective
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.chartLocalClass

/-!
# The integral fundamental class of the complex points of a smooth projective variety

Let `Y` be a smooth connected projective variety over `ℂ` of complex dimension `N`, and
`X = Y(ℂ)` with its analytic topology and complex manifold structure (HodgeConjecture's
`ComplexPoint`). For a holomorphic chart `φ` and a point `x` in its source, `chartLocalClass`
is the class `o_{φ,x}` in `H_{2N}(X, X ∖ {x}; ℤ)`, built from HodgeConjecture's normalized
complex generator `standardComplexLocalClass ℤ N`: translate it to `φ x`, pull it back along
the point-excision map, and transport it by `φ⁻¹` and inclusion. The main theorem says that
exactly one integral class `c ∈ H_{2N}(X; ℤ)` restricts to `o_{φ,x}` at every point and for
every holomorphic chart. It is reduced to three children: chart independence of `o_{φ,x}`,
local consistency of the family `x ↦ o_x`, and the existence and uniqueness of a global class
restricting to a locally consistent family on a compact Hausdorff space with complex charts.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular Filter
open scoped Manifold ContDiff

namespace HodgeAtoms






/-- `chartLocalClass` is the pushforward of the integral standard class along the radial
compression of the chart into a coordinate ball. The compression differs from translation by a
self-map of the punctured space whose complex derivative is a positive multiple of the identity,
so it preserves the integral local class, and excision identifies the two constructions. -/
theorem chartLocalClass_eq_chartModelEmbedding
    (N : ℕ) {M : Type} [TopologicalSpace M] [T1Space M]
    (φ : OpenPartialHomeomorph M (Fin N → ℂ)) (x : M) (hx : x ∈ φ.source) :
    chartLocalClass N φ x hx =
      relativeHomologyMap ℤ (2 * N) (chartModelEmbeddingPair N φ x hx)
        (standardComplexLocalClass ℤ N) := by
  classical
  let p := φ x
  let r := chartRadius N φ x hx
  have hr : 0 < r := chartRadius_pos N φ x hx
  let ballMap : (Fin N → ℂ) → (Fin N → ℂ) := OpenPartialHomeomorph.univBall p r
  have hballC : Continuous ballMap := continuous_complexUnivBall N p r
  have hinjBall : Function.Injective ballMap := injective_complexUnivBall N p r
  let u : (Fin N → ℂ) → (Fin N → ℂ) := fun z => ballMap (z + 0) - ballMap 0
  have hu0 : u 0 = 0 := by simp [u]
  have hu_ne : ∀ z, z ≠ 0 → u z ≠ 0 := by
    intro z hz hzu
    apply hz
    simpa using hinjBall (sub_eq_zero.mp hzu)
  have huC : Continuous u := by
    dsimp only [u]
    fun_prop
  let L : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) :=
    (r : ℂ) • ContinuousLinearMap.id ℂ (Fin N → ℂ)
  have hL : HasFDerivAt ballMap L 0 := hasFDerivAt_univBall_complex N p r hr
  have hLu : HasFDerivAt u L 0 := by simpa only [u, add_zero] using hL.sub_const (ballMap 0)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hLinj : Function.Injective L := by
    intro a b hab
    have hab' : (r : ℂ) • a = (r : ℂ) • b := by
      simpa [L, smul_apply, ContinuousLinearMap.id_apply] using hab
    have hsub : (r : ℂ) • (a - b) = 0 := by
      rw [smul_sub, hab', sub_self]
    rcases smul_eq_zero.mp hsub with hr0' | hab0
    · exact (hr0 hr0').elim
    · exact sub_eq_zero.mp hab0
  let A := complexMatrixOfContinuousLinearMap N L
  have hA : A.det ≠ 0 := complexMatrixOfContinuousLinearMap_det_ne_zero N L hLinj
  have hAL : (A.mulVecLin.toContinuousLinearMap :
      (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) = L :=
    ContinuousLinearMap.ext (complexMatrixOfContinuousLinearMap_mulVec N L)
  have hu' : HasFDerivAt u
      (A.mulVecLin.toContinuousLinearMap : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) 0 := by
    rw [hAL]
    exact hLu
  let std := standardComplexLocalClass ℤ N
  let uPair := centeredComplexEmbeddingPair N ballMap hballC hinjBall 0
  have hu_std : relativeHomologyMap ℤ (2 * N) uPair std = std :=
    complexDifferentiable_preserves_integral_standardComplexLocalClass
      N A hA u huC hu0 hu_ne hu'
  let τ := translationPointComplementPairMap (Fin N → ℂ) p
  let radialTarget : puncturedPair ℂ N ⟶ neighborhoodPointComplementPair φ.target p :=
    radialTargetPointPairMap N φ.target p r hr
      (ball_chartRadius_subset N φ x hx) 0 p
      (OpenPartialHomeomorph.univBall_apply_zero p r)
  have hfac : radialTarget ≫ neighborhoodPointComplementPairMap φ.target p = uPair ≫ τ :=
    radialTargetPointPairMap_comp_inclusion N φ.target p r hr
      (ball_chartRadius_subset N φ x hx) 0 p
      (OpenPartialHomeomorph.univBall_apply_zero p r)
  have hpush : radialTarget ≫ chartTargetInverseAtSourcePairMap N φ x =
      chartModelEmbeddingPair N φ x hx := by
    exact radialTargetPointPairMap_chartTargetInverseAtSource N φ x hx
  have hclass : chartLocalClass N φ x hx =
      relativeHomologyMap ℤ (2 * N) (chartTargetInverseAtSourcePairMap N φ x)
        (Function.invFun
          (relativeHomologyMap ℤ (2 * N)
            (neighborhoodPointComplementPairMap φ.target p))
          (relativeHomologyMap ℤ (2 * N) τ std)) := by
    unfold chartLocalClass
    rfl
  have hEt := neighborhood_excision_bijective φ.target p φ.open_target
    (φ.map_source hx) (2 * N)
  let E_t := relativeHomologyMap ℤ (2 * N) (neighborhoodPointComplementPairMap φ.target p)
  let m := relativeHomologyMap ℤ (2 * N) τ std
  let c := Function.invFun E_t m
  have hc : E_t c = m := Function.rightInverse_invFun hEt.2 m
  have hpre : relativeHomologyMap ℤ (2 * N) radialTarget std = c := by
    apply hEt.1
    calc
      E_t (relativeHomologyMap ℤ (2 * N) radialTarget std)
          = relativeHomologyMap ℤ (2 * N)
              (radialTarget ≫ neighborhoodPointComplementPairMap φ.target p) std := by
            rw [relativeHomologyMap_comp]
            rfl
      _ = relativeHomologyMap ℤ (2 * N) (uPair ≫ τ) std := by rw [hfac]
      _ = relativeHomologyMap ℤ (2 * N) τ
            (relativeHomologyMap ℤ (2 * N) uPair std) := by
          rw [relativeHomologyMap_comp]
          rfl
      _ = relativeHomologyMap ℤ (2 * N) τ std := by rw [hu_std]
      _ = m := rfl
      _ = E_t c := hc.symm
  calc
    chartLocalClass N φ x hx
        = relativeHomologyMap ℤ (2 * N) (chartTargetInverseAtSourcePairMap N φ x) c := by
          rw [hclass]
    _ = relativeHomologyMap ℤ (2 * N) (chartTargetInverseAtSourcePairMap N φ x)
          (relativeHomologyMap ℤ (2 * N) radialTarget std) := by rw [hpre]
    _ = relativeHomologyMap ℤ (2 * N)
          (radialTarget ≫ chartTargetInverseAtSourcePairMap N φ x) std := by
        rw [relativeHomologyMap_comp]
        rfl
    _ = relativeHomologyMap ℤ (2 * N) (chartModelEmbeddingPair N φ x hx) std := by
        rw [hpush]






end HodgeAtoms

end

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- A map of pairs agreeing with the inverse chart on the coordinate neighborhood
pushes the excised, translated generator to the chart class. This formulation allows
two charts to share the same coordinate neighborhood and the same generator. -/
theorem chartLocalClass_eq_map_of_inverse
    (N : ℕ) {M : Type} [TopologicalSpace M] [T1Space M]
    (φ : OpenPartialHomeomorph M (Fin N → ℂ)) (x : M) (hx : x ∈ φ.source)
    (T : Set (Fin N → ℂ)) (p : Fin N → ℂ) (hT : T = φ.target) (hp : p = φ x)
    (P : neighborhoodPointComplementPair T p ⟶ pointComplementPair x)
    (hP : ∀ u : T, TopPair.Hom.fst P u = φ.symm u.1) :
    chartLocalClass N φ x hx = relativeHomologyMap ℤ (2 * N) P
      (Function.invFun
        (relativeHomologyMap ℤ (2 * N) (neighborhoodPointComplementPairMap T p))
        (relativeHomologyMap ℤ (2 * N) (translationPointComplementPairMap (Fin N → ℂ) p)
          (standardComplexLocalClass ℤ N))) := by
  subst T p
  have he : P = chartTargetInverseAtSourcePairMap N φ x :=
    TopPair.hom_ext_of_fst P (TopCat.ext hP)
  rw [he, chartLocalClass.eq_def]
  -- Both translations have ambient map w ↦ w + φ x.
  have hτ : (TopPair.ofSubsetHom
      (TopCat.ofHom ⟨fun w => w + φ x, by fun_prop⟩)
      (fun w hw h => hw (by simpa using h)) :
        puncturedPair ℂ N ⟶ pointComplementPair (φ x)) =
      translationPointComplementPairMap (Fin N → ℂ) (φ x) := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun _ => rfl
  dsimp only
  rw [hτ]

end HodgeAtoms
