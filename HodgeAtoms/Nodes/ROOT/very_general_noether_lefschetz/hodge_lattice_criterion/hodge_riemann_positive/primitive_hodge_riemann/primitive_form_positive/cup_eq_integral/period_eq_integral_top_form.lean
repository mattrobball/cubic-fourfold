module
public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import Mathlib.Algebra.Category.Grp.Abelian
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.integral_value
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.smooth_forms_of_type_pq_public.smoothKFormsToSmoothFormEquiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import SymplecticGeometry.Geometry.Convex.FullSimplex
import TauCeti.Geometry.Convex.FullSimplex
import SymplecticGeometry.AlgebraicTopology.Singular.RelativeClass
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.RelativeCycle
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.IntegralChains
import SymplecticGeometry.Geometry.Manifold.Orientation.Simplex
import TauCeti.Geometry.Manifold.SmoothSingular.FundamentalClass
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.tau_ceti_sign
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
import TauCeti.Geometry.Manifold.SmoothSingular.TopForm
import Mathlib.Data.Matrix.Mul
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Chains
import Mathlib.Geometry.Manifold.PartitionOfUnity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff Simplicial

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- A face point of the standard `8`-simplex is not in its interior. -/
private theorem fullSimplex8_face_notMem_interior {i : Fin 9} (z : Convexity.StdSimplex ℝ (Fin 8)) :
    ((TauCeti.fullSimplexEquivStdSimplex 8).symm (z.map i.succAbove)).val ∉
      interior (TauCeti.fullSimplex 8) := by
  intro h
  rw [TauCeti.mem_interior_fullSimplex_iff] at h
  obtain ⟨hpos, hsum⟩ := h
  have hwi : (z.map i.succAbove).weights i = 0 := by
    rw [Convexity.StdSimplex.weights_map]
    simp [Finsupp.mapDomain]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · have hsum1 : ∑ k : Fin 8, ((TauCeti.fullSimplexEquivStdSimplex 8).symm
        (z.map (0 : Fin 9).succAbove)).val k = 1 := by
      have htot : ∑ k : Fin 9, (z.map (0 : Fin 9).succAbove).weights k = 1 :=
        (z.map (0 : Fin 9).succAbove).total_of_fintype
      rw [Fin.sum_univ_succ, hwi, zero_add] at htot
      rw [← htot]
      exact Finset.sum_congr rfl fun k _ ↦
        TauCeti.fullSimplexEquivStdSimplex_symm_apply (z.map (0 : Fin 9).succAbove) k
    rw [hsum1] at hsum
    exact lt_irrefl 1 hsum
  · have hj : ((TauCeti.fullSimplexEquivStdSimplex 8).symm (z.map (Fin.succ j).succAbove)).val j = 0 := by
      rw [TauCeti.fullSimplexEquivStdSimplex_symm_apply]
      exact hwi
    have hj0 := hpos j
    rw [hj] at hj0
    exact lt_irrefl 0 hj0

/-- The faces of a smooth `8`-simplex given by an open embedding avoid any compact set
contained in the interior image. -/
private theorem range_toSSetObjEquiv_δ_subset_compl8 {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {C : Type*} [TopologicalSpace C] [ChartedSpace E' C]
    (σ : TauCeti.SmoothSimplex 𝓘(ℝ, E') C 8) {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 8))}
    (hU : TauCeti.fullSimplex 8 ⊆ ↑U) {g : EuclideanSpace ℝ (Fin 8) → C}
    (hgσ : ∀ x : TauCeti.fullSimplex 8, g x = σ.toContinuousMap x)
    (hg : Topology.IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 8))))
    {K : Set C} (hKg : K ⊆ g '' interior (TauCeti.fullSimplex 8)) (i : Fin 9) :
    Set.range ((TopCat.of C).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of C)).δ i σ.val)) ⊆
      Set.range (TopPair.ofSubset (Kᶜ : Set (TopCat.of C))).map := by
  rintro _ ⟨z, rfl⟩
  refine ⟨⟨_, fun hK ↦ ?_⟩, rfl⟩
  obtain ⟨p, hp, hpz⟩ := hKg hK
  -- `hpz` says `g p` is the value of `σ` at a face point, hence `g` of that face point.
  set v : TauCeti.fullSimplex 8 := (TauCeti.fullSimplexEquivStdSimplex 8).symm (z.map i.succAbove) with hv
  have hweq : z.map i.succAbove = TauCeti.fullSimplexEquivStdSimplex 8 v := by
    simp [hv]
  have hval : (TopCat.of C).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of C)).δ i σ.val) z = g v.val := by
    rw [TopCat.toSSetObjEquiv_δ_apply, hweq, ← TauCeti.SmoothSimplex.toContinuousMap_apply]
    exact (hgσ v).symm
  have hpz' : g p = (TopCat.of C).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of C)).δ i σ.val) z := hpz
  rw [hval] at hpz'
  replace hpz := hpz'
  have hinj := hg.injective (a₁ := ⟨p, hU (interior_subset hp)⟩)
    (a₂ := ⟨v.val, hU v.prop⟩) hpz
  have hvp : p = v.val := congrArg Subtype.val hinj
  exact fullSimplex8_face_notMem_interior z (by rw [← hvp]; exact hp)

/-- The 8 by 8 real matrix with entry -1 in column 0, entry 1 where the row index plus 1
equals the column index (outside column 0), and entry 0 elsewhere. As a map on
`Fin 8 → ℝ`, `Ψ` sends `x` to the vector whose `k`-th coordinate, for `k < 7`, is
`x_{k+1} - x_0`, and whose 7th coordinate is `-x_0`; that is, a coordinate shift minus
`x_0`, with no wrap-around entry. -/
private def psiMat : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j ↦ if j = 0 then -1 else if i.val + 1 = j.val then 1 else 0

/-- The matrix of the inverse of `Ψ`. -/
private def psiInvMat : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j ↦ if i = 0 then (if j = 7 then -1 else 0)
    else if j.val + 1 = i.val then 1 else if j = 7 then -1 else 0

private theorem psiMat_mul_psiInvMat : psiMat * psiInvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [psiMat, psiInvMat, Matrix.mul_apply, dotProduct, Fin.sum_univ_eight] <;> norm_num

private theorem psiInvMat_mul_psiMat : psiInvMat * psiMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [psiMat, psiInvMat, Matrix.mul_apply, dotProduct, Fin.sum_univ_eight] <;> norm_num

/-- The linear equivalence `Ψ` on `Fin 8 → ℝ`. -/
private def psiEquiv : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  LinearEquiv.ofLinear (Matrix.toLin' psiMat) (Matrix.toLin' psiInvMat)
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        psiMat_mul_psiInvMat, psiInvMat_mul_psiMat, Matrix.one_mulVec, LinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        psiMat_mul_psiInvMat, psiInvMat_mul_psiMat, Matrix.one_mulVec, LinearMap.id_apply])

private theorem psiEquiv_apply (x : Fin 8 → ℝ) (k : Fin 8) :
    psiEquiv x k = (if h : k.val < 7 then x ⟨k.val + 1, by omega⟩ else 0) - x 0 := by
  have h1 : psiEquiv x = psiMat.mulVec x := rfl
  rw [h1]
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, psiMat] <;> ring

private theorem psiMat_submatrix_det_eq_zero {i : Fin 8} (hi : i ≠ 7) :
    (psiMat.submatrix i.succAbove (0 : Fin 8).succAbove).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero ⟨i.val, by
    have := i.isLt
    omega⟩
  intro a
  have hi7 : i.val < 7 := by
    have h := i.isLt
    by_contra hcon
    push_neg at hcon
    apply hi
    apply Fin.ext
    omega
  have hne2 : (i.succAbove a).val ≠ i.val := fun h ↦ Fin.succAbove_ne i a (Fin.ext h)
  simp [psiMat, Matrix.submatrix, hne2]

private theorem psiMat_submatrix_last : psiMat.submatrix (7 : Fin 8).succAbove
    (0 : Fin 8).succAbove = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [psiMat, Matrix.submatrix, Matrix.one_apply, Fin.succAbove]

private theorem psiMat_det : psiMat.det = 1 := by
  rw [Matrix.det_succ_column psiMat 0]
  rw [Finset.sum_eq_single 7]
  · rw [psiMat_submatrix_last, Matrix.det_one]
    norm_num [psiMat]
  · intro b _ hb
    rw [psiMat_submatrix_det_eq_zero hb]
    simp
  · simp

/-- The matrix `M = 1 - (1/9) J` on `Fin 8 → ℝ`. -/
private noncomputable def mMat : Matrix (Fin 8) (Fin 8) ℝ :=
  1 - Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1 / 9)

private def mInvMat : Matrix (Fin 8) (Fin 8) ℝ :=
  1 + Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)

private theorem mMat_mul_mInvMat : mMat * mInvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mMat, mInvMat, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.vecMulVec,
      Matrix.one_apply] <;> norm_num

private theorem mInvMat_mul_mMat : mInvMat * mMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mMat, mInvMat, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.vecMulVec,
      Matrix.one_apply] <;> norm_num

/-- The linear equivalence `M` on `Fin 8 → ℝ`. -/
private noncomputable def mEquiv : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) :=
  LinearEquiv.ofLinear (Matrix.toLin' mMat) (Matrix.toLin' mInvMat)
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        mMat_mul_mInvMat, mInvMat_mul_mMat, Matrix.one_mulVec, LinearMap.id_apply])
    (by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
        mMat_mul_mInvMat, mInvMat_mul_mMat, Matrix.one_mulVec, LinearMap.id_apply])

private theorem mMat_det : mMat.det = 1 / 9 := by
  rw [mMat, TauCeti.det_one_sub_vecMulVec]
  simp [dotProduct, Fin.sum_univ_eight]
  norm_num

/-- The composite linear equivalence `N = M ∘ Ψ`. -/
private noncomputable def nEquiv : (Fin 8 → ℝ) ≃ₗ[ℝ] (Fin 8 → ℝ) := psiEquiv.trans mEquiv

private theorem nEquiv_det_pos : 0 < LinearMap.det (nEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) := by
  have hdet : LinearMap.det (nEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) =
      LinearMap.det (mEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) *
        LinearMap.det (psiEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) := by
    rw [show (nEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) =
      (mEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)).comp
        (psiEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) from rfl]
    exact LinearMap.det_comp _ _
  rw [hdet]
  have hm : LinearMap.det (mEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = 1 / 9 := by
    show LinearMap.det (Matrix.toLin (Pi.basisFun ℝ (Fin 8)) (Pi.basisFun ℝ (Fin 8)) mMat) = 1 / 9
    rw [LinearMap.det_toLin, mMat_det]
  have hpsi : LinearMap.det (psiEquiv : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) = 1 := by
    show LinearMap.det (Matrix.toLin (Pi.basisFun ℝ (Fin 8)) (Pi.basisFun ℝ (Fin 8)) psiMat) = 1
    rw [LinearMap.det_toLin, psiMat_det]
  rw [hm, hpsi]
  norm_num

/-- The affine map `Φ' x = N x + (1/9, …, 1/9)` on `Fin 8 → ℝ`. -/
private noncomputable def phiAff : C(Fin 8 → ℝ, Fin 8 → ℝ) :=
  ⟨fun x ↦ nEquiv x + (fun _ ↦ (1 : ℝ) / 9),
    (nEquiv.toLinearMap.continuous_of_finiteDimensional).add continuous_const⟩

private theorem phiAff_apply (x : Fin 8 → ℝ) (k : Fin 8) :
    phiAff x k = (if h : k.val < 7 then x ⟨k.val + 1, by omega⟩ else 0) - (∑ j, x j) / 9 + 1 / 9 := by
  have hN : nEquiv x = mMat.mulVec (psiMat.mulVec x) := rfl
  show nEquiv x k + 1 / 9 = _
  rw [hN]
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, mMat, psiMat,
      Matrix.vecMulVec] <;> ring

private theorem relClass_congr8 {P : TopPair} {σ σ' : (TopCat.toSSet.obj P.fst) _⦋8⦌}
    (h : σ = σ')
    (hσ : ∀ i, Set.range (P.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj P.fst).δ i σ)) ⊆
      Set.range P.map)
    (hσ' : ∀ i, Set.range (P.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj P.fst).δ i σ')) ⊆
      Set.range P.map) :
    P.relClass (ModuleCat.of ℤ (ULift ℤ)) (n := 7) σ hσ =
      P.relClass (ModuleCat.of ℤ (ULift ℤ)) (n := 7) σ' hσ' := by
  subst h
  rfl

/-- The boundary pair of the standard `8`-simplex. -/
private noncomputable def boundaryPair8 : TopPair :=
  TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin 9)))
    {t | ∃ i, t.weights i = 0}

/-- The map of pairs induced by a map out of the standard `8`-simplex whose boundary avoids
`q`. -/
private noncomputable def translationPairMap {q : Fin 8 → ℝ}
    (φ : C(Convexity.StdSimplex ℝ (Fin 9), Fin 8 → ℝ))
    (hφ : Set.MapsTo φ {t | ∃ i, t.weights i = 0} {q}ᶜ) :
    boundaryPair8 ⟶ TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ))) :=
  TopPair.ofHom (TopCat.ofHom φ)
    (TopCat.ofHom ⟨fun t ↦ ⟨φ t.1, hφ t.2⟩,
      Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) _⟩)
    (by ext t; rfl)

private theorem translationPairMap_fst {q : Fin 8 → ℝ}
    (φ : C(Convexity.StdSimplex ℝ (Fin 9), Fin 8 → ℝ))
    (hφ : Set.MapsTo φ {t | ∃ i, t.weights i = 0} {q}ᶜ) :
    TopPair.Hom.fst (translationPairMap φ hφ) = TopCat.ofHom φ :=
  rfl

/-- Translating a simplex defines a homotopy of maps of pairs, as long as every intermediate
translate of its boundary avoids the point `q`. -/
private theorem exists_homotopy_translation
    {φ : C(Convexity.StdSimplex ℝ (Fin 9), Fin 8 → ℝ)} {τ : C(Fin 8 → ℝ, Fin 8 → ℝ)}
    {v q : Fin 8 → ℝ} (hτdef : ∀ x, τ x = x + v)
    (h0 : Set.MapsTo φ {t | ∃ i, t.weights i = 0} {q}ᶜ)
    (h1 : Set.MapsTo (τ.comp φ) {t | ∃ i, t.weights i = 0} {q}ᶜ)
    (hH : ∀ (s : unitInterval) (t : Convexity.StdSimplex ℝ (Fin 9)),
      (∃ i, t.weights i = 0) → φ t + (s : ℝ) • v ≠ q) :
    Nonempty (TopPair.Homotopy (translationPairMap φ h0) (translationPairMap (τ.comp φ) h1)) := by
  refine ⟨⟨⟨fun p ↦ φ p.2 + (p.1 : ℝ) • v, by fun_prop⟩, ?_, ?_⟩,
    ⟨⟨fun p ↦ ⟨φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin 9))) from p.2).1 +
        (p.1 : ℝ) • v,
      hH p.1 _ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin 9))) from p.2).2⟩,
      ?_⟩, ?_, ?_⟩, ?_⟩
  · intro t
    show φ t + ((0 : unitInterval) : ℝ) • v = φ t
    simp
  · intro t
    show φ t + (1 : ℝ) • v = τ (φ t)
    rw [hτdef]
    simp
  · exact Continuous.subtype_mk (by fun_prop) _
  · intro t
    apply Subtype.ext
    show φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin 9))) from t).1 +
        ((0 : unitInterval) : ℝ) • v =
      φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin 9))) from t).1
    simp
  · intro t
    apply Subtype.ext
    show φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin 9))) from t).1 +
        ((1 : unitInterval) : ℝ) • v =
      τ (φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin 9))) from t).1)
    rw [hτdef]
    simp
  · ext ⟨t, s⟩
    rfl

/-- The identity `8`-simplex of the standard `8`-simplex. -/
private noncomputable def idSimplex8 :
    (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin 9)))) _⦋8⦌ :=
  ((TopCat.of (Convexity.StdSimplex ℝ (Fin 9))).toSSetObjEquiv _).symm
    (ContinuousMap.id _)

/-- The image of the identity simplex under a map out of the standard `8`-simplex is the
simplex given by that map. -/
private theorem toSSet_map_idSimplex8 {f : C(Convexity.StdSimplex ℝ (Fin 9), Fin 8 → ℝ)}
    {σf : (TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))) _⦋8⦌}
    (hf : (TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _ σf = f) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ idSimplex8 = σf := by
  have hhom : ConcreteCategory.hom (TopCat.ofHom f) = f := rfl
  rw [idSimplex8, TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm, hhom,
    ContinuousMap.comp_id, ← hf, Equiv.symm_apply_apply]

/-- If the faces of a singular `8`-simplex in `Fin 8 → ℝ` avoid `q`, then its boundary points
map into the complement of `q`. -/
private theorem mapsTo_of_faces_avoid {σ : (TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))) _⦋8⦌}
    {q : Fin 8 → ℝ}
    (hσ : ∀ i, Set.range ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).map) :
    Set.MapsTo ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _ σ)
      {t | ∃ i, t.weights i = 0} {q}ᶜ := by
  intro t ht
  obtain ⟨i, hi⟩ := ht
  obtain ⟨t', ht'⟩ := (Convexity.StdSimplex.mem_range_map_succAbove_iff i _).mpr hi
  have hmem : (TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _ σ t ∈
      Set.range ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))).δ i σ)) := by
    refine ⟨t', ?_⟩
    rw [TopCat.toSSetObjEquiv_δ_apply, ← ht']
  have h2 := hσ i hmem
  obtain ⟨⟨y, hy⟩, rfl⟩ := h2
  exact hy

/-- The underlying continuous map of a translated simplex is the composite. -/
private theorem toSSetObjEquiv_map_app_translation {τ : C(Fin 8 → ℝ, Fin 8 → ℝ)}
    {σ : (TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))) _⦋8⦌} :
    (TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _
        ((TopCat.toSSet.map (TopCat.ofHom τ)).app _ σ) =
      τ.comp ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _ σ) := by
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  rfl

/-- The faces of the identity simplex lie in the boundary pair. -/
private theorem idSimplex8_faces :
    ∀ i, Set.range ((TopCat.of (Convexity.StdSimplex ℝ (Fin 9))).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin 9)))).δ i idSimplex8)) ⊆
      Set.range boundaryPair8.map := by
  intro i y hy
  obtain ⟨z, rfl⟩ := hy
  have hval : (TopCat.of (Convexity.StdSimplex ℝ (Fin 9))).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin 9)))).δ i idSimplex8) z =
      z.map i.succAbove := by
    rw [TopCat.toSSetObjEquiv_δ_apply]
    show (TopCat.of (Convexity.StdSimplex ℝ (Fin 9))).toSSetObjEquiv _
        idSimplex8 (z.map i.succAbove) = z.map i.succAbove
    simp only [idSimplex8, Equiv.apply_symm_apply, ContinuousMap.id_apply]
  rw [hval]
  refine ⟨⟨z.map i.succAbove, ⟨i, ?_⟩⟩, rfl⟩
  rw [Convexity.StdSimplex.weights_map]
  simp [Finsupp.mapDomain]

/-- Homotopic maps of pairs out of the boundary pair carry the identity simplex class to the
same homology class. -/
private theorem singularHomologyMap_idSimplex8_eq_of_homotopy {q : Fin 8 → ℝ}
    {F₀ F₁ : boundaryPair8 ⟶ TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))}
    (H : TopPair.Homotopy F₀ F₁) :
    (TopPair.singularHomologyMap F₀ (ModuleCat.of ℤ (ULift ℤ)) 8).hom
        (boundaryPair8.relClass (ModuleCat.of ℤ (ULift ℤ)) (n := 7) idSimplex8
          idSimplex8_faces 1) =
      (TopPair.singularHomologyMap F₁ (ModuleCat.of ℤ (ULift ℤ)) 8).hom
        (boundaryPair8.relClass (ModuleCat.of ℤ (ULift ℤ)) (n := 7) idSimplex8
          idSimplex8_faces 1) := by
  rw [H.congr_singularHomologyMap]

/-- The singular homology map of a pair map out of the boundary pair carries the identity
simplex class to the class of the image simplex. -/
private theorem relClass_singularHomologyMap_idSimplex8_apply {q : Fin 8 → ℝ}
    {F : boundaryPair8 ⟶ TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))} :
    (TopPair.singularHomologyMap F (ModuleCat.of ℤ (ULift ℤ)) 8).hom
        (boundaryPair8.relClass (ModuleCat.of ℤ (ULift ℤ)) (n := 7) idSimplex8
          idSimplex8_faces 1) =
      (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).relClass
        (ModuleCat.of ℤ (ULift ℤ)) (n := 7)
          ((TopCat.toSSet.map (TopPair.Hom.fst F)).app _ idSimplex8)
          (TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset (P := boundaryPair8) idSimplex8 idSimplex8_faces F) 1 := by
  have e := TopPair.relClass_singularHomologyMap (P := boundaryPair8)
    (ModuleCat.of ℤ (ULift ℤ)) idSimplex8 idSimplex8_faces F
  have h := ConcreteCategory.congr_hom e (1 : ULift ℤ)
  simp only [CategoryTheory.ConcreteCategory.comp_apply] at h
  exact h

/-- Two maps of pairs out of the boundary pair that are homotopic induce equal relative
classes on the identity simplex. -/
private theorem relClass_eq_of_homotopy
    {σ τσ : (TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))) _⦋8⦌} {q : Fin 8 → ℝ}
    {F₀ F₁ : boundaryPair8 ⟶ TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))}
    (hσ : ∀ i, Set.range ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).map)
    (hτ : ∀ i, Set.range ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))).δ i τσ)) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).map)
    (hmap0 : (TopCat.toSSet.map (TopPair.Hom.fst F₀)).app _ idSimplex8 = σ)
    (hmap1 : (TopCat.toSSet.map (TopPair.Hom.fst F₁)).app _ idSimplex8 = τσ)
    (H : TopPair.Homotopy F₀ F₁) :
    (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).relClass
        (ModuleCat.of ℤ (ULift ℤ)) (n := 7) σ hσ 1 =
      (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).relClass
        (ModuleCat.of ℤ (ULift ℤ)) (n := 7) τσ hτ 1 := by
  classical
  have c0 := relClass_singularHomologyMap_idSimplex8_apply (F := F₀)
  have c1 := relClass_singularHomologyMap_idSimplex8_apply (F := F₁)
  have key := singularHomologyMap_idSimplex8_eq_of_homotopy H
  have hrel0 := relClass_congr8 (P := TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ))))
    hmap0.symm hσ (TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset (P := boundaryPair8) idSimplex8
      idSimplex8_faces F₀)
  have hrel1 := relClass_congr8 (P := TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ))))
    hmap1.symm hτ (TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset (P := boundaryPair8) idSimplex8
      idSimplex8_faces F₁)
  rw [← hrel0] at c0
  rw [← hrel1] at c1
  exact c0.symm.trans (key.trans c1)

/-- The relative class of a singular simplex in `Fin 8 → ℝ` is unchanged by translating the
simplex, as long as every intermediate translate of its faces avoids the point `q`. -/
private theorem relClass_translation_eq {σ : (TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))) _⦋8⦌}
    {v q : Fin 8 → ℝ} {τ : C(Fin 8 → ℝ, Fin 8 → ℝ)} (hτdef : ∀ x, τ x = x + v)
    (hσ : ∀ i, Set.range ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).map)
    (hτ : ∀ i, Set.range ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))).δ i
        ((TopCat.toSSet.map (TopCat.ofHom τ)).app _ σ))) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).map)
    (hH : ∀ (s : unitInterval) (t : Convexity.StdSimplex ℝ (Fin 9)),
      (∃ i, t.weights i = 0) →
      (TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _ σ t + (s : ℝ) • v ≠ q) :
    (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).relClass (ModuleCat.of ℤ (ULift ℤ)) (n := 7)
        σ hσ 1 =
      (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).relClass (ModuleCat.of ℤ (ULift ℤ)) (n := 7)
        ((TopCat.toSSet.map (TopCat.ofHom τ)).app _ σ) hτ 1 := by
  classical
  set σmap : C(Convexity.StdSimplex ℝ (Fin 9), Fin 8 → ℝ) :=
    (TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _ σ with hσmap
  set τσ : (TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))) _⦋8⦌ :=
    (TopCat.toSSet.map (TopCat.ofHom τ)).app _ σ with hτσ
  have hτσmap : (TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _ τσ = τ.comp σmap :=
    toSSetObjEquiv_map_app_translation
  have hmapσ : Set.MapsTo σmap {t | ∃ i, t.weights i = 0} {q}ᶜ :=
    mapsTo_of_faces_avoid hσ
  have hmapτ : Set.MapsTo (τ.comp σmap) {t | ∃ i, t.weights i = 0} {q}ᶜ := by
    rw [← hτσmap]
    exact mapsTo_of_faces_avoid hτ
  obtain ⟨H⟩ := exists_homotopy_translation hτdef hmapσ hmapτ hH
  refine relClass_eq_of_homotopy hσ hτ ?_ ?_ H
  · rw [translationPairMap_fst]
    exact toSSet_map_idSimplex8 hσmap.symm
  · rw [translationPairMap_fst]
    exact toSSet_map_idSimplex8 hτσmap

/-- The standard basis orientation of `Fin 8 → ℝ` agrees with the Euclidean basis
orientation. -/
private theorem piBasisFun_orientation_map_eq :
    Orientation.map (Fin 8) (EuclideanSpace.equiv (Fin 8) ℝ).toLinearEquiv
        (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation =
      (Pi.basisFun ℝ (Fin 8)).orientation := by
  rw [← Module.Basis.orientation_map]
  congr 1

/-- The local orientation selected by the identity chart at a point of 8-dimensional
Euclidean space EuclideanSpace ℝ (Fin 8) agrees with the homological orientation of the
Euclidean orientation there. -/
private theorem chartLocalOrientation_euclideanSpace_eq (x : EuclideanSpace ℝ (Fin 8)) :
    ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 8))).localOrientationOfOrientedChart
        (x := x) (by simp) (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation
        finrank_euclideanSpace_fin).val =
      ((TauCeti.Manifold.Orientation.euclideanSpace 8).toHomologicalOrientation
        finrank_euclideanSpace_fin x).val := by
  have h1 := TauCeti.Manifold.Orientation.toHomologicalOrientation_apply_eq_localOrientationOfOrientedChart
    finrank_euclideanSpace_fin (TauCeti.Manifold.Orientation.euclideanSpace 8)
    finrank_euclideanSpace_fin
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin 8))) (by simp)
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 8)))
    (by simpa using hasFDerivAt_id (𝕜 := ℝ) x)
    (by
      have hrefl : ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 8))) :
          EuclideanSpace ℝ (Fin 8) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 8)) =
          LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 8)) := rfl
      rw [hrefl, Orientation.map_refl])
  have hωeq : (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation =
      (TauCeti.Manifold.Orientation.euclideanSpace 8).orientationAt x :=
    (TauCeti.Manifold.Orientation.orientationAt_euclideanSpace 8 x).symm
  rw [h1, hωeq]
  rfl

/-- The underlying continuous map of the standard affine simplex. -/
private theorem standardSingularSimplex8_map_apply
    (t : Convexity.StdSimplex ℝ (Fin 9)) (j : Fin 8) :
    ((AlgebraicTopology.Singular.puncturedPair ℝ 8).fst.toSSetObjEquiv _
        (AlgebraicTopology.Singular.standardSingularSimplex 8)) t j =
      t.weights (Fin.castSucc j) - t.weights (Fin.last 8) := by
  simp only [AlgebraicTopology.Singular.standardSingularSimplex, Equiv.apply_symm_apply]
  rfl

private theorem standardAffineSimplex8_sum (t : Convexity.StdSimplex ℝ (Fin 9)) :
    ∑ j, ((AlgebraicTopology.Singular.puncturedPair ℝ 8).fst.toSSetObjEquiv _
        (AlgebraicTopology.Singular.standardSingularSimplex 8)) t j =
      1 - 9 * t.weights (Fin.last 8) := by
  have htot := Fin.sum_univ_castSucc (fun i ↦ t.weights i)
  rw [t.total_of_fintype] at htot
  rw [Finset.sum_congr rfl (g := fun j ↦ t.weights (Fin.castSucc j) - t.weights (Fin.last 8))
    (fun j _ ↦ standardSingularSimplex8_map_apply t j)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  have hcast : ∑ j, t.weights (Fin.castSucc j) = 1 - t.weights (Fin.last 8) := by
    linarith [htot]
  rw [hcast]
  ring

/-- The standard affine simplex is injective. -/
private theorem standardSingularSimplex8_injective :
    Function.Injective ((AlgebraicTopology.Singular.puncturedPair ℝ 8).fst.toSSetObjEquiv _
      (AlgebraicTopology.Singular.standardSingularSimplex 8)) := by
  intro a b hab
  have hlast : a.weights (Fin.last 8) = b.weights (Fin.last 8) := by
    have ha := standardAffineSimplex8_sum a
    have hb := standardAffineSimplex8_sum b
    rw [hab] at ha
    linarith
  refine Convexity.StdSimplex.weights_inj.mp (Finsupp.ext fun i ↦ ?_)
  rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
  · have hj := congrFun hab j
    rw [standardSingularSimplex8_map_apply, standardSingularSimplex8_map_apply] at hj
    linarith
  · exact hlast

/-- The relative class of the standard affine simplex at the origin is the local orientation
selected by the standard basis orientation. -/
private theorem relClass_standardSingularSimplex8_zero :
    (AlgebraicTopology.Singular.puncturedPair ℝ 8).relClass (ModuleCat.of ℤ (ULift ℤ))
        (n := 7) (AlgebraicTopology.Singular.standardSingularSimplex 8)
        (HodgeAtoms.standardSingularSimplex_faces_avoid_origin 7) 1 =
      ((Pi.basisFun ℝ (Fin 8)).orientation.localOrientation
        (Module.finrank_fin_fun ℝ)).val := by
  have h := HodgeAtoms.realModelNormalizationTauCetiPi 7
  norm_num at h
  exact h.symm

section
open TauCeti Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

-- Transport the origin computation through a linear equivalence.
private theorem transportSimplex8 {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] G) (o : Orientation ℝ E (Fin 8)) (hE : finrank ℝ E = 8)
    (hG : finrank ℝ G = 8)
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋8⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of G)) _⦋8⦌)
    (hσ : ∀ i, Set.range ((TopCat.of E).toSSetObjEquiv _ ((TopCat.toSSet.obj _).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).map)
    (hτ : ∀ i, Set.range ((TopCat.of G).toSSetObjEquiv _ ((TopCat.toSSet.obj _).δ i τ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).map)
    (he : ∀ t, e ((TopCat.of E).toSSetObjEquiv _ σ t) = (TopCat.of G).toSSetObjEquiv _ τ t)
    (hs : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).relClass (ModuleCat.of ℤ (ULift ℤ))
      (n := 7) σ hσ 1 = (o.localOrientation hE).val) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).relClass (ModuleCat.of ℤ (ULift ℤ))
      (n := 7) τ hτ 1 = ((o.map _ e.toLinearEquiv).localOrientation hG).val := by
  have hm : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.ofClass (e : E →L[ℝ] G)))).app
      _ σ = τ := by
    apply ((TopCat.of G).toSSetObjEquiv _).injective
    rw [TopCat.toSSetObjEquiv_toSSet_map_app]
    exact ContinuousMap.ext he
  rw [Orientation.localOrientation_map e o hE hG, LocalOrientation.coe_map,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap,
    ← hs]
  exact (TopPair.relClass_localHomologyMap_apply (ModuleCat.of ℤ (ULift ℤ))
    (ContinuousMap.ofClass (e : E →L[ℝ] G)) (n := 7) (S := {0}) (T := {0}) (τ := τ)
    (fun _ h ↦ e.map_eq_zero_iff.mp h) σ hσ hτ hm 1).symm

-- In the coordinates of fullSimplex the transformed standard simplex is centered at 0.
private theorem centeredSimplex8_apply (t : Convexity.StdSimplex ℝ (Fin 9)) (k : Fin 8) :
    nEquiv (((puncturedPair ℝ 8).fst.toSSetObjEquiv _ (standardSingularSimplex 8)) t) k =
      t.weights k.succ - 1 / 9 := by
  let x := ((puncturedPair ℝ 8).fst.toSSetObjEquiv _ (standardSingularSimplex 8)) t
  have h : nEquiv x k + 1 / 9 = _ := phiAff_apply x k
  dsimp only [x] at h
  rw [standardAffineSimplex8_sum] at h
  split at h
  next hk =>
    rw [standardSingularSimplex8_map_apply] at h
    have e : Fin.castSucc (⟨k.val + 1, by omega⟩ : Fin 8) = k.succ := Fin.ext rfl
    rw [e] at h
    linarith
  next hk =>
    have e : k.succ = Fin.last 8 := Fin.ext (by simp; omega)
    rw [e]
    linarith

private theorem centeredSimplex8_avoid {p : EuclideanSpace ℝ (Fin 8)}
    (hp : p ∈ interior (fullSimplex 8))
    (s : unitInterval) (t : Convexity.StdSimplex ℝ (Fin 9)) (ht : ∃ i, t.weights i = 0) :
    (fun k : Fin 8 ↦ t.weights k.succ - 1 / 9) +
      (s : ℝ) • (fun k ↦ (1 : ℝ) / 9 - p k) ≠ 0 := by
  intro he
  let b : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ) / 9)
  have hb : b ∈ interior (fullSimplex 8) := by
    rw [mem_interior_fullSimplex_iff]
    norm_num [b]
  have hi := (convex_fullSimplex 8).interior hb hp
    (sub_nonneg.mpr s.prop.2) s.prop.1 (sub_add_cancel 1 (s : ℝ))
  have hpt : ((fullSimplexEquivStdSimplex 8).symm t).val =
      (1 - (s : ℝ)) • b + (s : ℝ) • p := by
    ext k
    rw [fullSimplexEquivStdSimplex_symm_apply]
    have h := congrFun he k
    change t.weights k.succ - 1 / 9 + (s : ℝ) * (1 / 9 - p k) = 0 at h
    change _ = (1 - (s : ℝ)) * (1 / 9) + (s : ℝ) * p k
    linarith
  rw [← hpt] at hi
  obtain ⟨i, hi0⟩ := ht
  obtain ⟨u, rfl⟩ := (Convexity.StdSimplex.mem_range_map_succAbove_iff i _).mpr hi0
  exact fullSimplex8_face_notMem_interior u hi

private theorem piSimplex8_local {p : EuclideanSpace ℝ (Fin 8)}
    (hp : p ∈ interior (fullSimplex 8))
    (τ : (TopCat.toSSet.obj (TopCat.of (Fin 8 → ℝ))) _⦋8⦌)
    (hτ : ∀ i, Set.range ((TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj _).δ i τ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).map)
    (ht : ∀ t k, (TopCat.of (Fin 8 → ℝ)).toSSetObjEquiv _ τ t k = t.weights k.succ - p k) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (Fin 8 → ℝ)))).relClass
      (ModuleCat.of ℤ (ULift ℤ)) (n := 7) τ hτ 1 =
      ((Pi.basisFun ℝ (Fin 8)).orientation.localOrientation (Module.finrank_fin_fun ℝ)).val := by
  let X := TopCat.of (Fin 8 → ℝ)
  let σ : (TopCat.toSSet.obj X) _⦋8⦌ := (X.toSSetObjEquiv _).symm
    ⟨fun t k ↦ t.weights k.succ - 1 / 9, by
      have h := (fullSimplexEquivStdSimplex 8).symm.continuous
      apply continuous_pi
      intro k
      simp_rw [← fullSimplexEquivStdSimplex_symm_apply]
      fun_prop⟩
  have hσt (t) : X.toSSetObjEquiv _ σ t = fun k ↦ t.weights k.succ - 1 / 9 := by
    simp [σ]
  let v : Fin 8 → ℝ := fun k ↦ 1 / 9 - p k
  let f : C(Fin 8 → ℝ, Fin 8 → ℝ) := ⟨fun x ↦ x + v, by fun_prop⟩
  have hH (s : unitInterval) (t : Convexity.StdSimplex ℝ (Fin 9)) (h : ∃ i, t.weights i = 0) :
      X.toSSetObjEquiv _ σ t + (s : ℝ) • v ≠ 0 := by
    rw [hσt]; exact centeredSimplex8_avoid hp s t h
  have hσ : ∀ i, Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set X)).map := by
    rintro i _ ⟨z, rfl⟩
    refine ⟨⟨_, ?_⟩, rfl⟩
    change X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i σ) z ≠ 0
    rw [TopCat.toSSetObjEquiv_δ_apply]
    have h := hH 0 (z.map i.succAbove) ⟨i, by
      rw [Convexity.StdSimplex.weights_map]; simp [Finsupp.mapDomain]⟩
    simpa using h
  have he : (TopCat.toSSet.map (TopCat.ofHom f)).app _ σ = τ := by
    apply (X.toSSetObjEquiv _).injective
    rw [toSSetObjEquiv_map_app_translation]
    refine ContinuousMap.ext fun t ↦ funext fun k ↦ ?_
    rw [ContinuousMap.comp_apply, hσt, ht]
    change t.weights k.succ - 1 / 9 + (1 / 9 - p k) = _
    ring
  have hτ' : ∀ i, Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i
      ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ))) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set X)).map := by rw [he]; exact hτ
  have hmove := relClass_translation_eq (τ := f) (v := v) (fun _ ↦ rfl) hσ hτ' hH
  have hcon := relClass_congr8 (P := TopPair.ofSubset ({0}ᶜ : Set X)) he hτ' hτ
  rw [hcon] at hmove
  refine hmove.symm.trans ?_
  have hmap := transportSimplex8 nEquiv.toContinuousLinearEquiv (Pi.basisFun ℝ (Fin 8)).orientation
    (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) (standardSingularSimplex 8) σ
    (HodgeAtoms.standardSingularSimplex_faces_avoid_origin 7) hσ
    (fun t ↦ by rw [hσt]; exact funext (centeredSimplex8_apply t)) relClass_standardSingularSimplex8_zero
  have hor := (Orientation.map_eq_iff_det_pos (Pi.basisFun ℝ (Fin 8)).orientation nEquiv
    (by simp)).mpr nEquiv_det_pos
  have heq : nEquiv.toContinuousLinearEquiv.toLinearEquiv = nEquiv := rfl
  rw [heq, hor] at hmap
  exact hmap

private theorem euclideanSimplex8_local {p : EuclideanSpace ℝ (Fin 8)}
    (hp : p ∈ interior (fullSimplex 8))
    (σ : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 8)))) _⦋8⦌)
    (hs : ∀ t k, (TopCat.of (EuclideanSpace ℝ (Fin 8))).toSSetObjEquiv _ σ t k =
      t.weights k.succ)
    (hσ : ∀ i, Set.range ((TopCat.of (EuclideanSpace ℝ (Fin 8))).toSSetObjEquiv _
      ((TopCat.toSSet.obj _).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin 8))))).map) :
    (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin 8))))).relClass
      (ModuleCat.of ℤ (ULift ℤ)) (n := 7) σ hσ 1 =
      ((TauCeti.Manifold.Orientation.euclideanSpace 8).toHomologicalOrientation
        finrank_euclideanSpace_fin p).val := by
  let E := EuclideanSpace ℝ (Fin 8)
  let X := TopCat.of (EuclideanSpace ℝ (Fin 8))
  let f : C(E, E) := ⟨fun y ↦ p + (y - 0), by fun_prop⟩
  have hf : f ⁻¹' {p} ⊆ {0} := by simp [f]
  let u : C(Convexity.StdSimplex ℝ (Fin 9), E) :=
    ⟨fun t ↦ X.toSSetObjEquiv _ σ t - p, by fun_prop⟩
  let τ : (TopCat.toSSet.obj X) _⦋8⦌ := (X.toSSetObjEquiv _).symm u
  have hu (t) : X.toSSetObjEquiv _ τ t = X.toSSetObjEquiv _ σ t - p := by simp [τ, u]
  have hmap : (TopCat.toSSet.map (TopCat.ofHom f)).app _ τ = σ := by
    apply (X.toSSetObjEquiv _).injective
    rw [TopCat.toSSetObjEquiv_toSSet_map_app]
    refine ContinuousMap.ext fun t ↦ ?_
    change p + (X.toSSetObjEquiv _ τ t - 0) = _
    rw [hu, sub_zero, add_sub_cancel]
  have hτ : ∀ i, Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i τ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set X)).map := by
    apply TopPair.range_toSSetObjEquiv_δ_subset_of_toSSet_map_app (n := 7) f
      (T := {p}) (by simp [f])
    rw [hmap]; exact hσ
  let e := (EuclideanSpace.equiv (Fin 8) ℝ).symm
  let j := ContinuousMap.ofClass (e : (Fin 8 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 8))
  let Y := TopCat.of (Fin 8 → ℝ)
  let ρ : (TopCat.toSSet.obj Y) _⦋8⦌ := (Y.toSSetObjEquiv _).symm
    ((ContinuousMap.ofClass (e.symm : EuclideanSpace ℝ (Fin 8) →L[ℝ] (Fin 8 → ℝ))).comp u)
  have hρt (t) : Y.toSSetObjEquiv _ ρ t = e.symm (X.toSSetObjEquiv _ τ t) := by
    simp only [ρ, Equiv.apply_symm_apply, τ, ContinuousMap.comp_apply]
    rfl
  have hj (t) : e (Y.toSSetObjEquiv _ ρ t) = X.toSSetObjEquiv _ τ t := by
    rw [hρt, e.apply_symm_apply]
  have hρ : ∀ i, Set.range (Y.toSSetObjEquiv _ ((TopCat.toSSet.obj Y).δ i ρ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set Y)).map := by
    apply TopPair.range_toSSetObjEquiv_δ_subset_of_toSSet_map_app (n := 7) j
      (T := {0}) (singleton_subset_iff.mpr (map_zero e))
    have he : (TopCat.toSSet.map (TopCat.ofHom j)).app _ ρ = τ := by
      apply (X.toSSetObjEquiv _).injective
      rw [TopCat.toSSetObjEquiv_toSSet_map_app]
      exact ContinuousMap.ext hj
    rw [he]; exact hτ
  have ht (t : Convexity.StdSimplex ℝ (Fin 9)) (k : Fin 8) : Y.toSSetObjEquiv _ ρ t k = t.weights k.succ - p k := by
    rw [hρt, hu]
    exact congrArg (· - p k) (hs t k)
  have hc := transportSimplex8 e (Pi.basisFun ℝ (Fin 8)).orientation
    (Module.finrank_fin_fun ℝ) finrank_euclideanSpace_fin ρ τ hρ hτ hj (piSimplex8_local hp ρ hρ ht)
  have hor : Orientation.map (Fin 8) e.toLinearEquiv (Pi.basisFun ℝ (Fin 8)).orientation =
      (EuclideanSpace.basisFun (Fin 8) ℝ).toBasis.orientation := by
    rw [← piBasisFun_orientation_map_eq]
    exact (Orientation.map (Fin 8) (EuclideanSpace.equiv (Fin 8) ℝ).toLinearEquiv).symm_apply_apply _
  rw [hor, Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl] at hc
  rw [← chartLocalOrientation_euclideanSpace_eq,
    ← TopPair.relClass_localHomologyMap_apply _ f hf τ hτ hσ hmap, hc]
  exact localHomologyMap_translate_localOrientationOfOrientedChart_refl
    (p := (0 : EuclideanSpace ℝ (Fin 8))) (c := p) (by simp) (by simp) hf _ _

-- Adapted in dimension eight from SymplecticGeometry's Orientation.Simplex
-- and DeRham.FundamentalClass (FormalCommons contributors, Apache 2.0).
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {C : Type} [TopologicalSpace C] [ChartedSpace E' C] [IsManifold 𝓘(ℝ, E') ∞ C]
  [T2Space C] [CompactSpace C]

omit [CompactSpace C] in
private theorem relativeClass8
    (σ : SmoothSimplex 𝓘(ℝ, E') C 8) {U : Opens (EuclideanSpace ℝ (Fin 8))}
    (hU : fullSimplex 8 ⊆ U) {g : EuclideanSpace ℝ (Fin 8) → C}
    (hgσ : ∀ x : fullSimplex 8, g x = σ.toContinuousMap x)
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 8))))
    (hE' : finrank ℝ E' = 8)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E') C (Fin 8))
    (ho : ∀ x ∈ U, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (TauCeti.Manifold.Orientation.euclideanSpace 8) o g x)
    {K : Set C} (hK : IsCompact K) (hKg : K ⊆ g '' interior (fullSimplex 8)) :
    (TopPair.ofSubset (Kᶜ : Set (TopCat.of C))).relClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := 7)
        σ.val (range_toSSetObjEquiv_δ_subset_compl8 σ hU hgσ hg hKg) 1 =
      (o.toHomologicalOrientation hE').fundamentalClassOn hE' hK := by
  refine HomologicalOrientation.eq_fundamentalClassOn _ hE' hK fun x hx ↦ ?_
  obtain ⟨p, hp, rfl⟩ := hKg hx
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hE8 : finrank ℝ (EuclideanSpace ℝ (Fin 8)) = 7 + 1 := finrank_euclideanSpace_fin
  let p' : U := ⟨p, hU (interior_subset hp)⟩
  let f : C(U, C) := ⟨g ∘ (↑), hg.continuous⟩
  let ι : C(U, EuclideanSpace ℝ (Fin 8)) := ⟨(↑), continuous_subtypeVal⟩

  let σU : (TopCat.toSSet.obj (TopCat.of U)) _⦋8⦌ :=
    ((TopCat.of U).toSSetObjEquiv _).symm
      ⟨fun y ↦ ⟨((fullSimplexEquivStdSimplex 8).symm y : EuclideanSpace ℝ (Fin 8)),
        hU (Subtype.prop _)⟩, by fun_prop⟩
  have hmapσ : (TopCat.toSSet.map (TopCat.ofHom f)).app _ σU = σ.val := by
    refine ((TopCat.of C).toSSetObjEquiv _).injective (ContinuousMap.ext fun y ↦ ?_)
    rw [TopCat.toSSetObjEquiv_toSSet_map_app]
    have h := hgσ ((fullSimplexEquivStdSimplex 8).symm y)
    rw [SmoothSimplex.toContinuousMap_apply, Homeomorph.apply_symm_apply] at h
    exact h
  let std := (TopCat.toSSet.map (TopCat.ofHom ι)).app _ σU
  have ht (t) : (TopCat.of (EuclideanSpace ℝ (Fin 8))).toSSetObjEquiv _ std t =
      ((fullSimplexEquivStdSimplex 8).symm t).val := rfl
  have hstd : ∀ i, Set.range ((TopCat.of (EuclideanSpace ℝ (Fin 8))).toSSetObjEquiv _
      ((TopCat.toSSet.obj _).δ i std)) ⊆ Set.range
      (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin 8))))).map := by
    rintro i _ ⟨z, rfl⟩
    refine ⟨⟨_, ?_⟩, rfl⟩
    change (TopCat.of (EuclideanSpace ℝ (Fin 8))).toSSetObjEquiv _
      ((TopCat.toSSet.obj _).δ i std) z ≠ p
    rw [TopCat.toSSetObjEquiv_δ_apply, ht]
    intro he
    exact fullSimplex8_face_notMem_interior z (he.symm ▸ hp)
  have hf : f ⁻¹' {f p'} ⊆ {p'} := fun _ hz ↦ hg.injective hz
  have hι : ι ⁻¹' {ι p'} ⊆ {p'} := fun _ hz ↦ Subtype.ext hz
  -- The faces of the simplex read on `U` avoid `p`.
  have hσU := TopPair.range_toSSetObjEquiv_δ_subset_of_toSSet_map_app ι (S := {p'}) (T := {p})
    (fun _ hz ↦ congrArg Subtype.val hz) σU hstd
  let oU := (TauCeti.Manifold.Orientation.euclideanSpace 8).restrict U
  -- The class of the simplex read on `U` is the local orientation of `U` at `p`.
  have hclass : (TopPair.ofSubset ({p'}ᶜ : Set (TopCat.of U))).relClass R (n := 7)
      σU hσU 1 = (oU.toHomologicalOrientation hE8 p').val := by
    have hpU : p ∈ Set.range ι := by simpa [ι] using hU (interior_subset hp)
    have hinj := U.isOpenEmbedding'.injective_localHomologyMap R (j := ι) (A := {p'}) (T := {p})
      (by ext z; simp [p', ι, Subtype.ext_iff]) isClosed_singleton (singleton_subset_iff.2 hpU) 8
    have hU' := (TauCeti.Manifold.Orientation.euclideanSpace 8).isOrientationPreservingAt_restrict U p'
    apply hinj
    rw [TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation hE8 hE8 ι hι hU',
      TopPair.relClass_localHomologyMap_apply R ι hι _ hσU hstd
        (τ := std) rfl,
      euclideanSimplex8_local hp std (fun t k ↦ fullSimplexEquivStdSimplex_symm_apply t k) hstd]
    -- `ι p'` is `p`, and the two proofs of `finrank ℝ ℝ⁸ = 8` agree.
    rfl
  have hmap := TopPair.relClass_localHomologyMap_apply R f (T := {g p}) hf σU hσU
    (τ := σ.val) (fun i ↦ (range_toSSetObjEquiv_δ_subset_compl8 σ hU hgσ hg hKg i).trans
      (TopPair.range_map_ofSubset_compl_subset (singleton_subset_iff.2 hx)))
    hmapσ
  -- `g` read on `U` preserves orientation from the restricted standard orientation to `o`.
  have hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt oU o f p' :=
    (ho p p'.prop).comp (f := Subtype.val)
      ((TauCeti.Manifold.Orientation.euclideanSpace 8).isOrientationPreservingAt_restrict U p')
  rw [← ConcreteCategory.comp_apply, TopPair.relClass_localHomologyRestriction, ← hmap, hclass,
    TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation hE8 hE' f hf hfo]
  rfl

open TauCeti.Manifold.Orientation

private theorem localIntegral8 (hE' : finrank ℝ E' = 8)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E') C (Fin 8))
    (z : ((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).cycles 8)
    (hz : (smoothSingularHomologyIso 𝓘(ℝ, E') C (ModuleCat.of ℤ (ULift.{0} ℤ)) 8).hom.hom
      ((((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 8).hom z) =
      (o.toHomologicalOrientation hE').fundamentalClass hE')
    {U : Opens (EuclideanSpace ℝ (Fin 8))} {g : EuclideanSpace ℝ (Fin 8) → C}
    (hU : fullSimplex 8 ⊆ U) (hgs : ContMDiffOn (𝓡 8) 𝓘(ℝ, E') ∞ g U)
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin 8))))
    (ho : ∀ y ∈ U, IsOrientationPreservingAt (euclideanSpace 8) o g y)
    {ψ : RoughForm 𝓘(ℝ, E') C ℝ 8} (hψ : IsSmoothForm 𝓘(ℝ, E') 1 ψ)
    (hsupp : _root_.tsupport (α := E' [⋀^Fin 8]→L[ℝ] ℝ) ψ ⊆ g '' interior (fullSimplex 8)) :
    (integrationCochain (R := ℤ) ψ).hom
      (((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.hom).app
        (smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet)).f 8).hom
        ((((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles 8).hom z)) = integralTopForm o ψ := by
  set κ := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.hom).app
    (smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet)
  let σ : SmoothSimplex 𝓘(ℝ, E') C 8 := SmoothSimplex.ofContMDiffOn hgs (U.isOpen.mem_nhdsSet.2 hU)
  have hgσ (y : fullSimplex 8) : g y = σ.toContinuousMap y := by simp [σ]
  have hK : IsCompact (_root_.tsupport (α := E' [⋀^Fin 8]→L[ℝ] ℝ) ψ) :=
    (isClosed_tsupport _).isCompact
  let W : Opens C := ⟨(_root_.tsupport (α := E' [⋀^Fin 8]→L[ℝ] ℝ) ψ)ᶜ, hK.isClosed.isOpen_compl⟩
  have hσ := range_toSSetObjEquiv_δ_subset_compl8 σ hU hgσ hg hsupp
  -- In `H₈(C, W)`, both `z` and `σ` give the fundamental class along the support of `ψ`.
  obtain ⟨b, c, hbc⟩ := exists_smoothSingular_sub_eq_d_add_of_relClass (n := 7) W z σ 1 hσ (by
    rw [hz]
    exact ((o.toHomologicalOrientation hE').singularHomologyπ_fundamentalClass hE' hK).trans
      (relativeClass8 σ hU hgσ hg hE' o ho hK hsupp).symm)
  -- `ψ` integrates to zero over `∂ b`, by Stokes' theorem, and over `c`, where it vanishes.
  have hd : (integrationCochain (R := ℤ) ψ).hom ((κ.f 8).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).d 9 8 b)) = 0 := by
    simpa using ConcreteCategory.congr_hom (HomologicalComplex.d_comp_f_comp_eq_zero κ
      (d_comp_integrationCochain_eq_zero (p := 8) hψ (mextDeriv_eq_zero_of_finrank_le hE'.le ψ)))
      b
  have hc : (integrationCochain (R := ℤ) ψ).hom ((κ.f 8).hom ((SSet.chainComplexMap
      (smoothSingularSubcomplexMap (Subtype.val : W → C) (contMDiff_subtypeVal (I := 𝓘(ℝ, E'))))
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f 8 c)) = 0 := by
    have h0 : mpullback 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → C) ψ = 0 :=
      funext fun y ↦ mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport y.prop)
    have h : (SSet.chainComplexMap (smoothSingularSubcomplexMap (Subtype.val : W → C)
        (contMDiff_subtypeVal (I := 𝓘(ℝ, E')))) (ModuleCat.of ℤ (ULift.{0} ℤ))).f 8 ≫ κ.f 8 ≫
          integrationCochain (R := ℤ) ψ = 0 := by
      rw [SSet.chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
        integrationCochain_naturality, h0, integrationCochain_zero, Limits.comp_zero]
    simpa using ConcreteCategory.congr_hom h c
  have hι : (integrationCochain (R := ℤ) ψ).hom ((κ.f 8).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ).hom 1)) = σ.integral ψ := by
    rw [← ConcreteCategory.comp_apply _ (κ.f 8), SSet.ιChainComplex_chainComplexFunctor_map_app_f,
      ConcreteCategory.comp_apply, integrationCochain_ιChainComplex, uliftIntIso_hom_apply,
      ULift.one_down, one_smul]
  rw [← sub_add_cancel ((((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles 8).hom z) (((smoothSingularSubcomplex 𝓘(ℝ, E') C :
        SSet).ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ).hom 1),
    hbc, map_add, map_add, map_add, map_add, hd, hc, hι,
    σ.integral_eq_integralTopForm o hU hgσ hg ho
      (hψ.integrableTopForm hK (finBasisOfFinrankEq ℝ E' hE'))
      (hsupp.trans (image_mono interior_subset))]
  simp only [add_zero, zero_add]

private theorem realPeriod8 (hE' : finrank ℝ E' = 8)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E') C (Fin 8)) (φ : closedForms 𝓘(ℝ, E') C 8) :
    integralTopForm o φ.val.val = closedFormHomologyPeriod φ
      ((uliftIntHomologyIso (TopCat.of C) 8).hom.hom
        ((o.toHomologicalOrientation hE').fundamentalClass hE')) := by
  -- A smooth cycle `z` with coefficients `ULift ℤ` representing the fundamental class.
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ 8
    ((smoothSingularHomologyIso 𝓘(ℝ, E') C (ModuleCat.of ℤ (ULift.{0} ℤ)) 8).inv.hom
      ((o.toHomologicalOrientation hE').fundamentalClass hE'))
  have hz' : (smoothSingularHomologyIso 𝓘(ℝ, E') C (ModuleCat.of ℤ (ULift.{0} ℤ)) 8).hom.hom
      ((((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ 8).hom z) =
      (o.toHomologicalOrientation hE').fundamentalClass hE' := by
    rw [hz, Iso.inv_hom_id_apply]
  -- Read with coefficients `ℤ`, the class of `z` is that of an integral cycle, over which the
  -- period of `φ` is the integral of `φ`.
  rw [← hz', closedFormHomologyPeriod_uliftIntHomologyIso_smoothSingularHomologyIso]
  -- A finite cover of `C` by images of interiors of positively oriented simplices.
  choose U g hU hgs hg ho hx using
    exists_isOpenEmbedding_isOrientationPreservingAt_fullSimplex o
  have hV (x : C) : IsOpen (g x '' interior (fullSimplex 8)) := by
    have e : g x '' interior (fullSimplex 8) =
        (g x ∘ ((↑) : U x → EuclideanSpace ℝ (Fin 8))) '' ((↑) ⁻¹' interior (fullSimplex 8)) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hU x (interior_subset hp)⟩, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [e]
    exact (hg x).isOpenMap _ (isOpen_interior.preimage continuous_subtypeVal)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ g x '' interior (fullSimplex 8))
    hV fun x _ ↦ mem_iUnion.2 ⟨x, hx x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E') isClosed_univ
    (fun x : t ↦ g x '' interior (fullSimplex 8)) (fun x ↦ hV x) fun y hy ↦ by simpa using ht hy
  -- Split `φ` along a subordinate partition of unity; both sides are additive.
  let ψ : t → RoughForm 𝓘(ℝ, E') C ℝ 8 := fun i y ↦ ρ i y • φ.val.val y
  have hφψ : φ.val.val = ∑ i, ψ i := by
    funext y
    rw [Finset.sum_apply, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ y),
      one_smul]
  have hψ (i : t) : IsSmoothForm 𝓘(ℝ, E') 1 (ψ i) :=
    (φ.val.isSmoothForm.of_le (by simp)).fun_smul ((ρ i).contMDiff.of_le (by simp))
  have hsupp (i : t) : _root_.tsupport (α := E' [⋀^Fin 8]→L[ℝ] ℝ) (ψ i) ⊆
      g i '' interior (fullSimplex 8) :=
    (tsupport_smul_subset_left (α := E' [⋀^Fin 8]→L[ℝ] ℝ) (ρ i) φ.val.val).trans (hρ i)
  rw [hφψ, integralTopForm_sum o ψ Finset.univ fun i _ ↦ (hψ i).integrableTopForm
      (isClosed_tsupport _).isCompact (finBasisOfFinrankEq ℝ E' hE'),
    integrationCochain_sum ψ Finset.univ fun i _ ↦ (hψ i).of_le (by simp), ModuleCat.hom_sum,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (localIntegral8 hE' o z
    hz' (hU i) (hgs i) (hg i) (ho i) (hψ i) (hsupp i)).symm

end

section
open TauCeti HodgeAtoms
local notation "ℤ₀" => ModuleCat.of ℤ ℤ
local notation "ℂ₀" => ModuleCat.of ℂ ℂ
local notation "castℂ" => (Int.castRingHom ℂ)
local notation "coeffℂ" => (ModuleCat.unitToRestrictScalars (Int.castRingHom ℂ))

private theorem castCycles_naturality {K L : SSet.{0}} (i : K ⟶ L) (n : ℕ) :
    HomologicalComplex.cyclesMap (SSet.chainComplexMap i ℤ₀) n ≫
      SSet.restrictScalarsCyclesMap castℂ coeffℂ L n =
    SSet.restrictScalarsCyclesMap castℂ coeffℂ K n ≫
      (ModuleCat.restrictScalars castℂ).map
        (HomologicalComplex.cyclesMap (SSet.chainComplexMap i ℂ₀) n) := by
  rw [← cancel_mono ((ModuleCat.restrictScalars castℂ).map ((L.chainComplex ℂ₀).iCycles n)),
    Category.assoc, SSet.restrictScalarsCyclesMap_iCycles, ← Category.assoc,
    HomologicalComplex.cyclesMap_i, Category.assoc, SSet.chainComplexMap_f_restrictScalarsChainMap,
    Category.assoc, ← Functor.map_comp, HomologicalComplex.cyclesMap_i, Functor.map_comp,
    SSet.restrictScalarsCyclesMap_iCycles_assoc]

private theorem integralToComplex_cycle (M : Type) [TopologicalSpace M] (n : ℕ)
    (z : ((TopCat.toSSet.obj (TopCat.of M)).chainComplex ℤ₀).cycles n) :
    integralToComplexHomology M n
      ((((TopCat.toSSet.obj (TopCat.of M)).chainComplex ℤ₀).homologyπ n).hom z) =
    (((TopCat.toSSet.obj (TopCat.of M)).chainComplex ℂ₀).homologyπ n).hom
      ((SSet.restrictScalarsCyclesMap castℂ coeffℂ (TopCat.toSSet.obj (TopCat.of M)) n).hom z) := by
  let X := TopCat.of M
  let K := TopCat.toSSet.obj X
  let F := ModuleCat.restrictScalars castℂ
  let m := SSet.restrictScalarsChainMap castℂ coeffℂ K
  have h : (K.chainComplex ℤ₀).homologyπ n ≫ HomologicalComplex.homologyMap m n ≫
      (Functor.mapHomologicalComplexCompHomologyFunctorIso F
        (ComplexShape.down ℕ) n).hom.app (K.chainComplex ℂ₀) =
      SSet.restrictScalarsCyclesMap castℂ coeffℂ K n ≫ F.map ((K.chainComplex ℂ₀).homologyπ n) := by
    rw [HomologicalComplex.homologyπ_naturality_assoc,
      Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app,
      SSet.restrictScalarsCyclesMap_def, Category.assoc]
  have hspec := generalChainCoefficientChange.2.1 castℂ
  have hm : (generalChainCoefficientChange.1 castℂ).2.1 X = m := by
    rw [hspec.2.1 X, generalChainCoefficientChange.2.2.1]
    exact (SSet.restrictScalarsChainMap_def _ _ _).symm
  have hhom := hspec.2.2.2.2.2.2.2.2.2.2.1 X n
  rw [hm] at hhom
  rw [integralToComplexHomology_eq, hhom]
  exact ConcreteCategory.congr_hom h z

private theorem integralToComplex_pushCycle (M : Type) [TopologicalSpace M] (n : ℕ)
    {K : SSet.{0}} (i : K ⟶ TopCat.toSSet.obj (TopCat.of M)) (z : (K.chainComplex ℤ₀).cycles n) :
    integralToComplexHomology M n
      ((SSet.homologyMap i ℤ₀ n).hom (((K.chainComplex ℤ₀).homologyπ n).hom z)) =
    (SSet.homologyMap i ℂ₀ n).hom (((K.chainComplex ℂ₀).homologyπ n).hom
      ((SSet.restrictScalarsCyclesMap castℂ coeffℂ K n).hom z)) := by
  have hi := ConcreteCategory.congr_hom (castCycles_naturality i n) z
  simp only [ConcreteCategory.comp_apply, ModuleCat.restrictScalars.map_apply] at hi
  have hZ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (SSet.chainComplexMap i ℤ₀) n) z
  have hC := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (SSet.chainComplexMap i ℂ₀) n)
    ((SSet.restrictScalarsCyclesMap castℂ coeffℂ K n).hom z)
  simp only [ConcreteCategory.comp_apply] at hZ hC
  refine (congrArg (integralToComplexHomology M n) hZ).trans ?_
  refine (integralToComplex_cycle M n _).trans (Eq.trans ?_ hC.symm)
  exact congrArg (((TopCat.toSSet.obj (TopCat.of M)).chainComplex ℂ₀).homologyπ n).hom hi

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

private theorem simplexIntegral_ofReal [IsManifold I 1 M] (φ : SmoothForm I M ℝ k) (σ : SmoothSimplex I M k) :
    σ.integral (RoughForm.mapCoeff Complex.ofRealCLM φ.val) = ((σ.integral (φ.val : RoughForm I M ℝ k) : ℝ) : ℂ) := by
  rw [SmoothSimplex.integral_def, SmoothSimplex.integral_def, mpullbackWithin_mapCoeff]
  refine Eq.trans ?_ (Complex.ofRealCLM.integral_comp_comm
    (σ.integrableOn_mpullbackWithin (φ.isSmoothForm.of_le (by simp)) σ.extension_coe))
  congr 1
  funext x
  exact RoughForm.mapCoeff_apply Complex.ofRealCLM _ x _

private theorem chainIntegral_ofReal [IsManifold I 1 M] (φ : SmoothForm I M ℝ k)
    (v : ((smoothSingularSubcomplex I M : SSet).chainComplex ℤ₀).X k) :
    (integrationCochain (R := ℂ) (RoughForm.mapCoeff Complex.ofRealCLM φ.val)).hom
      (((SSet.restrictScalarsChainMap castℂ coeffℂ (smoothSingularSubcomplex I M : SSet)).f k).hom v) =
      ((integrationCochain (R := ℤ) φ.val).hom v : ℂ) := by
  let K := (smoothSingularSubcomplex I M : SSet)
  let Z := (K.chainComplex ℤ₀).X k
  let W := (K.chainComplex ℂ₀).X k
  let extend : Z →+ W := ((SSet.restrictScalarsChainMap castℂ coeffℂ K).f k).hom.toAddMonoidHom
  let integrate : W →+ ℂ :=
    (integrationCochain (R := ℂ) (RoughForm.mapCoeff Complex.ofRealCLM φ.val)).hom.toAddMonoidHom
  let realIntegral : Z →+ ℝ :=
    (integrationCochain (R := ℤ) (φ.val : RoughForm I M ℝ k)).hom.toAddMonoidHom
  change integrate (extend v) = (realIntegral v : ℂ)
  obtain ⟨w, rfl⟩ := (K.chainsLinearEquivFinsupp (k := ℤ) ℤ k).symm.surjective v
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, Complex.ofReal_add]
  | single σ a =>
    rw [SSet.chainsLinearEquivFinsupp_symm_single]
    let σ' : SmoothSimplex I M k := σ
    have he : extend ((K.ιChainComplex (R := ℤ₀) σ).hom a) =
        (K.ιChainComplex (R := ℂ₀) σ).hom (a : ℂ) :=
      (SSet.restrictScalarsChainMap_f_ιChainComplex castℂ coeffℂ K σ a).trans
        (congrArg (K.ιChainComplex (R := ℂ₀) σ).hom
          (ModuleCat.unitToRestrictScalars_apply castℂ a))
    have hc : integrate ((K.ιChainComplex (R := ℂ₀) σ).hom (a : ℂ)) =
        (a : ℂ) • σ'.integral (RoughForm.mapCoeff Complex.ofRealCLM φ.val) :=
      integrationCochain_ιChainComplex (R := ℂ) (RoughForm.mapCoeff Complex.ofRealCLM φ.val) σ' _
    have hr : realIntegral ((K.ιChainComplex (R := ℤ₀) σ).hom a) =
        a • σ'.integral (φ.val : RoughForm I M ℝ k) :=
      integrationCochain_ιChainComplex (R := ℤ) (φ.val : RoughForm I M ℝ k) σ' a
    rw [he, hc, hr, simplexIntegral_ofReal, smul_eq_mul, zsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_intCast]

private theorem comparison_period_integral [FiniteDimensional ℝ E] [T2Space M]
    [SigmaCompactSpace M] [IsManifold I ∞ M]
    (η : TauCeti.closedForms I M k) (θ : complexClosedForms I M k)
    (hθ : θ.1 = SmoothForm.mapCoeff Complex.ofRealCLM η.1)
    (c : ((singularChains ℤ).obj (TopCat.of M)).homology k) :
    ((TopCat.of M).singularKronecker ℂ k
      (complexDeRhamComparison I M k (complexDeRhamCohomology.mk I k θ))).hom
        (integralToComplexHomology M k c) = (closedFormHomologyPeriod η c : ℂ) := by
  let K := (smoothSingularSubcomplex I M : SSet)
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ k
    ((smoothSingularHomologyIso I M ℤ₀ k).inv.hom c)
  have hc : (SSet.homologyMap (smoothSingularSubcomplex I M).ι ℤ₀ k).hom
      (((K.chainComplex ℤ₀).homologyπ k).hom z) = c := by
    rw [← smoothSingularHomologyIso_hom, hz]
    exact Iso.inv_hom_id_apply (smoothSingularHomologyIso I M ℤ₀ k) c
  rw [← hc, closedFormHomologyPeriod_homologyMap_ι_homologyπ, integralToComplex_pushCycle,
    ← smoothSingularHomologyIso_hom]
  refine (complexDeRhamComparison_period I M k θ
    ((SSet.restrictScalarsCyclesMap castℂ coeffℂ K k).hom z)).trans ?_
  rw [hθ, SmoothForm.coe_mapCoeff]
  have h := SSet.restrictScalarsCyclesMap_iCycles_apply castℂ coeffℂ K k z
  rw [ModuleCat.restrictScalars.map_apply] at h
  exact (congrArg (integrationCochain (R := ℂ)
    (RoughForm.mapCoeff Complex.ofRealCLM η.val.val)).hom h).trans (chainIntegral_ofReal η.val _)

end

/-- For a smooth cubic fourfold, the Kronecker pairing of the complex de Rham comparison
class of a closed complex `8`-form that is the complexification of a closed real `8`-form
`η`, evaluated on the complexification of the fundamental class of the homological
orientation of the complex orientation, is the integral of `η` over `X(ℂ)` with the complex
orientation, cast to `ℂ`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.cup_eq_integral.period_eq_integral_top_form"]
theorem cupEqIntegral_period_eq_integralTopForm
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    letI : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
    ∀ (η : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
          ((2 + 2) + (2 + 2)))
      (θ : TauCeti.complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
          ((2 + 2) + (2 + 2)))
      (hθ : θ.1 = TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM η.1),
      (X.singularKronecker ℂ ((2 + 2) + (2 + 2))
          (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y) ((2 + 2) + (2 + 2))
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ)
              ((2 + 2) + (2 + 2)) θ))).hom
        (HodgeAtoms.integralToComplexHomology (AlgebraicGeometry.ComplexPoint Y)
          ((2 + 2) + (2 + 2))
          ((TauCeti.uliftIntHomologyIso (TopCat.of (AlgebraicGeometry.ComplexPoint Y))
              ((2 + 2) + (2 + 2))).hom.hom
            ((((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
                (AlgebraicGeometry.ComplexPoint Y)).reindex
              (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp))).toHomologicalOrientation
              (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
                rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])).fundamentalClass
              (show Module.finrank ℝ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by
                rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex])))) =
        ((TauCeti.integralTopForm
          ((TauCeti.complexManifoldOrientation (Fin 4 → ℂ)
            (AlgebraicGeometry.ComplexPoint Y)).reindex
            (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = (2 + 2) + (2 + 2) by simp)))
          η.1.1 : ℝ) : ℂ) := by
  intro _fourfold Y X _cp η θ hθ
  let _ : AlgebraicGeometry.Smooth Y.hom := hSmooth
  let _ : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  let _ : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  let _ : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  let _ : QuasiSeparated Y.hom := inferInstance
  let _ : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  let _ : ConnectedSpace Y.left := inferInstance
  let _ : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
    AlgebraicGeometry.ComplexPoint.connectedSpace Y
  let _ : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
  let _ : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  let _ : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  let _ : CompactSpace (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.1
  let o := (TauCeti.complexManifoldOrientation (Fin 4 → ℂ) (ComplexPoint Y)).reindex
    (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = 8 by simp))
  have hn : Module.finrank ℝ (Fin 4 → ℂ) = 8 := by
    rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
  refine Eq.trans ?_ (congrArg Complex.ofReal (realPeriod8 hn o η).symm)
  exact comparison_period_integral η θ hθ _

end
