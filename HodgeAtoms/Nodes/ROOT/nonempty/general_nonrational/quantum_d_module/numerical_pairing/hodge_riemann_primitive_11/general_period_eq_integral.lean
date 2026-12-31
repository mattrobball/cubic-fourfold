module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Abelian
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.Period
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
import HodgeConjecture.Definitions.AlgebraicTopology.LocalHomology.FundamentalClass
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
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.simplex_class_bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
import TauCeti.Geometry.Manifold.SmoothSingular.TopForm
import Mathlib.Data.Matrix.Mul
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Geometry.Manifold.SmoothSingular.Chains
import Mathlib.Geometry.Manifold.PartitionOfUnity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology.api

public section

open CategoryTheory AlgebraicTopology.Singular
open scoped BigOperators Manifold ContDiff Simplicial

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

/-- A face point of the standard simplex in `Fin (n+1) → ℝ` is not in its interior. -/
private theorem fullSimplex_face_notMem_interior (n : ℕ) {i : Fin (n + 2)}
    (z : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    ((TauCeti.fullSimplexEquivStdSimplex (n + 1)).symm (z.map i.succAbove)).val ∉
      interior (TauCeti.fullSimplex (n + 1)) := by
  intro h
  rw [TauCeti.mem_interior_fullSimplex_iff] at h
  obtain ⟨hpos, hsum⟩ := h
  have hwi : (z.map i.succAbove).weights i = 0 := by
    rw [Convexity.StdSimplex.weights_map]
    simp [Finsupp.mapDomain]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · have hsum1 : ∑ k : Fin (n + 1), ((TauCeti.fullSimplexEquivStdSimplex (n + 1)).symm
        (z.map (0 : Fin (n + 2)).succAbove)).val k = 1 := by
      have htot : ∑ k : Fin (n + 2), (z.map (0 : Fin (n + 2)).succAbove).weights k = 1 :=
        (z.map (0 : Fin (n + 2)).succAbove).total_of_fintype
      rw [Fin.sum_univ_succ, hwi, zero_add] at htot
      rw [← htot]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [TauCeti.fullSimplexEquivStdSimplex_symm_apply]
    rw [hsum1] at hsum
    exact lt_irrefl 1 hsum
  · have hj : ((TauCeti.fullSimplexEquivStdSimplex (n + 1)).symm
        (z.map (Fin.succ j).succAbove)).val j = 0 := by
      rw [TauCeti.fullSimplexEquivStdSimplex_symm_apply]
      exact hwi
    have hj0 := hpos j
    rw [hj] at hj0
    exact lt_irrefl 0 hj0

/-- The faces of a smooth simplex given by an open embedding avoid any compact set
contained in the interior image. -/
private theorem range_toSSetObjEquiv_δ_subset_compl (n : ℕ)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {C : Type*} [TopologicalSpace C] [ChartedSpace E' C]
    (σ : TauCeti.SmoothSimplex 𝓘(ℝ, E') C (n + 1))
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : TauCeti.fullSimplex (n + 1) ⊆ ↑U) {g : EuclideanSpace ℝ (Fin (n + 1)) → C}
    (hgσ : ∀ x : TauCeti.fullSimplex (n + 1), g x = σ.toContinuousMap x)
    (hg : Topology.IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin (n + 1)))))
    {K : Set C} (hKg : K ⊆ g '' interior (TauCeti.fullSimplex (n + 1))) (i : Fin (n + 2)) :
    Set.range ((TopCat.of C).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of C)).δ i σ.val)) ⊆
      Set.range (TopPair.ofSubset (Kᶜ : Set (TopCat.of C))).map := by
  rintro _ ⟨z, rfl⟩
  refine ⟨⟨_, fun hK ↦ ?_⟩, rfl⟩
  obtain ⟨p, hp, hpz⟩ := hKg hK
  set v : TauCeti.fullSimplex (n + 1) :=
    (TauCeti.fullSimplexEquivStdSimplex (n + 1)).symm (z.map i.succAbove) with hv
  have hweq : z.map i.succAbove = TauCeti.fullSimplexEquivStdSimplex (n + 1) v := by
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
  exact fullSimplex_face_notMem_interior n z (by rw [← hvp]; exact hp)

/-- The map `Ψ` on `Fin (n+1) → ℝ` sending `x` to the vector whose `k`-th coordinate is
`x_{k+1} - x_0` for `k < n` and `-x_0` for `k = n`. -/
private def psiMap (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x k := (if h : k.val < n then x ⟨k.val + 1, by omega⟩ else 0) - x 0
  map_add' x y := by
    funext k
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The inverse of `Ψ`: sends `y` to `(-y_n, y_0 - y_n, …, y_{n-1} - y_n)`. -/
private def psiInvMap (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y j := if j = 0 then -y (Fin.last n) else y ⟨j.val - 1, by have := j.isLt; omega⟩ - y (Fin.last n)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The linear equivalence `Ψ` on `Fin (n+1) → ℝ`. -/
private def psiEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  LinearEquiv.ofLinear (psiMap n) (psiInvMap n)
    (by
      apply LinearMap.ext
      intro y
      funext k
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hk : k.val < n
      · have h0 : psiInvMap n y 0 = -y (Fin.last n) := by simp [psiInvMap]
        have hsucc : psiInvMap n y ⟨k.val + 1, by omega⟩ = y k - y (Fin.last n) := by
          have hne : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
            intro hcontra
            have h2 := congrArg Fin.val hcontra
            simp at h2
          simp only [psiInvMap, LinearMap.coe_mk, AddHom.coe_mk, if_neg hne]
          congr 1
        simp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hk]
        rw [hsucc, h0]
        ring
      · have hklast : k = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := k.isLt; omega)
        have h0 : psiInvMap n y 0 = -y (Fin.last n) := by simp [psiInvMap]
        simp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hk]
        rw [h0, hklast]
        simp)
    (by
      apply LinearMap.ext
      intro x
      funext j
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · simp [psiInvMap, psiMap]
      · have hlt : (Fin.castSucc k).val < n := by
          rw [Fin.val_castSucc]
          exact k.isLt
        have hlast : ¬ (Fin.last n).val < n := by simp
        have e1 : (⟨(Fin.succ k).val - 1, by have := (Fin.succ k).isLt; omega⟩ : Fin (n + 1)) = Fin.castSucc k := Fin.ext rfl
        simp only [psiInvMap, LinearMap.coe_mk, AddHom.coe_mk, if_neg (Fin.succ_ne_zero k)]
        rw [e1]
        simp only [psiMap, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hlt, dif_neg hlast]
        have e2 : (⟨(Fin.castSucc k).val + 1, by omega⟩ : Fin (n + 1)) = Fin.succ k := Fin.ext rfl
        rw [e2]
        ring)

private theorem psiEquiv_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    psiEquiv n x k = (if h : k.val < n then x ⟨k.val + 1, by omega⟩ else 0) - x 0 := rfl

/-- The matrix of `Ψ` on `Fin (n+1) → ℝ`. -/
private def psiMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ if j = 0 then -1 else if i.val + 1 = j.val then 1 else 0

private theorem psiEquiv_toLin (n : ℕ) :
    (psiEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      Matrix.toLin' (psiMat n) := by
  apply LinearMap.ext
  intro x
  funext k
  show psiEquiv n x k = Matrix.toLin' (psiMat n) x k
  rw [psiEquiv_apply]
  rw [Matrix.toLin'_apply]
  by_cases hk : k.val < n
  · rw [dif_pos hk]
    simp only [Matrix.mulVec, dotProduct, psiMat]
    rw [← Finset.sum_subset (Finset.subset_univ ({0, ⟨k.val + 1, by omega⟩} : Finset (Fin (n + 1))))]
    · rw [Finset.sum_pair]
      · have hne : (⟨k.val + 1, by omega⟩ : Fin (n + 1)) ≠ 0 := by
          intro hcontra
          have h2 := congrArg Fin.val hcontra
          simp at h2
        simp only [hne, if_false, if_true]
        ring
      · intro hcontra
        have h2 := congrArg Fin.val hcontra
        simp at h2
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      push_neg at hj
      obtain ⟨hj0, hjk⟩ := hj
      have h1 : (if j = 0 then (-1 : ℝ) else if k.val + 1 = j.val then 1 else 0) = 0 := by
        rw [if_neg hj0, if_neg]
        intro hcontra
        apply hjk
        exact Fin.ext hcontra.symm
      rw [h1, zero_mul]
  · rw [dif_neg hk]
    have hklast : k = Fin.last n := Fin.ext (by rw [Fin.val_last]; have := k.isLt; omega)
    simp only [Matrix.mulVec, dotProduct, psiMat]
    rw [← Finset.sum_subset (Finset.subset_univ ({0} : Finset (Fin (n + 1))))]
    · simp
    · intro j _ hj
      simp only [Finset.mem_singleton] at hj
      have h1 : (if j = 0 then (-1 : ℝ) else if k.val + 1 = j.val then 1 else 0) = 0 := by
        rw [if_neg hj, if_neg]
        intro hcontra
        have hjlt := j.isLt
        have hklt := k.isLt
        omega
      rw [h1, zero_mul]

private theorem psiMat_submatrix_det_eq_zero (n : ℕ) {i : Fin (n + 1)} (hi : i ≠ Fin.last n) :
    (psiMat n |>.submatrix i.succAbove (0 : Fin (n + 1)).succAbove).det = 0 := by
  have hi' : i.val < n := by
    by_contra hcon
    push_neg at hcon
    apply hi
    apply Fin.ext
    rw [Fin.val_last]
    have h1 := i.isLt
    omega
  apply Matrix.det_eq_zero_of_column_eq_zero ⟨i.val, hi'⟩
  intro a
  have hne : (i.succAbove a).val + 1 ≠ i.val + 1 := by
    have h2 : (i.succAbove a).val ≠ i.val := fun h ↦ Fin.succAbove_ne i a (Fin.ext h)
    omega
  simp only [psiMat, Matrix.submatrix, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ,
    Fin.succ_ne_zero, hne, if_false]

private theorem psiMat_submatrix_last (n : ℕ) :
    (psiMat n).submatrix (Fin.last n).succAbove (0 : Fin (n + 1)).succAbove = 1 := by
  ext a b
  simp only [Matrix.submatrix, Matrix.of_apply, psiMat, Matrix.one_apply]
  rw [Fin.succAbove_zero, Fin.succAbove_last]
  have h2 : (Fin.succ b : Fin (n + 1)) ≠ 0 := Fin.succ_ne_zero b
  rw [if_neg h2]
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : a.val + 1 ≠ b.val + 1 := by
      intro h
      exact hab (Fin.ext (by omega))
    rw [if_neg hne, if_neg hab]

private theorem psiMat_det (n : ℕ) : (psiMat n).det = (-1 : ℝ) ^ (n + 1) := by
  rw [Matrix.det_succ_column (psiMat n) 0]
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [psiMat_submatrix_last, Matrix.det_one]
    simp [psiMat, pow_succ]
  · intro b _ hb
    rw [psiMat_submatrix_det_eq_zero n hb]
    simp
  · simp

private theorem psiEquiv_det (n : ℕ) :
    LinearMap.det (psiEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      (-1 : ℝ) ^ (n + 1) := by
  rw [psiEquiv_toLin]
  show LinearMap.det (Matrix.toLin (Pi.basisFun ℝ (Fin (n + 1))) (Pi.basisFun ℝ (Fin (n + 1))) (psiMat n)) = _
  rw [LinearMap.det_toLin, psiMat_det]

/-- The map `M = 1 - (1/(n+2)) J` on `Fin (n+1) → ℝ`. -/
private noncomputable def mMap (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun x k := x k - (∑ j, x j) / (n + 2)
  map_add' x y := by
    funext k
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

/-- The inverse of `M`: sends `y` to `y + (∑ y) • 1`. -/
private def mInvMap (n : ℕ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun y k := y k + ∑ j, y j
  map_add' x y := by
    funext k
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext k
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

private theorem mMap_sum (n : ℕ) (x : Fin (n + 1) → ℝ) :
    ∑ j, mMap n x j = (∑ j, x j) / (n + 2) := by
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have key : ∀ S : ℝ, S - ((n : ℝ) + 1) * (S / ((n : ℝ) + 2)) = S / ((n : ℝ) + 2) := by
    intro S
    rw [← mul_div_assoc, sub_eq_iff_eq_add, ← add_div, eq_div_iff h2]
    ring
  simp only [mMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact key _

private theorem mInvMap_sum (n : ℕ) (y : Fin (n + 1) → ℝ) :
    ∑ j, mInvMap n y j = (n + 2 : ℝ) * (∑ j, y j) := by
  simp only [mInvMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The linear equivalence `M` on `Fin (n+1) → ℝ`. -/
private noncomputable def mEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  LinearEquiv.ofLinear (mMap n) (mInvMap n)
    (by
      apply LinearMap.ext
      intro x
      funext k
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      show mMap n (mInvMap n x) k = x k
      have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
      simp only [mMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mInvMap_sum]
      simp only [mInvMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_div_cancel_left₀ _ h2]
      ring)
    (by
      apply LinearMap.ext
      intro y
      funext k
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      show mInvMap n (mMap n y) k = y k
      simp only [mInvMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mMap_sum]
      simp only [mMap, LinearMap.coe_mk, AddHom.coe_mk]
      ring)

private theorem mEquiv_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    mEquiv n x k = x k - (∑ j, x j) / (n + 2) := rfl

/-- The matrix `M = 1 - (1/(n+2)) J` on `Fin (n+1) → ℝ`. -/
private noncomputable def mMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  1 - Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ ((n + 2 : ℝ))⁻¹)

private theorem mEquiv_toLin (n : ℕ) :
    (mEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      Matrix.toLin' (mMat n) := by
  apply LinearMap.ext
  intro x
  funext k
  show mEquiv n x k = Matrix.toLin' (mMat n) x k
  rw [mEquiv_apply, Matrix.toLin'_apply]
  simp only [mMat, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, sub_mul]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin (n + 1), (if k = j then (1 : ℝ) else 0) * x j = x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [if_neg (Ne.symm hjk), zero_mul]
    · simp
  have h2 : ∀ j : Fin (n + 1), (1 : ℝ) * ((n + 2 : ℝ))⁻¹ * x j = ((n + 2 : ℝ))⁻¹ * x j := by
    intro j
    ring
  rw [h1, Finset.sum_congr rfl (fun j _ ↦ h2 j), ← Finset.mul_sum, div_eq_mul_inv,
    mul_comm (∑ j, x j) (((n + 2 : ℝ))⁻¹)]

private theorem mMat_det (n : ℕ) : (mMat n).det = ((n + 2 : ℝ))⁻¹ := by
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have key : (1 : ℝ) - ((n : ℝ) + 1) * ((n + 2 : ℝ))⁻¹ = ((n + 2 : ℝ))⁻¹ := by
    have h3 : ((n : ℝ) + 1) * ((n + 2 : ℝ))⁻¹ + ((n + 2 : ℝ))⁻¹ = 1 := by
      have hrw : ((n : ℝ) + 1) * ((n + 2 : ℝ))⁻¹ + ((n + 2 : ℝ))⁻¹ =
          ((n : ℝ) + 2) * ((n + 2 : ℝ))⁻¹ := by ring
      rw [hrw, mul_inv_cancel₀ h2]
    linarith [h3]
  rw [mMat, TauCeti.det_one_sub_vecMulVec]
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  push_cast
  exact key

private theorem mEquiv_det (n : ℕ) :
    LinearMap.det (mEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      ((n + 2 : ℝ))⁻¹ := by
  rw [mEquiv_toLin]
  show LinearMap.det (Matrix.toLin (Pi.basisFun ℝ (Fin (n + 1))) (Pi.basisFun ℝ (Fin (n + 1))) (mMat n)) = _
  rw [LinearMap.det_toLin, mMat_det]

/-- The composite linear equivalence `N = M ∘ Ψ` on `Fin (n+1) → ℝ`. -/
private noncomputable def nEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (psiEquiv n).trans (mEquiv n)

private theorem psiMap_sum (n : ℕ) (x : Fin (n + 1) → ℝ) :
    ∑ j, psiMap n x j = (∑ j, x j) - (n + 2 : ℝ) * x 0 := by
  have h2 : ∑ j : Fin (n + 1), (if h : j.val < n then x ⟨j.val + 1, by omega⟩ else 0) =
      (∑ j, x j) - x 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last n).val < n) := by simp
    rw [dif_neg hlast, add_zero, Fin.sum_univ_succ (fun i ↦ x i), add_sub_cancel_left]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [dif_pos (by rw [Fin.val_castSucc]; exact j.isLt)]
      congr 1
  have e1 : ∀ j : Fin (n + 1), psiMap n x j =
      (if h : j.val < n then x ⟨j.val + 1, by omega⟩ else 0) - x 0 := fun j ↦ rfl
  rw [Finset.sum_congr rfl (fun j _ ↦ e1 j), Finset.sum_sub_distrib, h2,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

private theorem nEquiv_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    nEquiv n x k =
      (if h : k.val < n then x ⟨k.val + 1, by omega⟩ else 0) - (∑ j, x j) / (n + 2) := by
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  show mEquiv n (psiEquiv n x) k = _
  rw [mEquiv_apply, psiEquiv_apply]
  have hsum : ∑ j, psiEquiv n x j = (∑ j, x j) - (n + 2 : ℝ) * x 0 := psiMap_sum n x
  rw [hsum, sub_div, mul_div_cancel_left₀ _ h2]
  ring

/-- The affine map `Φ' x = N x + (1/(n+2), …, 1/(n+2))` on `Fin (n+1) → ℝ`. -/
private noncomputable def phiAff (n : ℕ) : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ) :=
  ⟨fun x ↦ nEquiv n x + (fun _ ↦ ((n + 2 : ℝ))⁻¹),
    (nEquiv n).toLinearMap.continuous_of_finiteDimensional.add continuous_const⟩

private theorem phiAff_apply (n : ℕ) (x : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    phiAff n x k =
      (if h : k.val < n then x ⟨k.val + 1, by omega⟩ else 0) - (∑ j, x j) / (n + 2) +
        ((n + 2 : ℝ))⁻¹ := by
  show nEquiv n x k + ((n + 2 : ℝ))⁻¹ = _
  rw [nEquiv_apply]

private theorem relClass_congr (n : ℕ) {P : TopPair}
    {σ σ' : (TopCat.toSSet.obj P.fst) _⦋n + 1⦌}
    (h : σ = σ')
    (hσ : ∀ i, Set.range (P.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj P.fst).δ i σ)) ⊆
      Set.range P.map)
    (hσ' : ∀ i, Set.range (P.fst.toSSetObjEquiv _ ((TopCat.toSSet.obj P.fst).δ i σ')) ⊆
      Set.range P.map) :
    P.relClass (ModuleCat.of ℤ (ULift ℤ)) (n := n) σ hσ =
      P.relClass (ModuleCat.of ℤ (ULift ℤ)) (n := n) σ' hσ' := by
  subst h
  rfl

/-- The boundary pair of the standard simplex in dimension `n+1`. -/
private noncomputable def boundaryPair (n : ℕ) : TopPair :=
  TopPair.ofSubset (X := TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))
    {t | ∃ i, t.weights i = 0}

/-- The map of pairs induced by a map out of the standard simplex whose boundary avoids
`q`. -/
private noncomputable def translationPairMap (n : ℕ) {q : Fin (n + 1) → ℝ}
    (φ : C(Convexity.StdSimplex ℝ (Fin (n + 2)), Fin (n + 1) → ℝ))
    (hφ : Set.MapsTo φ {t | ∃ i, t.weights i = 0} {q}ᶜ) :
    boundaryPair n ⟶ TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ))) :=
  TopPair.ofHom (TopCat.ofHom φ)
    (TopCat.ofHom ⟨fun t ↦ ⟨φ t.1, hφ t.2⟩,
      Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) _⟩)
    (by ext t; rfl)

private theorem translationPairMap_fst (n : ℕ) {q : Fin (n + 1) → ℝ}
    (φ : C(Convexity.StdSimplex ℝ (Fin (n + 2)), Fin (n + 1) → ℝ))
    (hφ : Set.MapsTo φ {t | ∃ i, t.weights i = 0} {q}ᶜ) :
    TopPair.Hom.fst (translationPairMap n φ hφ) = TopCat.ofHom φ :=
  rfl

/-- Translating a simplex defines a homotopy of maps of pairs, as long as every intermediate
translate of its boundary avoids the point `q`. -/
private theorem exists_homotopy_translation (n : ℕ)
    {φ : C(Convexity.StdSimplex ℝ (Fin (n + 2)), Fin (n + 1) → ℝ)}
    {τ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)}
    {v q : Fin (n + 1) → ℝ} (hτdef : ∀ x, τ x = x + v)
    (h0 : Set.MapsTo φ {t | ∃ i, t.weights i = 0} {q}ᶜ)
    (h1 : Set.MapsTo (τ.comp φ) {t | ∃ i, t.weights i = 0} {q}ᶜ)
    (hH : ∀ (s : unitInterval) (t : Convexity.StdSimplex ℝ (Fin (n + 2))),
      (∃ i, t.weights i = 0) → φ t + (s : ℝ) • v ≠ q) :
    Nonempty (TopPair.Homotopy (translationPairMap n φ h0) (translationPairMap n (τ.comp φ) h1)) := by
  refine ⟨⟨⟨fun p ↦ φ p.2 + (p.1 : ℝ) • v, by fun_prop⟩, ?_, ?_⟩,
    ⟨⟨fun p ↦ ⟨φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin (n + 2)))) from p.2).1 +
        (p.1 : ℝ) • v,
      hH p.1 _ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin (n + 2)))) from p.2).2⟩,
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
    show φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin (n + 2)))) from t).1 +
        ((0 : unitInterval) : ℝ) • v =
      φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin (n + 2)))) from t).1
    simp
  · intro t
    apply Subtype.ext
    show φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin (n + 2)))) from t).1 +
        ((1 : unitInterval) : ℝ) • v =
      τ (φ (show ↥({t | ∃ i, t.weights i = 0} : Set (Convexity.StdSimplex ℝ (Fin (n + 2)))) from t).1)
    rw [hτdef]
    simp
  · ext ⟨t, s⟩
    rfl

/-- The identity simplex of the standard simplex in dimension `n+1`. -/
private noncomputable def idSimplex (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))) _⦋n + 1⦌ :=
  ((TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2)))).toSSetObjEquiv _).symm
    (ContinuousMap.id _)

/-- The image of the identity simplex under a map out of the standard simplex is the
simplex given by that map. -/
private theorem toSSet_map_idSimplex (n : ℕ)
    {f : C(Convexity.StdSimplex ℝ (Fin (n + 2)), Fin (n + 1) → ℝ)}
    {σf : (TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))) _⦋n + 1⦌}
    (hf : (TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _ σf = f) :
    (TopCat.toSSet.map (TopCat.ofHom f)).app _ (idSimplex n) = σf := by
  have hhom : ConcreteCategory.hom (TopCat.ofHom f) = f := rfl
  rw [idSimplex, TauCeti.TopCat.toSSet_map_app_toSSetObjEquiv_symm, hhom,
    ContinuousMap.comp_id, ← hf, Equiv.symm_apply_apply]

/-- If the faces of a singular simplex in `Fin (n+1) → ℝ` avoid `q`, then its boundary points
map into the complement of `q`. -/
private theorem mapsTo_of_faces_avoid (n : ℕ)
    {σ : (TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))) _⦋n + 1⦌}
    {q : Fin (n + 1) → ℝ}
    (hσ : ∀ i, Set.range ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).map) :
    Set.MapsTo ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _ σ)
      {t | ∃ i, t.weights i = 0} {q}ᶜ := by
  intro t ht
  obtain ⟨i, hi⟩ := ht
  obtain ⟨t', ht'⟩ := (Convexity.StdSimplex.mem_range_map_succAbove_iff i _).mpr hi
  have hmem : (TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _ σ t ∈
      Set.range ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _
        ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))).δ i σ)) := by
    refine ⟨t', ?_⟩
    rw [TopCat.toSSetObjEquiv_δ_apply, ← ht']
  have h2 := hσ i hmem
  obtain ⟨⟨y, hy⟩, rfl⟩ := h2
  exact hy

/-- The underlying continuous map of a translated simplex is the composite. -/
private theorem toSSetObjEquiv_map_app_translation (n : ℕ)
    {τ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)}
    {σ : (TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))) _⦋n + 1⦌} :
    (TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _
        ((TopCat.toSSet.map (TopCat.ofHom τ)).app _ σ) =
      τ.comp ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _ σ) := by
  rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
  rfl

/-- The faces of the identity simplex lie in the boundary pair. -/
private theorem idSimplex_faces (n : ℕ) :
    ∀ i, Set.range ((TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2)))).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).δ i (idSimplex n))) ⊆
      Set.range (boundaryPair n).map := by
  intro i y hy
  obtain ⟨z, rfl⟩ := hy
  have hval : (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2)))).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2))))).δ i (idSimplex n)) z =
      z.map i.succAbove := by
    rw [TopCat.toSSetObjEquiv_δ_apply]
    show (TopCat.of (Convexity.StdSimplex ℝ (Fin (n + 2)))).toSSetObjEquiv _
        (idSimplex n) (z.map i.succAbove) = z.map i.succAbove
    simp only [idSimplex, Equiv.apply_symm_apply, ContinuousMap.id_apply]
  rw [hval]
  refine ⟨⟨z.map i.succAbove, ⟨i, ?_⟩⟩, rfl⟩
  rw [Convexity.StdSimplex.weights_map]
  simp [Finsupp.mapDomain]

/-- Homotopic maps of pairs out of the boundary pair carry the identity simplex class to the
same homology class. -/
private theorem singularHomologyMap_idSimplex_eq_of_homotopy (n : ℕ) {q : Fin (n + 1) → ℝ}
    {F₀ F₁ : boundaryPair n ⟶ TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))}
    (H : TopPair.Homotopy F₀ F₁) :
    (TopPair.singularHomologyMap F₀ (ModuleCat.of ℤ (ULift ℤ)) (n + 1)).hom
        ((boundaryPair n).relClass (ModuleCat.of ℤ (ULift ℤ)) (n := n) (idSimplex n)
          (idSimplex_faces n) 1) =
      (TopPair.singularHomologyMap F₁ (ModuleCat.of ℤ (ULift ℤ)) (n + 1)).hom
        ((boundaryPair n).relClass (ModuleCat.of ℤ (ULift ℤ)) (n := n) (idSimplex n)
          (idSimplex_faces n) 1) := by
  rw [H.congr_singularHomologyMap]

/-- The singular homology map of a pair map out of the boundary pair carries the identity
simplex class to the class of the image simplex. -/
private theorem relClass_singularHomologyMap_idSimplex_apply (n : ℕ) {q : Fin (n + 1) → ℝ}
    {F : boundaryPair n ⟶ TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))} :
    (TopPair.singularHomologyMap F (ModuleCat.of ℤ (ULift ℤ)) (n + 1)).hom
        ((boundaryPair n).relClass (ModuleCat.of ℤ (ULift ℤ)) (n := n) (idSimplex n)
          (idSimplex_faces n) 1) =
      (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).relClass
        (ModuleCat.of ℤ (ULift ℤ)) (n := n)
          ((TopCat.toSSet.map (TopPair.Hom.fst F)).app _ (idSimplex n))
          (TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset (P := boundaryPair n) (idSimplex n) (idSimplex_faces n) F) 1 := by
  have e := TopPair.relClass_singularHomologyMap (P := boundaryPair n)
    (ModuleCat.of ℤ (ULift ℤ)) (idSimplex n) (idSimplex_faces n) F
  have h := ConcreteCategory.congr_hom e (1 : ULift ℤ)
  simp only [CategoryTheory.ConcreteCategory.comp_apply] at h
  simpa using h

/-- Two maps of pairs out of the boundary pair that are homotopic induce equal relative
classes on the identity simplex. -/
private theorem relClass_eq_of_homotopy (n : ℕ)
    {σ τσ : (TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))) _⦋n + 1⦌} {q : Fin (n + 1) → ℝ}
    {F₀ F₁ : boundaryPair n ⟶ TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))}
    (hσ : ∀ i, Set.range ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).map)
    (hτ : ∀ i, Set.range ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))).δ i τσ)) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).map)
    (hmap0 : (TopCat.toSSet.map (TopPair.Hom.fst F₀)).app _ (idSimplex n) = σ)
    (hmap1 : (TopCat.toSSet.map (TopPair.Hom.fst F₁)).app _ (idSimplex n) = τσ)
    (H : TopPair.Homotopy F₀ F₁) :
    (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).relClass
        (ModuleCat.of ℤ (ULift ℤ)) (n := n) σ hσ 1 =
      (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).relClass
        (ModuleCat.of ℤ (ULift ℤ)) (n := n) τσ hτ 1 := by
  classical
  have c0 := relClass_singularHomologyMap_idSimplex_apply n (F := F₀)
  have c1 := relClass_singularHomologyMap_idSimplex_apply n (F := F₁)
  have key := singularHomologyMap_idSimplex_eq_of_homotopy n H
  have hrel0 := relClass_congr n (P := TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ))))
    hmap0.symm hσ (TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset (P := boundaryPair n) (idSimplex n)
      (idSimplex_faces n) F₀)
  have hrel1 := relClass_congr n (P := TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ))))
    hmap1.symm hτ (TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset (P := boundaryPair n) (idSimplex n)
      (idSimplex_faces n) F₁)
  rw [← hrel0] at c0
  rw [← hrel1] at c1
  exact c0.symm.trans (key.trans c1)

/-- The relative class of a singular simplex in `Fin (n+1) → ℝ` is unchanged by translating the
simplex, as long as every intermediate translate of its faces avoids the point `q`. -/
private theorem relClass_translation_eq (n : ℕ)
    {σ : (TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))) _⦋n + 1⦌}
    {v q : Fin (n + 1) → ℝ} {τ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ)} (hτdef : ∀ x, τ x = x + v)
    (hσ : ∀ i, Set.range ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).map)
    (hτ : ∀ i, Set.range ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))).δ i
        ((TopCat.toSSet.map (TopCat.ofHom τ)).app _ σ))) ⊆
      Set.range (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).map)
    (hH : ∀ (s : unitInterval) (t : Convexity.StdSimplex ℝ (Fin (n + 2))),
      (∃ i, t.weights i = 0) →
      (TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _ σ t + (s : ℝ) • v ≠ q) :
    (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).relClass (ModuleCat.of ℤ (ULift ℤ)) (n := n)
        σ hσ 1 =
      (TopPair.ofSubset ({q}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).relClass (ModuleCat.of ℤ (ULift ℤ)) (n := n)
        ((TopCat.toSSet.map (TopCat.ofHom τ)).app _ σ) hτ 1 := by
  classical
  set σmap : C(Convexity.StdSimplex ℝ (Fin (n + 2)), Fin (n + 1) → ℝ) :=
    (TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _ σ with hσmap
  set τσ : (TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))) _⦋n + 1⦌ :=
    (TopCat.toSSet.map (TopCat.ofHom τ)).app _ σ with hτσ
  have hτσmap : (TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _ τσ = τ.comp σmap :=
    toSSetObjEquiv_map_app_translation n
  have hmapσ : Set.MapsTo σmap {t | ∃ i, t.weights i = 0} {q}ᶜ :=
    mapsTo_of_faces_avoid n hσ
  have hmapτ : Set.MapsTo (τ.comp σmap) {t | ∃ i, t.weights i = 0} {q}ᶜ := by
    rw [← hτσmap]
    exact mapsTo_of_faces_avoid n hτ
  obtain ⟨H⟩ := exists_homotopy_translation n hτdef hmapσ hmapτ hH
  refine relClass_eq_of_homotopy n hσ hτ ?_ ?_ H
  · rw [translationPairMap_fst]
    exact toSSet_map_idSimplex n hσmap.symm
  · rw [translationPairMap_fst]
    exact toSSet_map_idSimplex n hτσmap

/-- The standard basis orientation of `Fin (n+1) → ℝ` agrees with the Euclidean basis
orientation. -/
private theorem piBasisFun_orientation_map_eq (n : ℕ) :
    Orientation.map (Fin (n + 1)) (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation =
      (Pi.basisFun ℝ (Fin (n + 1))).orientation := by
  rw [← Module.Basis.orientation_map]
  congr 1

/-- The local orientation selected by the identity chart at a point of Euclidean space
agrees with the homological orientation of the Euclidean orientation there. -/
private theorem chartLocalOrientation_euclideanSpace_eq (n : ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ((OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (n + 1)))).localOrientationOfOrientedChart
        (x := x) (by simp) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation
        finrank_euclideanSpace_fin).val =
      ((TauCeti.Manifold.Orientation.euclideanSpace (n + 1)).toHomologicalOrientation
        finrank_euclideanSpace_fin x).val := by
  have h1 := TauCeti.Manifold.Orientation.toHomologicalOrientation_apply_eq_localOrientationOfOrientedChart
    finrank_euclideanSpace_fin (TauCeti.Manifold.Orientation.euclideanSpace (n + 1))
    finrank_euclideanSpace_fin
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (n + 1)))) (by simp)
    (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (by simpa using hasFDerivAt_id (𝕜 := ℝ) x)
    (by
      have hrefl : ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1)))) :
          EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
          LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))) := rfl
      rw [hrefl, Orientation.map_refl])
  have hωeq : (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation =
      (TauCeti.Manifold.Orientation.euclideanSpace (n + 1)).orientationAt x :=
    (TauCeti.Manifold.Orientation.orientationAt_euclideanSpace (n + 1) x).symm
  rw [h1, hωeq]
  rfl

/-- The underlying continuous map of the standard affine simplex. -/
private theorem standardSingularSimplex_map_apply (n : ℕ)
    (t : Convexity.StdSimplex ℝ (Fin (n + 2))) (j : Fin (n + 1)) :
    ((AlgebraicTopology.Singular.puncturedPair ℝ (n + 1)).fst.toSSetObjEquiv _
        (AlgebraicTopology.Singular.standardSingularSimplex (n + 1))) t j =
      t.weights (Fin.castSucc j) - t.weights (Fin.last (n + 1)) := by
  simp only [AlgebraicTopology.Singular.standardSingularSimplex, Equiv.apply_symm_apply]
  rfl

private theorem standardAffineSimplex_sum (n : ℕ) (t : Convexity.StdSimplex ℝ (Fin (n + 2))) :
    ∑ j, ((AlgebraicTopology.Singular.puncturedPair ℝ (n + 1)).fst.toSSetObjEquiv _
        (AlgebraicTopology.Singular.standardSingularSimplex (n + 1))) t j =
      1 - (n + 2 : ℝ) * t.weights (Fin.last (n + 1)) := by
  have htot := Fin.sum_univ_castSucc (fun i ↦ t.weights i)
  rw [t.total_of_fintype] at htot
  rw [Finset.sum_congr rfl (g := fun j ↦ t.weights (Fin.castSucc j) - t.weights (Fin.last (n + 1)))
    (fun j _ ↦ standardSingularSimplex_map_apply n t j)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
  have hcast : ∑ j, t.weights (Fin.castSucc j) = 1 - t.weights (Fin.last (n + 1)) := by
    linarith [htot]
  rw [hcast]
  push_cast
  ring

/-- `(-1)^k • ((-1)^k • x) = x` for integral homology classes. -/
private theorem negOnePow_zsmul_self (k : ℕ) {G : Type*} [AddCommGroup G] (x : G) :
    ((-1 : ℤ) ^ k) • (((-1 : ℤ) ^ k) • x) = x := by
  rw [smul_smul, ← pow_add]
  have h : ((-1 : ℤ) ^ (k + k)) = 1 := by
    rw [← two_mul, pow_mul]
    simp
  rw [h, one_zsmul]

/-- The relative class of the standard affine simplex at the origin is
`(-1)^(n(n+1)/2)` times the local orientation selected by the standard basis. -/
private theorem relClass_standardSingularSimplex_zero (n : ℕ) :
    (AlgebraicTopology.Singular.puncturedPair ℝ (n + 1)).relClass (ModuleCat.of ℤ (ULift ℤ))
        (n := n) (AlgebraicTopology.Singular.standardSingularSimplex (n + 1))
        (HodgeAtoms.standardSingularSimplex_faces_avoid_origin n) 1 =
      ((-1 : ℤ) ^ (n * (n + 1) / 2)) •
        ((Pi.basisFun ℝ (Fin (n + 1))).orientation.localOrientation
          (Module.finrank_fin_fun ℝ)).val := by
  have h := HodgeAtoms.realModelNormalizationTauCetiPi n
  calc (AlgebraicTopology.Singular.puncturedPair ℝ (n + 1)).relClass (ModuleCat.of ℤ (ULift ℤ))
          (n := n) (AlgebraicTopology.Singular.standardSingularSimplex (n + 1))
          (HodgeAtoms.standardSingularSimplex_faces_avoid_origin n) 1
      = ((-1 : ℤ) ^ (n * (n + 1) / 2)) • (((-1 : ℤ) ^ (n * (n + 1) / 2)) •
          (((AlgebraicTopology.Singular.puncturedPair ℝ (n + 1)).relClass (ModuleCat.of ℤ (ULift ℤ))
            (n := n) (AlgebraicTopology.Singular.standardSingularSimplex (n + 1))
            (HodgeAtoms.standardSingularSimplex_faces_avoid_origin n)).hom (ULift.up 1))) :=
        (negOnePow_zsmul_self _ _).symm
    _ = ((-1 : ℤ) ^ (n * (n + 1) / 2)) •
          ((Pi.basisFun ℝ (Fin (n + 1))).orientation.localOrientation
            (Module.finrank_fin_fun ℝ)).val := by
        rw [← h]

section
open TauCeti Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

/-- Transport a relative simplex class through a linear equivalence, tracking a sign. -/
private theorem transportSimplex (n : ℕ) {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] G) (o : Orientation ℝ E (Fin (n + 1))) (hE : finrank ℝ E = n + 1)
    (hG : finrank ℝ G = n + 1)
    (σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n + 1⦌)
    (τ : (TopCat.toSSet.obj (TopCat.of G)) _⦋n + 1⦌)
    (hσ : ∀ i, Set.range ((TopCat.of E).toSSetObjEquiv _ ((TopCat.toSSet.obj _).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).map)
    (hτ : ∀ i, Set.range ((TopCat.of G).toSSetObjEquiv _ ((TopCat.toSSet.obj _).δ i τ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).map)
    (he : ∀ t, e ((TopCat.of E).toSSetObjEquiv _ σ t) = (TopCat.of G).toSSetObjEquiv _ τ t)
    (s : ℤ)
    (hs : (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))).relClass (ModuleCat.of ℤ (ULift ℤ))
      (n := n) σ hσ 1 = s • (o.localOrientation hE).val) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of G))).relClass (ModuleCat.of ℤ (ULift ℤ))
      (n := n) τ hτ 1 = s • ((o.map _ e.toLinearEquiv).localOrientation hG).val := by
  have hm : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.ofClass (e : E →L[ℝ] G)))).app
      _ σ = τ := by
    apply ((TopCat.of G).toSSetObjEquiv _).injective
    rw [TopCat.toSSetObjEquiv_toSSet_map_app]
    exact ContinuousMap.ext he
  rw [Orientation.localOrientation_map e o hE hG, LocalOrientation.coe_map,
    ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap,
    ← map_zsmul, ← hs]
  exact (TopPair.relClass_localHomologyMap_apply (ModuleCat.of ℤ (ULift ℤ))
    (ContinuousMap.ofClass (e : E →L[ℝ] G)) (n := n) (S := {0}) (T := {0}) (τ := τ)
    (fun _ h ↦ e.map_eq_zero_iff.mp h) σ hσ hτ hm 1).symm

/-- In the coordinates of `fullSimplex` the transformed standard simplex is centered at 0. -/
private theorem centeredSimplex_apply (n : ℕ) (t : Convexity.StdSimplex ℝ (Fin (n + 2)))
    (k : Fin (n + 1)) :
    nEquiv n (((puncturedPair ℝ (n + 1)).fst.toSSetObjEquiv _
      (standardSingularSimplex (n + 1))) t) k =
      t.weights k.succ - ((n + 2 : ℝ))⁻¹ := by
  let x := ((puncturedPair ℝ (n + 1)).fst.toSSetObjEquiv _ (standardSingularSimplex (n + 1))) t
  have hsumx : (∑ j, x j) / (n + 2 : ℝ) =
      ((n + 2 : ℝ))⁻¹ - t.weights (Fin.last (n + 1)) := by
    have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
    have h := standardAffineSimplex_sum n t
    dsimp only [x]
    rw [h, sub_div, mul_div_cancel_left₀ _ h2, one_div]
  have h : nEquiv n x k + ((n + 2 : ℝ))⁻¹ = _ := phiAff_apply n x k
  dsimp only [x] at h
  rw [hsumx] at h
  split at h
  next hk =>
    rw [standardSingularSimplex_map_apply] at h
    have e : Fin.castSucc (⟨k.val + 1, by omega⟩ : Fin (n + 1)) = k.succ := Fin.ext rfl
    rw [e] at h
    linarith
  next hk =>
    have e : k.succ = Fin.last (n + 1) := Fin.ext (by simp; omega)
    rw [e]
    linarith

/-- Intermediate translates of the centered simplex avoid any interior point. -/
private theorem centeredSimplex_avoid (n : ℕ) {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ interior (fullSimplex (n + 1)))
    (s : unitInterval) (t : Convexity.StdSimplex ℝ (Fin (n + 2))) (ht : ∃ i, t.weights i = 0) :
    (fun k : Fin (n + 1) ↦ t.weights k.succ - ((n + 2 : ℝ))⁻¹) +
      (s : ℝ) • (fun k ↦ ((n + 2 : ℝ))⁻¹ - p k) ≠ 0 := by
  intro he
  let b : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun _ ↦ ((n + 2 : ℝ))⁻¹)
  have hb : b ∈ interior (fullSimplex (n + 1)) := by
    rw [mem_interior_fullSimplex_iff]
    constructor
    · intro k
      simp only [b]
      positivity
    · simp only [b, EuclideanSpace.norm_eq]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      rw [mul_inv_lt_iff₀ h1]
      push_cast
      linarith
  have hi := (convex_fullSimplex (n + 1)).interior hb hp
    (sub_nonneg.mpr s.prop.2) s.prop.1 (sub_add_cancel 1 (s : ℝ))
  have hbapply : ∀ k : Fin (n + 1), b k = ((n + 2 : ℝ))⁻¹ := fun k ↦ rfl
  have hpt : ((fullSimplexEquivStdSimplex (n + 1)).symm t).val =
      (1 - (s : ℝ)) • b + (s : ℝ) • p := by
    ext k
    rw [fullSimplexEquivStdSimplex_symm_apply]
    have h := congrFun he k
    change t.weights k.succ = (1 - (s : ℝ)) * ((n + 2 : ℝ))⁻¹ + (s : ℝ) * p k
    change t.weights k.succ - ((n + 2 : ℝ))⁻¹ + (s : ℝ) * (((n + 2 : ℝ))⁻¹ - p k) = 0 at h
    linarith [h]
  rw [← hpt] at hi
  obtain ⟨i, hi0⟩ := ht
  obtain ⟨u, rfl⟩ := (Convexity.StdSimplex.mem_range_map_succAbove_iff i _).mpr hi0
  exact fullSimplex_face_notMem_interior n u hi

/-- The total sign exponent `(n+1)(n+2)/2` splits as `n(n+1)/2 + (n+1)`. -/
private theorem negOnePow_sign_eq (n : ℕ) :
    (-1 : ℤ) ^ ((n + 1) * (n + 2) / 2) =
      ((-1 : ℤ) ^ (n * (n + 1) / 2)) * ((-1 : ℤ) ^ (n + 1)) := by
  rw [← pow_add]
  congr 1
  have h1 : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self n
  omega

private theorem nEquiv_det (n : ℕ) :
    LinearMap.det (nEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      ((n + 2 : ℝ))⁻¹ * (-1 : ℝ) ^ (n + 1) := by
  have hdet : LinearMap.det (nEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      LinearMap.det (mEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) *
        LinearMap.det (psiEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) := by
    rw [show (nEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      (mEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)).comp
        (psiEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) from rfl]
    exact LinearMap.det_comp _ _
  rw [hdet, mEquiv_det, psiEquiv_det]

/-- In `Fin (n+1) → ℝ` coordinates, the relClass of a simplex centered at an interior
point, translated to avoid the origin, is the signed local orientation. -/
private theorem piSimplex_local (n : ℕ) {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ interior (fullSimplex (n + 1)))
    (τ : (TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))) _⦋n + 1⦌)
    (hτ : ∀ i, Set.range ((TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _
      ((TopCat.toSSet.obj _).δ i τ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).map)
    (ht : ∀ t k, (TopCat.of (Fin (n + 1) → ℝ)).toSSetObjEquiv _ τ t k =
      t.weights k.succ - p k) :
    (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (Fin (n + 1) → ℝ)))).relClass
      (ModuleCat.of ℤ (ULift ℤ)) (n := n) τ hτ 1 =
      ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) •
        ((Pi.basisFun ℝ (Fin (n + 1))).orientation.localOrientation (Module.finrank_fin_fun ℝ)).val := by
  let X := TopCat.of (Fin (n + 1) → ℝ)
  let σ : (TopCat.toSSet.obj X) _⦋n + 1⦌ := (X.toSSetObjEquiv _).symm
    ⟨fun t k ↦ t.weights k.succ - ((n + 2 : ℝ))⁻¹, by
      have h := (fullSimplexEquivStdSimplex (n + 1)).symm.continuous
      apply continuous_pi
      intro k
      simp_rw [← fullSimplexEquivStdSimplex_symm_apply]
      fun_prop⟩
  have hσt (t) : X.toSSetObjEquiv _ σ t = fun k ↦ t.weights k.succ - ((n + 2 : ℝ))⁻¹ := by
    simp [σ]
  let v : Fin (n + 1) → ℝ := fun k ↦ ((n + 2 : ℝ))⁻¹ - p k
  let f : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ) := ⟨fun x ↦ x + v, by fun_prop⟩
  have hH (s : unitInterval) (t : Convexity.StdSimplex ℝ (Fin (n + 2))) (h : ∃ i, t.weights i = 0) :
      X.toSSetObjEquiv _ σ t + (s : ℝ) • v ≠ 0 := by
    rw [hσt]; exact centeredSimplex_avoid n hp s t h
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
    rw [toSSetObjEquiv_map_app_translation n]
    refine ContinuousMap.ext fun t ↦ funext fun k ↦ ?_
    rw [ContinuousMap.comp_apply, hσt, ht]
    show t.weights k.succ - ((n + 2 : ℝ))⁻¹ + (((n + 2 : ℝ))⁻¹ - p k) = _
    ring
  have hτ' : ∀ i, Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i
      ((TopCat.toSSet.map (TopCat.ofHom f)).app _ σ))) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set X)).map := by rw [he]; exact hτ
  have hmove := relClass_translation_eq n (τ := f) (v := v) (fun _ ↦ rfl) hσ hτ' hH
  have hcon := relClass_congr n (P := TopPair.ofSubset ({0}ᶜ : Set X)) he hτ' hτ
  rw [hcon] at hmove
  refine hmove.symm.trans ?_
  have hmap := transportSimplex n (nEquiv n).toContinuousLinearEquiv (Pi.basisFun ℝ (Fin (n + 1))).orientation
    (Module.finrank_fin_fun ℝ) (Module.finrank_fin_fun ℝ) (AlgebraicTopology.Singular.standardSingularSimplex (n + 1)) σ
    (HodgeAtoms.standardSingularSimplex_faces_avoid_origin n) hσ
    (fun t ↦ by rw [hσt]; exact funext (centeredSimplex_apply n t)) ((-1 : ℤ) ^ (n * (n + 1) / 2)) (relClass_standardSingularSimplex_zero n)
  have heq : (nEquiv n).toContinuousLinearEquiv.toLinearEquiv = nEquiv n := rfl
  rw [heq] at hmap
  rcases Nat.even_or_odd n with hn | hn
  · -- even `n`: the determinant is negative, the map negates the orientation
    have hdetneg : LinearMap.det (nEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) < 0 := by
      rw [nEquiv_det, hn.add_one.neg_one_pow]
      have hpos : (0 : ℝ) < ((n + 2 : ℝ))⁻¹ := by positivity
      linarith
    have hor := (Orientation.map_eq_neg_iff_det_neg (Pi.basisFun ℝ (Fin (n + 1))).orientation
      (nEquiv n) (by simp)).mpr hdetneg
    rw [hor, Orientation.localOrientation_neg] at hmap
    have hvalneg : (-((Pi.basisFun ℝ (Fin (n + 1))).orientation.localOrientation (Module.finrank_fin_fun ℝ))).val =
        -(((Pi.basisFun ℝ (Fin (n + 1))).orientation.localOrientation (Module.finrank_fin_fun ℝ)).val) := rfl
    rw [hvalneg] at hmap
    rw [negOnePow_sign_eq, hn.add_one.neg_one_pow]
    rw [hmap]
    simp [smul_smul, neg_smul, smul_neg]
  · -- odd `n`: the determinant is positive, the map preserves the orientation
    have hdetpos : 0 < LinearMap.det (nEquiv n : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) := by
      rw [nEquiv_det, hn.add_one.neg_one_pow]
      positivity
    have hor := (Orientation.map_eq_iff_det_pos (Pi.basisFun ℝ (Fin (n + 1))).orientation
      (nEquiv n) (by simp)).mpr hdetpos
    rw [hor] at hmap
    rw [negOnePow_sign_eq, hn.add_one.neg_one_pow, mul_one]
    exact hmap

/-- The relClass of the standard simplex in Euclidean space, read at an interior point,
is the signed local orientation of the Euclidean orientation there. -/
private theorem euclideanSimplex_local (n : ℕ) {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ interior (fullSimplex (n + 1)))
    (σ : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))) _⦋n + 1⦌)
    (hs : ∀ t k, (TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))).toSSetObjEquiv _ σ t k =
      t.weights k.succ)
    (hσ : ∀ i, Set.range ((TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))).toSSetObjEquiv _
      ((TopCat.toSSet.obj _).δ i σ)) ⊆
      Set.range (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))))).map) :
    (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))))).relClass
      (ModuleCat.of ℤ (ULift ℤ)) (n := n) σ hσ 1 =
      ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) •
        ((TauCeti.Manifold.Orientation.euclideanSpace (n + 1)).toHomologicalOrientation
          finrank_euclideanSpace_fin p).val := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let X := TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))
  let f : C(E, E) := ⟨fun y ↦ p + (y - 0), by fun_prop⟩
  have hf : f ⁻¹' {p} ⊆ {0} := by simp [f]
  let u : C(Convexity.StdSimplex ℝ (Fin (n + 2)), E) :=
    ⟨fun t ↦ X.toSSetObjEquiv _ σ t - p, by fun_prop⟩
  let τ : (TopCat.toSSet.obj X) _⦋n + 1⦌ := (X.toSSetObjEquiv _).symm u
  have hu (t) : X.toSSetObjEquiv _ τ t = X.toSSetObjEquiv _ σ t - p := by simp [τ, u]
  have hmap : (TopCat.toSSet.map (TopCat.ofHom f)).app _ τ = σ := by
    apply (X.toSSetObjEquiv _).injective
    rw [TopCat.toSSetObjEquiv_toSSet_map_app]
    refine ContinuousMap.ext fun t ↦ ?_
    change p + (X.toSSetObjEquiv _ τ t - 0) = _
    rw [hu, sub_zero, add_sub_cancel]
  have hτ : ∀ i, Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i τ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set X)).map := by
    apply TopPair.range_toSSetObjEquiv_δ_subset_of_toSSet_map_app (n := n) f
      (T := {p}) (by simp [f])
    rw [hmap]; exact hσ
  let e := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let j := ContinuousMap.ofClass (e : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
  let Y := TopCat.of (Fin (n + 1) → ℝ)
  let ρ : (TopCat.toSSet.obj Y) _⦋n + 1⦌ := (Y.toSSetObjEquiv _).symm
    ((ContinuousMap.ofClass (e.symm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ))).comp u)
  have hρt (t) : Y.toSSetObjEquiv _ ρ t = e.symm (X.toSSetObjEquiv _ τ t) := by
    simp only [ρ, Equiv.apply_symm_apply, τ, ContinuousMap.comp_apply]
    rfl
  have hj (t) : e (Y.toSSetObjEquiv _ ρ t) = X.toSSetObjEquiv _ τ t := by
    rw [hρt, e.apply_symm_apply]
  have hρ : ∀ i, Set.range (Y.toSSetObjEquiv _ ((TopCat.toSSet.obj Y).δ i ρ)) ⊆
      Set.range (TopPair.ofSubset ({0}ᶜ : Set Y)).map := by
    apply TopPair.range_toSSetObjEquiv_δ_subset_of_toSSet_map_app (n := n) j
      (T := {0}) (singleton_subset_iff.mpr (map_zero e))
    have he : (TopCat.toSSet.map (TopCat.ofHom j)).app _ ρ = τ := by
      apply (X.toSSetObjEquiv _).injective
      rw [TopCat.toSSetObjEquiv_toSSet_map_app]
      exact ContinuousMap.ext hj
    rw [he]; exact hτ
  have ht (t : Convexity.StdSimplex ℝ (Fin (n + 2))) (k : Fin (n + 1)) : Y.toSSetObjEquiv _ ρ t k = t.weights k.succ - p k := by
    rw [hρt, hu]
    exact congrArg (· - p k) (hs t k)
  have hc := transportSimplex n e (Pi.basisFun ℝ (Fin (n + 1))).orientation
    (Module.finrank_fin_fun ℝ) finrank_euclideanSpace_fin ρ τ hρ hτ hj ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) (piSimplex_local n hp ρ hρ ht)
  have hor : Orientation.map (Fin (n + 1)) e.toLinearEquiv (Pi.basisFun ℝ (Fin (n + 1))).orientation =
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.orientation := by
    rw [← piBasisFun_orientation_map_eq n]
    exact (Orientation.map (Fin (n + 1)) (EuclideanSpace.equiv (Fin (n + 1)) ℝ).toLinearEquiv).symm_apply_apply _
  rw [hor, Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl] at hc
  rw [← chartLocalOrientation_euclideanSpace_eq n p,
    ← TopPair.relClass_localHomologyMap_apply _ f hf τ hτ hσ hmap, hc, map_zsmul,
    localHomologyMap_translate_localOrientationOfOrientedChart_refl
      (p := (0 : EuclideanSpace ℝ (Fin (n + 1)))) (c := p) (by simp) (by simp) hf]

section
open TauCeti Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {C : Type} [TopologicalSpace C] [ChartedSpace E' C] [IsManifold 𝓘(ℝ, E') ∞ C]
  [T2Space C] [CompactSpace C]

omit [CompactSpace C] in
/-- The relative class of a smooth simplex from an orientation-preserving parametrization
is the signed fundamental class along any compact subset of the parametrized interior. -/
private theorem relativeClass (n : ℕ)
    (σ : SmoothSimplex 𝓘(ℝ, E') C (n + 1)) {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : fullSimplex (n + 1) ⊆ U) {g : EuclideanSpace ℝ (Fin (n + 1)) → C}
    (hgσ : ∀ x : fullSimplex (n + 1), g x = σ.toContinuousMap x)
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin (n + 1)))))
    (hE' : finrank ℝ E' = n + 1)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E') C (Fin (n + 1)))
    (ho : ∀ x ∈ U, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      (TauCeti.Manifold.Orientation.euclideanSpace (n + 1)) o g x)
    {K : Set C} (hK : IsCompact K) (hKg : K ⊆ g '' interior (fullSimplex (n + 1))) :
    (TopPair.ofSubset (Kᶜ : Set (TopCat.of C))).relClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := n)
        σ.val (range_toSSetObjEquiv_δ_subset_compl n σ hU hgσ hg hKg) 1 =
      ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) •
        (o.toHomologicalOrientation hE').fundamentalClassOn hE' hK := by
  have hlocal : ∀ x (hx : x ∈ K),
      localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ))
        (singleton_subset_iff.2 hx) (n + 1)
        (((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) •
          (TopPair.ofSubset (Kᶜ : Set (TopCat.of C))).relClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (n := n)
            σ.val (range_toSSetObjEquiv_δ_subset_compl n σ hU hgσ hg hKg) 1) =
        ((o.toHomologicalOrientation hE') x).val := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hKg hx
    set R := ModuleCat.of ℤ (ULift.{0} ℤ)
    have hE8 : finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 := finrank_euclideanSpace_fin
    let p' : U := ⟨p, hU (interior_subset hp)⟩
    let f : C(U, C) := ⟨g ∘ (↑), hg.continuous⟩
    let ι : C(U, EuclideanSpace ℝ (Fin (n + 1))) := ⟨(↑), continuous_subtypeVal⟩
    let σU : (TopCat.toSSet.obj (TopCat.of U)) _⦋n + 1⦌ :=
      ((TopCat.of U).toSSetObjEquiv _).symm
        ⟨fun y ↦ ⟨((fullSimplexEquivStdSimplex (n + 1)).symm y : EuclideanSpace ℝ (Fin (n + 1))),
          hU (Subtype.prop _)⟩, by fun_prop⟩
    have hmapσ : (TopCat.toSSet.map (TopCat.ofHom f)).app _ σU = σ.val := by
      refine ((TopCat.of C).toSSetObjEquiv _).injective (ContinuousMap.ext fun y ↦ ?_)
      rw [TopCat.toSSetObjEquiv_toSSet_map_app]
      have h := hgσ ((fullSimplexEquivStdSimplex (n + 1)).symm y)
      rw [SmoothSimplex.toContinuousMap_apply, Homeomorph.apply_symm_apply] at h
      exact h
    let std := (TopCat.toSSet.map (TopCat.ofHom ι)).app _ σU
    have ht (t) : (TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))).toSSetObjEquiv _ std t =
        ((fullSimplexEquivStdSimplex (n + 1)).symm t).val := rfl
    have hstd : ∀ i, Set.range ((TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))).toSSetObjEquiv _
        ((TopCat.toSSet.obj _).δ i std)) ⊆ Set.range
        (TopPair.ofSubset ({p}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))))).map := by
      rintro i _ ⟨z, rfl⟩
      refine ⟨⟨_, ?_⟩, rfl⟩
      change (TopCat.of (EuclideanSpace ℝ (Fin (n + 1)))).toSSetObjEquiv _
        ((TopCat.toSSet.obj _).δ i std) z ≠ p
      rw [TopCat.toSSetObjEquiv_δ_apply, ht]
      intro he
      exact fullSimplex_face_notMem_interior n z (he.symm ▸ hp)
    have hf : f ⁻¹' {f p'} ⊆ {p'} := fun _ hz ↦ hg.injective hz
    have hι : ι ⁻¹' {ι p'} ⊆ {p'} := fun _ hz ↦ Subtype.ext hz
    have hσU := TopPair.range_toSSetObjEquiv_δ_subset_of_toSSet_map_app ι (S := {p'}) (T := {p})
      (fun _ hz ↦ congrArg Subtype.val hz) σU hstd
    let oU := (TauCeti.Manifold.Orientation.euclideanSpace (n + 1)).restrict U
    have hclass : (TopPair.ofSubset ({p'}ᶜ : Set (TopCat.of U))).relClass R (n := n)
        σU hσU 1 = ((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) • (oU.toHomologicalOrientation hE8 p').val := by
      have hpU : p ∈ Set.range ι := by simpa [ι] using hU (interior_subset hp)
      have hinj := U.isOpenEmbedding'.injective_localHomologyMap R (j := ι) (A := {p'}) (T := {p})
        (by ext z; simp [p', ι, Subtype.ext_iff]) isClosed_singleton (singleton_subset_iff.2 hpU) (n + 1)
      have hU' := (TauCeti.Manifold.Orientation.euclideanSpace (n + 1)).isOrientationPreservingAt_restrict U p'
      apply hinj
      rw [map_zsmul,
        TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation hE8 hE8 ι hι hU',
        TopPair.relClass_localHomologyMap_apply R ι hι _ hσU hstd
          (τ := std) rfl,
        euclideanSimplex_local n hp std (fun t k ↦ fullSimplexEquivStdSimplex_symm_apply t k) hstd]
      rfl
    have hmap := TopPair.relClass_localHomologyMap_apply R f (T := {g p}) hf σU hσU
      (τ := σ.val) (fun i ↦ (range_toSSetObjEquiv_δ_subset_compl n σ hU hgσ hg hKg i).trans
        (TopPair.range_map_ofSubset_compl_subset (singleton_subset_iff.2 hx)))
      hmapσ
    have hfo : TauCeti.Manifold.Orientation.IsOrientationPreservingAt oU o f p' :=
      (ho p p'.prop).comp (f := Subtype.val)
        ((TauCeti.Manifold.Orientation.euclideanSpace (n + 1)).isOrientationPreservingAt_restrict U p')
    rw [map_zsmul, ← ConcreteCategory.comp_apply, TopPair.relClass_localHomologyRestriction,
      ← hmap, hclass, map_zsmul,
      TauCeti.Manifold.Orientation.localHomologyMap_toHomologicalOrientation hE8 hE' f hf hfo]
    exact negOnePow_zsmul_self _ _
  have hfund := (o.toHomologicalOrientation hE').eq_fundamentalClassOn hE' hK hlocal
  rw [← hfund, negOnePow_zsmul_self]

open TauCeti.Manifold.Orientation

/-- Integration over a cycle representing the fundamental class, locally, in dimension
`n+1`: a form supported in one positively parametrized simplex integrates to the signed
manifold integral. -/
private theorem localIntegral (n : ℕ) (hE' : finrank ℝ E' = n + 1)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E') C (Fin (n + 1)))
    (z : ((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).cycles (n + 1))
    (hz : (smoothSingularHomologyIso 𝓘(ℝ, E') C (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)).hom.hom
      ((((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (n + 1)).hom z) =
      (o.toHomologicalOrientation hE').fundamentalClass hE')
    {U : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {g : EuclideanSpace ℝ (Fin (n + 1)) → C}
    (hU : fullSimplex (n + 1) ⊆ U) (hgs : ContMDiffOn (𝓡 (n + 1)) 𝓘(ℝ, E') ∞ g U)
    (hg : IsOpenEmbedding (g ∘ ((↑) : U → EuclideanSpace ℝ (Fin (n + 1)))))
    (ho : ∀ y ∈ U, IsOrientationPreservingAt (euclideanSpace (n + 1)) o g y)
    {ψ : RoughForm 𝓘(ℝ, E') C ℝ (n + 1)} (hψ : IsSmoothForm 𝓘(ℝ, E') 1 ψ)
    (hsupp : _root_.tsupport (α := E' [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ ⊆ g '' interior (fullSimplex (n + 1))) :
    (integrationCochain (R := ℤ) ψ).hom
      (((((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.hom).app
        (smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet)).f (n + 1)).hom
        ((((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
          (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles (n + 1)).hom z)) =
      ((-1 : ℝ) ^ ((n + 1) * (n + 2) / 2)) * integralTopForm o ψ := by
  set κ := ((SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).map uliftIntIso.hom).app
    (smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet)
  let σ : SmoothSimplex 𝓘(ℝ, E') C (n + 1) := SmoothSimplex.ofContMDiffOn hgs (U.isOpen.mem_nhdsSet.2 hU)
  have hgσ (y : fullSimplex (n + 1)) : g y = σ.toContinuousMap y := by simp [σ]
  have hK : IsCompact (_root_.tsupport (α := E' [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ) :=
    (isClosed_tsupport _).isCompact
  let W : Opens C := ⟨(_root_.tsupport (α := E' [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ)ᶜ, hK.isClosed.isOpen_compl⟩
  have hσ := range_toSSetObjEquiv_δ_subset_compl n σ hU hgσ hg hsupp
  obtain ⟨b, c, hbc⟩ := exists_smoothSingular_sub_eq_d_add_of_relClass (n := n) W z σ
    (((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) • 1) hσ (by
      rw [hz]
      refine ((o.toHomologicalOrientation hE').singularHomologyπ_fundamentalClass hE' hK).trans ?_
      rw [map_zsmul, relativeClass n σ hU hgσ hg hE' o ho hK hsupp, negOnePow_zsmul_self])
  have hd : (integrationCochain (R := ℤ) ψ).hom ((κ.f (n + 1)).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).d (n + 2) (n + 1) b)) = 0 := by
    have hle : finrank ℝ E' ≤ n + 1 := hE'.le
    simpa using ConcreteCategory.congr_hom (HomologicalComplex.d_comp_f_comp_eq_zero κ
      (d_comp_integrationCochain_eq_zero (p := n + 1) hψ (mextDeriv_eq_zero_of_finrank_le hle ψ)))
      b
  have hc : (integrationCochain (R := ℤ) ψ).hom ((κ.f (n + 1)).hom ((SSet.chainComplexMap
      (smoothSingularSubcomplexMap (Subtype.val : W → C) (contMDiff_subtypeVal (I := 𝓘(ℝ, E'))))
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f (n + 1) c)) = 0 := by
    have h0 : mpullback 𝓘(ℝ, E') 𝓘(ℝ, E') (Subtype.val : W → C) ψ = 0 :=
      funext fun y ↦ mpullback_apply_eq_zero (image_eq_zero_of_notMem_tsupport y.prop)
    have h : (SSet.chainComplexMap (smoothSingularSubcomplexMap (Subtype.val : W → C)
        (contMDiff_subtypeVal (I := 𝓘(ℝ, E')))) (ModuleCat.of ℤ (ULift.{0} ℤ))).f (n + 1) ≫ κ.f (n + 1) ≫
          integrationCochain (R := ℤ) ψ = 0 := by
      rw [SSet.chainComplexMap_f_chainComplexFunctor_map_app_f_assoc,
        integrationCochain_naturality, h0, integrationCochain_zero, Limits.comp_zero]
    simpa using ConcreteCategory.congr_hom h c
  have hι : (integrationCochain (R := ℤ) ψ).hom ((κ.f (n + 1)).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).ιChainComplex
        (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ).hom (((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) • 1))) =
      ((-1 : ℝ) ^ ((n + 1) * (n + 2) / 2)) * σ.integral ψ := by
    have hdown : (((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) • (1 : ULift ℤ)).down =
        (-1 : ℤ) ^ ((n + 1) * (n + 2) / 2) := by simp
    rw [← ConcreteCategory.comp_apply _ (κ.f (n + 1)), SSet.ιChainComplex_chainComplexFunctor_map_app_f,
      ConcreteCategory.comp_apply, integrationCochain_ιChainComplex, uliftIntIso_hom_apply,
      hdown, zsmul_eq_mul]
    simp
  rw [← sub_add_cancel ((((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
      (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles (n + 1)).hom z) (((smoothSingularSubcomplex 𝓘(ℝ, E') C :
        SSet).ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) σ).hom (((-1 : ℤ) ^ ((n + 1) * (n + 2) / 2)) • 1)),
    hbc, map_add, map_add, map_add, map_add, hd, hc, hι,
    σ.integral_eq_integralTopForm o hU hgσ hg ho
      (hψ.integrableTopForm hK (finBasisOfFinrankEq ℝ E' hE'))
      (hsupp.trans (image_mono interior_subset))]
  simp only [add_zero, zero_add]

/-- The period of a closed `(n+1)`-form on the fundamental class of a homological
orientation is the signed integral over the manifold, with sign
`(-1)^((n+1)(n+2)/2)`. -/
@[blueprint "HodgeAtoms.period_fundamentalClass_eq_sign_mul_integralTopForm"]
theorem period_fundamentalClass_eq_sign_mul_integralTopForm (n : ℕ) (hE' : finrank ℝ E' = n + 1)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E') C (Fin (n + 1))) (φ : closedForms 𝓘(ℝ, E') C (n + 1)) :
    closedFormHomologyPeriod φ
      ((uliftIntHomologyIso (TopCat.of C) (n + 1)).hom.hom
        ((o.toHomologicalOrientation hE').fundamentalClass hE')) =
      ((-1 : ℝ) ^ ((n + 1) * (n + 2) / 2)) * integralTopForm o φ.val.val := by
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ (n + 1)
    ((smoothSingularHomologyIso 𝓘(ℝ, E') C (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)).inv.hom
      ((o.toHomologicalOrientation hE').fundamentalClass hE'))
  have hz' : (smoothSingularHomologyIso 𝓘(ℝ, E') C (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)).hom.hom
      ((((smoothSingularSubcomplex 𝓘(ℝ, E') C : SSet).chainComplex
        (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ (n + 1)).hom z) =
      (o.toHomologicalOrientation hE').fundamentalClass hE' := by
    rw [hz, Iso.inv_hom_id_apply]
  rw [← hz', closedFormHomologyPeriod_uliftIntHomologyIso_smoothSingularHomologyIso]
  choose U g hU hgs hg ho hx using
    exists_isOpenEmbedding_isOrientationPreservingAt_fullSimplex o
  have hV (x : C) : IsOpen (g x '' interior (fullSimplex (n + 1))) := by
    have e : g x '' interior (fullSimplex (n + 1)) =
        (g x ∘ ((↑) : U x → EuclideanSpace ℝ (Fin (n + 1)))) '' ((↑) ⁻¹' interior (fullSimplex (n + 1))) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hU x (interior_subset hp)⟩, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p, hp, rfl⟩
    rw [e]
    exact (hg x).isOpenMap _ (isOpen_interior.preimage continuous_subtypeVal)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ g x '' interior (fullSimplex (n + 1)))
    hV fun x _ ↦ mem_iUnion.2 ⟨x, hx x⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E') isClosed_univ
    (fun x : t ↦ g x '' interior (fullSimplex (n + 1))) (fun x ↦ hV x) fun y hy ↦ by simpa using ht hy
  let ψ : t → RoughForm 𝓘(ℝ, E') C ℝ (n + 1) := fun i y ↦ ρ i y • φ.val.val y
  have hφψ : φ.val.val = ∑ i, ψ i := by
    funext y
    rw [Finset.sum_apply, ← Finset.sum_smul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ y),
      one_smul]
  have hψ (i : t) : IsSmoothForm 𝓘(ℝ, E') 1 (ψ i) :=
    (φ.val.isSmoothForm.of_le (by simp)).fun_smul ((ρ i).contMDiff.of_le (by simp))
  have hsupp (i : t) : _root_.tsupport (α := E' [⋀^Fin (n + 1)]→L[ℝ] ℝ) (ψ i) ⊆
      g i '' interior (fullSimplex (n + 1)) :=
    (tsupport_smul_subset_left (α := E' [⋀^Fin (n + 1)]→L[ℝ] ℝ) (ρ i) φ.val.val).trans (hρ i)
  rw [hφψ, integralTopForm_sum o ψ Finset.univ fun i _ ↦ (hψ i).integrableTopForm
      (isClosed_tsupport _).isCompact (finBasisOfFinrankEq ℝ E' hE'),
    integrationCochain_sum ψ Finset.univ fun i _ ↦ (hψ i).of_le (by simp), ModuleCat.hom_sum,
    LinearMap.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (localIntegral n hE' o z
    hz' (hU i) (hgs i) (hg i) (ho i) (hψ i) (hsupp i))

end

section
open TauCeti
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

/-- The Kronecker pairing of the complex de Rham comparison class of the complexification
of a closed real form against the complexification of an integral homology class is the
cast of the real period. -/
@[blueprint "HodgeAtoms.complexDeRhamComparison_period_integralToComplexHomology"]
theorem complexDeRhamComparison_period_integralToComplexHomology
    [FiniteDimensional ℝ E] [T2Space M]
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

end

end HodgeAtoms









