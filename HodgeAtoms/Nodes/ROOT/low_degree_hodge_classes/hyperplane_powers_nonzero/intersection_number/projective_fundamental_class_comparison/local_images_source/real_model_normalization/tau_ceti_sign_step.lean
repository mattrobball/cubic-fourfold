module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.simplex_class_bridge
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.tau_ceti_step_suspension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.SchurComplement

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular TauCeti SymplecticGeometry

namespace HodgeAtoms

set_option maxHeartbeats 1000000 in
/-- The suspension step: if the local orientation of `ℝ^{n+1}` at the origin selected by the
standard basis orientation (Tau Ceti, coefficients `ULift ℤ`) is `(-1) ^ (n (n + 1) / 2)` times
the relative class of HodgeConjecture's standard affine `(n + 1)`-simplex, then the local
orientation of `ℝ^{n+2}` is `(-1) ^ ((n + 1) (n + 2) / 2)` times the class of the standard affine
`(n + 2)`-simplex. -/
@[blueprint "projective_fundamental_class_comparison_real_model_normalization_tau_ceti_step"]
theorem realModelNormalizationTauCetiStep (n : ℕ)
    (ih :
    ((Pi.basisFun ℝ (Fin (n + 1))).orientation.localOrientation
        (Module.finrank_fin_fun ℝ)).val =
      ((-1 : ℤ) ^ (n * (n + 1) / 2)) •
        ((puncturedPair ℝ (n + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
          (standardSingularSimplex (n + 1))
          (standardSingularSimplex_faces_avoid_origin n)).hom (ULift.up 1)) :
    ((Pi.basisFun ℝ (Fin ((n + 1) + 1))).orientation.localOrientation
        (Module.finrank_fin_fun ℝ)).val =
      ((-1 : ℤ) ^ ((n + 1) * ((n + 1) + 1) / 2)) •
        ((puncturedPair ℝ ((n + 1) + 1)).relClass (ModuleCat.of ℤ (ULift.{0} ℤ))
          (standardSingularSimplex ((n + 1) + 1))
          (standardSingularSimplex_faces_avoid_origin (n + 1))).hom (ULift.up 1) := by
  classical
  have hpar : (-1 : ℤ) ^ ((n + 1) * (n + 1 + 1) / 2) =
      -((-1 : ℤ) ^ (n * (n + 1) / 2) * (-1) ^ n) := by
    have h2 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    have hk : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      rw [h2]
      exact Nat.add_mul_div_left (n * (n + 1)) (n + 1) Nat.two_pos
    rw [hk, pow_add, pow_succ]
    ring
  let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let b := EuclideanSpace.basisFun (Fin (n + 2)) ℝ
  -- The map `A : ℝ^{n+2} → E`.
  let A0 : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) :=
    { toFun := fun v k => if k = Fin.last (n + 1) then -(∑ j, v j) else v k - v (Fin.last (n + 1))
      map_add' := by
        intro v w; ext k
        by_cases hk : k = Fin.last (n + 1) <;> simp [hk, Finset.sum_add_distrib] <;> ring
      map_smul' := by
        intro c v; ext k
        by_cases hk : k = Fin.last (n + 1) <;> simp [hk, Finset.mul_sum] <;> ring }
  have hA0 : ∀ v k, A0 v k =
      if k = Fin.last (n + 1) then -(∑ j, v j) else v k - v (Fin.last (n + 1)) :=
    fun _ _ => rfl
  -- The matrix of `A0` is `[[1, -1], [-1, -1]]` in blocks of sizes `n + 1` and `1`; its
  -- determinant is `-1 - (n + 1) = -(n + 2)`.
  have hdet : LinearMap.det A0 < 0 := by
    have hdet' : LinearMap.det A0 = -((n : ℝ) + 2) := by
      rw [← LinearMap.det_toMatrix']
      have hM : LinearMap.toMatrix' A0 =
          Matrix.reindex (finSumFinEquiv : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2))
            (finSumFinEquiv : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2))
            (Matrix.fromBlocks 1 (Matrix.of fun _ _ => (-1 : ℝ)) (Matrix.of fun _ _ => -1)
              (Matrix.of fun _ _ => -1)) := by
        ext i j
        rw [LinearMap.toMatrix'_apply, hA0]
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp [Pi.single_apply, Matrix.one_apply, Fin.castSucc_ne_last,
            (Fin.castSucc_ne_last _).symm]
      rw [hM, Matrix.det_reindex_self, Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]
      simp [Matrix.mul_apply]
      ring
    rw [hdet']
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  let A1 := LinearMap.equivOfDetNeZero A0 hdet.ne
  let eE : (Fin (n + 2) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm
  let A : (Fin (n + 2) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
    A1.toContinuousLinearEquiv.trans eE
  have hA : ∀ v k, A v k =
      if k = Fin.last (n + 1) then -(∑ j, v j) else v k - v (Fin.last (n + 1)) :=
    fun _ _ => rfl
  -- The map `B : ℝ^{n+1} → G`.
  let B : (Fin (n + 1) → ℝ) ≃L[ℝ]
      (ℝ ∙ (EuclideanSpace.basisFun (Fin (n + 2)) ℝ (Fin.last (n + 1))))ᗮ :=
    ((Pi.basisFun ℝ (Fin (n + 1))).equiv b.orthogonalLast.toBasis
      (Equiv.refl _)).toContinuousLinearEquiv
  have hB : ∀ w (i : Fin (n + 1)), (B w : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc = w i := by
    intro w i
    let φ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) i.castSucc).comp
        ((EuclideanSpace.equiv (Fin (n + 2)) ℝ).toLinearMap.comp
          ((Submodule.subtype _).comp B.toLinearEquiv.toLinearMap))
    have hφ : φ = LinearMap.proj i := by
      refine (Pi.basisFun ℝ (Fin (n + 1))).ext fun j => ?_
      have hBj : B (Pi.basisFun ℝ (Fin (n + 1)) j) = b.orthogonalLast.toBasis j := by
        change ((Pi.basisFun ℝ (Fin (n + 1))).equiv b.orthogonalLast.toBasis (Equiv.refl _))
          ((Pi.basisFun ℝ (Fin (n + 1))) j) = _
        rw [Module.Basis.equiv_apply, Equiv.refl_apply]
      simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval]
      erw [hBj]
      rw [OrthonormalBasis.coe_toBasis, Submodule.subtype_apply,
        OrthonormalBasis.coe_orthogonalLast_apply, EuclideanSpace.basisFun_apply]
      simp [Pi.single_apply]
    exact congrArg (fun f : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ => f w) hφ
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = n + 2 :=
    (Module.finrank_eq_card_basis b.toBasis).trans (Fintype.card_fin _)
  have hG : Module.finrank ℝ
      (ℝ ∙ (EuclideanSpace.basisFun (Fin (n + 2)) ℝ (Fin.last (n + 1))))ᗮ = n + 1 :=
    (Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (Fintype.card_fin _)
  -- Orientations.
  have hAo : (Pi.basisFun ℝ (Fin (n + 2))).orientation.map _ A.toLinearEquiv =
      -b.toBasis.orientation := by
    change (Pi.basisFun ℝ (Fin (n + 2))).orientation.map _ (A1.trans eE.toLinearEquiv) = _
    rw [Orientation.map_trans, (Orientation.map_eq_neg_iff_det_neg _ A1 (by simp)).2 hdet,
      Orientation.map_neg, ← Module.Basis.orientation_map]
    congr 2
  have hBo : (Pi.basisFun ℝ (Fin (n + 1))).orientation.map _ B.toLinearEquiv =
      b.orthogonalLast.toBasis.orientation := by
    rw [← Module.Basis.orientation_map]
    change ((Pi.basisFun ℝ (Fin (n + 1))).map ((Pi.basisFun ℝ (Fin (n + 1))).equiv
      b.orthogonalLast.toBasis (Equiv.refl _))).orientation = _
    rw [Module.Basis.map_equiv, Equiv.refl_symm, Module.Basis.reindex_refl]
  have hlocA := Orientation.localOrientation_map A (Pi.basisFun ℝ (Fin (n + 2))).orientation
    (Module.finrank_fin_fun ℝ) hE
  rw [hAo, Orientation.localOrientation_neg] at hlocA
  have hlocB := Orientation.localOrientation_map B (Pi.basisFun ℝ (Fin (n + 1))).orientation
    (Module.finrank_fin_fun ℝ) hG
  rw [hBo] at hlocB
  have hS := realModelNormalizationTauCetiStepSuspension n A hA B hB
  have hL := mayerVietorisδ_singularHomologyδ_localOrientation b (m := n)
  simp only at hS hL
  let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 := ⟨b (Fin.last (n + 1)), by simp⟩
  -- The boundary followed by the Mayer–Vietoris morphism is injective on the local homology of
  -- `E`: through reduced homology, it is the local homology isomorphism of `E` followed by the
  -- inverse of isomorphisms (`SymplecticGeometry`).
  let F := (TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin (n + 2)))))).singularHomologyδ
        Z (n + 2) (n + 1) ≫
      TopCat.mayerVietorisδ Z (X := TopCat.of ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))))
        (isOpen_complRay p) (isOpen_complRay (-p)) (complRay_union_complRay_neg p) (n + 1) n
  have hmono : Mono F := by
    have key := singularHomologyδ_reducedMayerVietorisδ_complRayInterHomotopyEquiv Z b (m := n)
    simp only at key
    erw [← Category.assoc] at key
    have h1 := mono_of_mono_fac key
    change Mono (_ ≫ _)
    rw [← TopCat.reducedMayerVietorisδ_comp_ι]
    erw [← Category.assoc]
    exact mono_comp' h1 (TauCeti.instMonoAppTopCatReducedSingularHomologyι Z n _)
  have hinj := (ModuleCat.mono_iff_injective F).1 hmono
  let incl := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).map
    (TopCat.ofHom (complZeroOrthogonalInclusion p))
  let δG := (TopPair.ofSubset
    ({0}ᶜ : Set (TopCat.of (ℝ ∙ (p : EuclideanSpace ℝ (Fin (n + 2))))ᗮ))).singularHomologyδ
      Z (n + 1) n rfl
  have hL' : F.hom (b.toBasis.orientation.localOrientation hE).val =
      incl.hom (δG.hom (b.orthogonalLast.toBasis.orientation.localOrientation hG).val) := by
    erw [ModuleCat.comp_apply]
    exact hL
  have hS' : F.hom (TopPair.singularHomologyMap A.complZeroPairIso.hom Z (n + 2)
      (((puncturedPair ℝ (n + 2)).relClass Z (standardSingularSimplex (n + 2))
        (standardSingularSimplex_faces_avoid_origin (n + 1))).hom (ULift.up 1))) =
      ((-1 : ℤ) ^ n) • incl.hom (δG.hom (TopPair.singularHomologyMap B.complZeroPairIso.hom Z (n + 1)
        (((puncturedPair ℝ (n + 1)).relClass Z (standardSingularSimplex (n + 1))
          (standardSingularSimplex_faces_avoid_origin n)).hom (ULift.up 1)))) := by
    erw [ModuleCat.comp_apply]
    exact hS
  have e1 : (b.orthogonalLast.toBasis.orientation.localOrientation hG).val =
      ((-1 : ℤ) ^ (n * (n + 1) / 2)) • TopPair.singularHomologyMap B.complZeroPairIso.hom Z (n + 1)
        (((puncturedPair ℝ (n + 1)).relClass Z (standardSingularSimplex (n + 1))
          (standardSingularSimplex_faces_avoid_origin n)).hom (ULift.up 1)) := by
    have h := congrArg Subtype.val hlocB
    have h' := LocalOrientation.coe_map
      ((Pi.basisFun ℝ (Fin (n + 1))).orientation.localOrientation (Module.finrank_fin_fun ℝ))
      B.complZeroPairIso
    refine h.trans (h'.trans ?_)
    rw [ih, map_zsmul]
  have e2 : (b.toBasis.orientation.localOrientation hE).val =
      ((-1 : ℤ) ^ (n * (n + 1) / 2) * (-1) ^ n) •
        TopPair.singularHomologyMap A.complZeroPairIso.hom Z (n + 2)
          (((puncturedPair ℝ (n + 2)).relClass Z (standardSingularSimplex (n + 2))
            (standardSingularSimplex_faces_avoid_origin (n + 1))).hom (ULift.up 1)) := by
    apply hinj
    rw [map_zsmul, hL', hS', e1, map_zsmul δG.hom]
    erw [map_zsmul incl.hom]
    have hsign : ∀ {M : Type} [AddCommGroup M] (y : M), ((-1 : ℤ) ^ (n * (n + 1) / 2)) • y =
        ((-1 : ℤ) ^ (n * (n + 1) / 2) * (-1) ^ n) • ((-1 : ℤ) ^ n • y) := by
      intro M _ y
      rw [smul_smul, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    exact hsign _
  apply (TopPair.singularHomologyMapIso Z A.complZeroPairIso (n + 2)).toLinearEquiv.injective
  change TopPair.singularHomologyMap A.complZeroPairIso.hom Z (n + 2) _ =
    TopPair.singularHomologyMap A.complZeroPairIso.hom Z (n + 2) _
  rw [map_zsmul, ← LocalOrientation.coe_map, ← hlocA, LocalOrientation.coe_neg, e2, hpar]
  have hneg : ∀ {M : Type} [AddCommGroup M] (c : ℤ) (y : M), -(c • y) = (-c) • y :=
    fun c y => (neg_smul c y).symm
  exact hneg _ _

end HodgeAtoms
