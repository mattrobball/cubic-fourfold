module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison.local_images_source.real_model_normalization.simplex_class_bridge
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Suspension

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular TauCeti SymplecticGeometry
open scoped Simplicial

namespace HodgeAtoms

/-- Weights of a face of a standard simplex at the image of the face map. -/
private lemma tcs_map_succAbove_apply {m : ℕ} (i : Fin (m + 2))
    (τ : Convexity.StdSimplex ℝ (Fin (m + 1))) (j : Fin (m + 1)) :
    (Convexity.StdSimplex.map i.succAbove τ).weights (i.succAbove j) = τ.weights j := by
  exact Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _

/-- The last face of `A ∘ σ` is `B ∘ σ'` translated by `-p`. -/
private lemma tcs_lastFace_apply (n : ℕ)
    (A : (Fin (n + 2) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ∀ v k, A v k = if k = Fin.last (n + 1) then -(∑ j, v j) else v k - v (Fin.last (n + 1)))
    (B : (Fin (n + 1) → ℝ) ≃L[ℝ]
      (ℝ ∙ (EuclideanSpace.basisFun (Fin (n + 2)) ℝ (Fin.last (n + 1))))ᗮ)
    (hB : ∀ w (i : Fin (n + 1)), (B w : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc = w i)
    (τ : Convexity.StdSimplex ℝ (Fin (n + 2))) :
    A (standardAffineSimplex (n + 2) (Convexity.StdSimplex.map (Fin.last (n + 2)).succAbove τ)) =
      (B (standardAffineSimplex (n + 1) τ) : EuclideanSpace ℝ (Fin (n + 2))) -
        EuclideanSpace.basisFun (Fin (n + 2)) ℝ (Fin.last (n + 1)) := by
  have hy : ∀ j : Fin (n + 2), (Convexity.StdSimplex.map (Fin.last (n + 2)).succAbove τ).weights
      j.castSucc = τ.weights j := fun j => by
    rw [← Fin.succAbove_last]; exact tcs_map_succAbove_apply _ τ j
  have hl : (Convexity.StdSimplex.map (Fin.last (n + 2)).succAbove τ).weights (Fin.last (n + 2)) = 0 :=
    stdSimplex_map_succAbove_self_zero (n + 1) (Fin.last (n + 2)) τ
  have hBl : ∀ w, (B w : EuclideanSpace ℝ (Fin (n + 2))) (Fin.last (n + 1)) = 0 := by
    intro w
    have h := (Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)).1 (B w).2
    rwa [EuclideanSpace.basisFun_inner] at h
  ext k
  rw [hA, PiLp.sub_apply]
  induction k using Fin.lastCases with
  | last =>
    rw [if_pos rfl, hBl]
    simp only [standardAffineSimplex, hy, hl, sub_zero, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, if_true]
    rw [τ.total_of_fintype]
    ring
  | cast i =>
    rw [if_neg (Fin.castSucc_ne_last i), hB]
    simp only [standardAffineSimplex, hy, hl, sub_zero, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, if_neg (Fin.castSucc_ne_last i)]

/-- The faces of `A ∘ σ` through its last vertex avoid the open ray through `-p`. -/
private lemma tcs_face_ne_neg (n : ℕ)
    (A : (Fin (n + 2) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ∀ v k, A v k = if k = Fin.last (n + 1) then -(∑ j, v j) else v k - v (Fin.last (n + 1)))
    (y : Convexity.StdSimplex ℝ (Fin (n + 3))) (i : Fin (n + 2))
    (hi : y.weights i.castSucc = 0) (s : ℝ) (hs : 0 < s) :
    s • (-(EuclideanSpace.basisFun (Fin (n + 2)) ℝ (Fin.last (n + 1)))) ≠
      A (standardAffineSimplex (n + 2) y) := by
  intro h
  have hc : ∀ k : Fin (n + 2), y.weights k.castSucc = y.weights (Fin.last (n + 1)).castSucc := by
    intro k
    induction k using Fin.lastCases with
    | last => rfl
    | cast j =>
      have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 2)) => x j.castSucc) h
      simp only [PiLp.smul_apply, PiLp.neg_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
        if_neg (Fin.castSucc_ne_last j), neg_zero, smul_zero] at this
      rw [hA, if_neg (Fin.castSucc_ne_last j)] at this
      simp only [standardAffineSimplex] at this
      linarith
  have h0 : ∀ k : Fin (n + 2), y.weights k.castSucc = 0 := fun k => (hc k).trans ((hc i).symm.trans hi)
  have h1 : y.weights (Fin.last (n + 2)) = 1 := by
    have := y.total_of_fintype
    rw [Fin.sum_univ_castSucc] at this
    simpa only [h0, Finset.sum_const_zero, zero_add] using this
  have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 2)) => x (Fin.last (n + 1))) h
  simp only [PiLp.smul_apply, PiLp.neg_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    if_true, smul_eq_mul] at this
  rw [hA, if_pos rfl] at this
  simp only [standardAffineSimplex, h0, h1, zero_sub, Finset.sum_neg_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, neg_neg] at this
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  push_cast at *
  linarith

/-- The last face of `A ∘ σ` avoids the open ray through `p`. -/
private lemma tcs_lastFace_ne (n : ℕ)
    (A : (Fin (n + 2) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ∀ v k, A v k = if k = Fin.last (n + 1) then -(∑ j, v j) else v k - v (Fin.last (n + 1)))
    (y : Convexity.StdSimplex ℝ (Fin (n + 3))) (hy : y.weights (Fin.last (n + 2)) = 0)
    (s : ℝ) (hs : 0 < s) :
    s • EuclideanSpace.basisFun (Fin (n + 2)) ℝ (Fin.last (n + 1)) ≠
      A (standardAffineSimplex (n + 2) y) := by
  intro h
  have h1 : ∑ k : Fin (n + 2), y.weights k.castSucc = 1 := by
    have := y.total_of_fintype
    rw [Fin.sum_univ_castSucc, hy, add_zero] at this
    exact this
  have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 2)) => x (Fin.last (n + 1))) h
  simp only [PiLp.smul_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply,
    if_true, smul_eq_mul, mul_one] at this
  rw [hA, if_pos rfl] at this
  simp only [standardAffineSimplex, hy, sub_zero, h1] at this
  linarith

/-- Translating a nonzero vector of `(ℝ ∙ p)ᗮ` along `p` stays off the line `ℝ ∙ p`. -/
private lemma tcs_translate_not_mem {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E) (x : ({0}ᶜ : Set (ℝ ∙ p)ᗮ)) (s : ℝ) :
    ((x : (ℝ ∙ p)ᗮ) : E) - s • p ∉ ℝ ∙ p := by
  intro h
  have hx : ((x : (ℝ ∙ p)ᗮ) : E) ∈ ℝ ∙ p := by
    have := Submodule.add_mem _ h (Submodule.smul_mem _ s (Submodule.mem_span_singleton_self p))
    simpa using this
  exact x.property (Subtype.ext (Submodule.disjoint_def.1 (Submodule.orthogonal_disjoint _) _ hx
    (x : (ℝ ∙ p)ᗮ).property))

/-- **The suspension of the standard simplex, on chains.** Let `E = ℝ^{n+2}` (Euclidean), `p` its
last standard basis vector, `G = (ℝ ∙ p)ᗮ`. Let `A : ℝ^{n+2} ≃ E` be the linear map
`A v = (v₀ - v_{n+1}, …, v_n - v_{n+1}, -(v₀ + ⋯ + v_{n+1}))` and `B : ℝ^{n+1} ≃ G` the map with
`(B w)_i = w_i` for `i ≤ n` (last coordinate `0`). Push HodgeConjecture's standard affine
`(n + 2)`-simplex into `(E, E ∖ {0})` by `A` and the standard `(n + 1)`-simplex into
`(G, G ∖ {0})` by `B`. Then the Mayer–Vietoris connecting morphism of the cover of `E ∖ {0}` by
the complements of the open rays through `p` and `-p` sends the boundary of the first class to
`(-1)^n` times the image, under the inclusion `G ∖ {0} ⊆ E ∖ ℝ p`, of the boundary of the second
class (coefficients `ULift ℤ`).

Proof sketch: `A ∘ σ` has vertices `e₀ - e_{n+1}, …, e_n - e_{n+1}, -e_{n+1}` (from the first `n + 2`
vertices) and `(n + 2) p`. Its faces through `(n + 2) p` lie in the complement of the ray through
`-p`; the last face lies in the hyperplane `x_{n+1} = -1` and is `B ∘ σ'` translated by `-p`.
The chain-level formula for the Mayer–Vietoris morphism gives `(-1)^n` times the class of
`∂(B ∘ σ') - p`, and translating back to `G` is a homotopy off the line `ℝ p`. -/
@[blueprint "projective_fundamental_class_comparison_real_model_normalization_tau_ceti_step_suspension"]
theorem realModelNormalizationTauCetiStepSuspension (n : ℕ)
    (A : (Fin (n + 2) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 2)))
    (hA : ∀ v k, A v k = if k = Fin.last (n + 1) then -(∑ j, v j) else v k - v (Fin.last (n + 1)))
    (B : (Fin (n + 1) → ℝ) ≃L[ℝ]
      (ℝ ∙ (EuclideanSpace.basisFun (Fin (n + 2)) ℝ (Fin.last (n + 1))))ᗮ)
    (hB : ∀ w (i : Fin (n + 1)), (B w : EuclideanSpace ℝ (Fin (n + 2))) i.castSucc = w i) :
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 :=
      ⟨EuclideanSpace.basisFun (Fin (n + 2)) ℝ (Fin.last (n + 1)), by simp⟩
    let Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    TopCat.mayerVietorisδ Z (X := TopCat.of ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 2)))))
        (isOpen_complRay p) (isOpen_complRay (-p)) (complRay_union_complRay_neg p) (n + 1) n rfl
        ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin (n + 2)))))).singularHomologyδ
          Z (n + 2) (n + 1) rfl
          (TopPair.singularHomologyMap A.complZeroPairIso.hom Z (n + 2)
            (((puncturedPair ℝ (n + 2)).relClass Z (standardSingularSimplex (n + 2))
              (standardSingularSimplex_faces_avoid_origin (n + 1))).hom (ULift.up 1)))) =
      ((-1 : ℤ) ^ n) •
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).map
          (TopCat.ofHom (complZeroOrthogonalInclusion p))
          ((TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ℝ ∙ (p : EuclideanSpace ℝ (Fin (n + 2))))ᗮ))).singularHomologyδ
            Z (n + 1) n rfl
            (TopPair.singularHomologyMap B.complZeroPairIso.hom Z (n + 1)
              (((puncturedPair ℝ (n + 1)).relClass Z (standardSingularSimplex (n + 1))
                (standardSingularSimplex_faces_avoid_origin n)).hom (ULift.up 1)))) := by
  intro p Z
  classical
  let E := EuclideanSpace ℝ (Fin (n + 2))
  let P := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of E))
  let f := A.complZeroPairIso.hom
  have hσ2 := standardSingularSimplex_faces_avoid_origin (n + 1)
  let c := (TopCat.toSSet.map (TopPair.Hom.fst f)).app _ (standardSingularSimplex (n + 2))
  have hc := TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset _ hσ2 f
  let t : Fin (n + 3) → (TopCat.toSSet.obj P.snd) _⦋n + 1⦌ := fun i => P.liftSimplex _ (hc i)
  have ht : ∀ i, (TopCat.toSSet.obj P.fst).δ i c = (TopCat.toSSet.map P.map).app _ (t i) :=
    fun i => (P.toSSet_map_app_liftSimplex _ (hc i)).symm
  have hL1 := TopPair.relClass_singularHomologyδ (P := P) (R := Z) (σ := c) (hσ := hc) (t := t)
    (ht := ht) n (by simp)
  have hL0 := TopPair.relClass_singularHomologyMap Z (standardSingularSimplex (n + 2)) hσ2 f
  have hval : ∀ i z, ((show ↥({0}ᶜ : Set E) from P.snd.toSSetObjEquiv _ (t i) z) : E) =
      A (standardAffineSimplex (n + 2) (Convexity.StdSimplex.map i.succAbove z)) := by
    intro i z
    have h := congrArg (fun x => (P.fst.toSSetObjEquiv _ x) z) (ht i)
    refine h.symm.trans ?_
    refine (ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply A _).trans ?_
    congr 1
  -- The right side.
  let PG := TopPair.ofSubset ({0}ᶜ : Set (TopCat.of (ℝ ∙ (p : E))ᗮ))
  let g := B.complZeroPairIso.hom
  have hσ1 := standardSingularSimplex_faces_avoid_origin n
  let b := (TopCat.toSSet.map (TopPair.Hom.fst g)).app _ (standardSingularSimplex (n + 1))
  have hb := TopPair.range_toSSetObjEquiv_δ_toSSet_map_app_subset _ hσ1 g
  let r : Fin (n + 2) → (TopCat.toSSet.obj PG.snd) _⦋n⦌ := fun j => PG.liftSimplex _ (hb j)
  have hr : ∀ j, (TopCat.toSSet.obj PG.fst).δ j b = (TopCat.toSSet.map PG.map).app _ (r j) :=
    fun j => (PG.toSSet_map_app_liftSimplex _ (hb j)).symm
  have hrval : ∀ j z, ((show ↥({0}ᶜ : Set (ℝ ∙ (p : E))ᗮ) from PG.snd.toSSetObjEquiv _ (r j) z) :
      (ℝ ∙ (p : E))ᗮ) = B (standardAffineSimplex (n + 1) (Convexity.StdSimplex.map j.succAbove z)) := by
    intro j z
    have h := congrArg (fun x => (PG.fst.toSSetObjEquiv _ x) z) (hr j)
    refine h.symm.trans ?_
    refine (ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply B _).trans ?_
    congr 1
  -- The translation by `-p`.
  have hmem : ∀ (s : ℝ) (x : ({0}ᶜ : Set (ℝ ∙ (p : E))ᗮ)),
      (⟨((x : (ℝ ∙ (p : E))ᗮ) : E) - s • (p : E), fun h0 => tcs_translate_not_mem (p : E) x s
        (by rw [Set.mem_singleton_iff.1 h0]; exact zero_mem _)⟩ : ({0}ᶜ : Set E)) ∈
        complRay p ∩ complRay (-p) :=
    fun s x => mem_complRay_inter_complRay_neg_iff.2 (tcs_translate_not_mem (p : E) x s)
  let Hc : C(unitInterval × ({0}ᶜ : Set (ℝ ∙ (p : E))ᗮ), ↥(complRay p ∩ complRay (-p))) :=
    ⟨fun q => ⟨_, hmem q.1 q.2⟩, by fun_prop⟩
  let T : C(({0}ᶜ : Set (ℝ ∙ (p : E))ᗮ), ↥(complRay p ∩ complRay (-p))) :=
    ⟨fun x => ⟨_, hmem 1 x⟩, by fun_prop⟩
  have hHom : (complZeroOrthogonalInclusion p).Homotopic T :=
    ⟨{ toContinuousMap := Hc
       map_zero_left := fun x => by ext; simp [Hc]
       map_one_left := fun x => by ext; simp [Hc, T] }⟩
  -- The simplices of the cover.
  let X := TopCat.of ↥({0}ᶜ : Set E)
  let PU := TopPair.ofSubset (X := X) (complRay p)
  let PV := TopPair.ofSubset (X := X) (complRay (-p))
  have huR : Set.range (P.snd.toSSetObjEquiv _ (t (Fin.last (n + 2)))) ⊆ Set.range PU.map := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨(show ↥({0}ᶜ : Set E) from P.snd.toSSetObjEquiv _ (t (Fin.last (n + 2))) z),
      mem_complRay_iff.2 ?_⟩, rfl⟩
    intro s hs h
    apply tcs_lastFace_ne n A hA _ (stdSimplex_map_succAbove_self_zero (n + 1) (Fin.last (n + 2)) z)
      s hs
    rw [← hval]
    exact h
  have hvR : ∀ i : Fin (n + 2),
      Set.range (P.snd.toSSetObjEquiv _ (t i.castSucc)) ⊆ Set.range PV.map := by
    intro i
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨(show ↥({0}ᶜ : Set E) from P.snd.toSSetObjEquiv _ (t i.castSucc) z),
      mem_complRay_iff.2 ?_⟩, rfl⟩
    intro s hs h
    apply tcs_face_ne_neg n A hA _ i (stdSimplex_map_succAbove_self_zero (n + 1) i.castSucc z) s hs
    rw [← hval, ← h, coe_neg_sphere]
  let u0 := PU.liftSimplex (t (Fin.last (n + 2))) huR
  let v0 : Fin (n + 2) → (TopCat.toSSet.obj PV.snd) _⦋n + 1⦌ :=
    fun i => PV.liftSimplex (t i.castSucc) (hvR i)
  let w0 : Fin (n + 2) → (TopCat.toSSet.obj (TopCat.of ↥(complRay p ∩ complRay (-p) : Set X))) _⦋n⦌ :=
    fun j => (TopCat.toSSet.map (TopCat.ofHom T)).app _ (r j)
  have hF1 : ∀ j : Fin (n + 2), (TopCat.toSSet.obj P.snd).δ j (t (Fin.last (n + 2))) =
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal
        (complRay p ∩ complRay (-p) : Set X)))).app _ (w0 j) := by
    intro j
    apply (P.snd.toSSetObjEquiv _).injective
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    change ((show ↥({0}ᶜ : Set E) from P.snd.toSSetObjEquiv _ (t (Fin.last (n + 2)))
        (Convexity.StdSimplex.map j.succAbove z)) : E) =
      ((show ↥({0}ᶜ : Set (ℝ ∙ (p : E))ᗮ) from PG.snd.toSSetObjEquiv _ (r j) z) :
        (ℝ ∙ (p : E))ᗮ) - (1 : ℝ) • (p : E)
    rw [hval, hrval, one_smul]
    exact tcs_lastFace_apply n A hA B hB _
  -- The right side, on chains.
  have hL0' := TopPair.relClass_singularHomologyMap Z (standardSingularSimplex (n + 1)) hσ1 g
  have hL1' := TopPair.relClass_singularHomologyδ (P := PG) (R := Z) (σ := b) (hσ := hb) (t := r)
    (ht := hr) _ rfl
  let W := TopCat.of ↥(complRay p ∩ complRay (-p) : Set X)
  let S : Z ⟶ ((TopCat.toSSet.obj P.snd).chainComplex Z).X (n + 1) :=
    ∑ i : Fin (n + 3), (-1 : ℤ) ^ i.val • (TopCat.toSSet.obj P.snd).ιChainComplex (t i)
  have hS : S ≫ ((TopCat.toSSet.obj P.snd).chainComplex Z).d (n + 1) n = 0 :=
    SSetPair.sum_ιChainComplex_comp_d (Q := TopPair.toSSetPair.obj P) Z c t ht n
  let rs : Z ⟶ ((TopCat.toSSet.obj PG.snd).chainComplex Z).X n :=
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • (TopCat.toSSet.obj PG.snd).ιChainComplex (r j)
  have hrs : rs ≫ ((TopCat.toSSet.obj PG.snd).chainComplex Z).d n
      ((ComplexShape.down ℕ).next n) = 0 :=
    SSetPair.sum_ιChainComplex_comp_d (Q := TopPair.toSSetPair.obj PG) Z b r hr _
  have eL : (puncturedPair ℝ (n + 2)).relClass Z (standardSingularSimplex (n + 2)) hσ2 ≫
      TopPair.singularHomologyMap f Z (n + 1 + 1) ≫ P.singularHomologyδ Z (n + 1 + 1) (n + 1) rfl =
      ((TopCat.toSSet.obj P.snd).chainComplex Z).liftCycles S n (by simp) hS ≫
        ((TopCat.toSSet.obj P.snd).chainComplex Z).homologyπ (n + 1) := by
    rw [reassoc_of% hL0]
    exact hL1
  have eR : (puncturedPair ℝ (n + 1)).relClass Z (standardSingularSimplex (n + 1)) hσ1 ≫
      TopPair.singularHomologyMap g Z (n + 1) ≫ PG.singularHomologyδ Z (n + 1) n rfl =
      ((TopCat.toSSet.obj PG.snd).chainComplex Z).liftCycles rs _ rfl hrs ≫
        ((TopCat.toSSet.obj PG.snd).chainComplex Z).homologyπ n := by
    rw [reassoc_of% hL0']
    exact hL1'
  -- The cycle `∑ (-1)^j w0 j` of `U ∩ V`, as the image under `T` of the boundary cycle of `b`.
  let U : Set X := complRay p
  let V : Set X := complRay (-p)
  let Tm : TopCat.toSSet.obj PG.snd ⟶ TopCat.toSSet.obj W := TopCat.toSSet.map (TopCat.ofHom T)
  let iU : TopCat.toSSet.obj (TopCat.of ↥U) ⟶ TopCat.toSSet.obj P.snd :=
    TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U))
  let iV : TopCat.toSSet.obj (TopCat.of ↥V) ⟶ TopCat.toSSet.obj P.snd :=
    TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V))
  let iW : TopCat.toSSet.obj W ⟶ TopCat.toSSet.obj P.snd :=
    TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (U ∩ V)))
  have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal U)) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have : Mono (TopCat.ofHom (ContinuousMap.subtypeVal V)) :=
    (TopCat.mono_iff_injective _).2 Subtype.val_injective
  have : Mono iU := Functor.map_mono TopCat.toSSet (TopCat.ofHom (ContinuousMap.subtypeVal U))
  have : Mono iV := Functor.map_mono TopCat.toSSet (TopCat.ofHom (ContinuousMap.subtypeVal V))
  let ws : Z ⟶ ((TopCat.toSSet.obj W).chainComplex Z).X n :=
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • (TopCat.toSSet.obj W).ιChainComplex (w0 j)
  have hws : rs ≫ (SSet.chainComplexMap Tm Z).f n = ws := by
    simp only [rs, ws, Preadditive.sum_comp, Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f]
    rfl
  let wc : Z ⟶ ((TopCat.toSSet.obj W).chainComplex Z).cycles n :=
    (-1 : ℤ) ^ n • (((TopCat.toSSet.obj PG.snd).chainComplex Z).liftCycles rs _ rfl hrs ≫
      HomologicalComplex.cyclesMap (SSet.chainComplexMap Tm Z) n)
  have hwc : wc ≫ ((TopCat.toSSet.obj W).chainComplex Z).iCycles n = (-1 : ℤ) ^ n • ws := by
    simp only [wc, Preadditive.zsmul_comp, Category.assoc, HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i_assoc, hws]
  have hlast : ((-1 : ℤ) ^ (n + 2) • (TopCat.toSSet.obj P.snd).ιChainComplex (t (Fin.last (n + 2)))) ≫
      ((TopCat.toSSet.obj P.snd).chainComplex Z).d (n + 1) n =
      wc ≫ ((TopCat.toSSet.obj W).chainComplex Z).iCycles n ≫ (SSet.chainComplexMap iW Z).f n := by
    rw [reassoc_of% hwc, Preadditive.zsmul_comp, Preadditive.zsmul_comp, SSet.ιChainComplex_d]
    simp only [ws, Preadditive.sum_comp, Preadditive.zsmul_comp, SSet.ι_chainComplexMap_f, hF1]
    rw [show ((-1 : ℤ) ^ (n + 2)) = (-1) ^ n by ring]
    rfl
  -- The two lifts, in `U` and in `V`.
  have sq := TopCat.isPushout_toSSet_inter_smallSingularSubcomplex (X := X) U V
  let u : Z ⟶ ((TopCat.toSSet.obj (TopCat.of ↥U)).chainComplex Z).X (n + 1) :=
    (-1 : ℤ) ^ (n + 2) • (TopCat.toSSet.obj (TopCat.of ↥U)).ιChainComplex u0
  let v : Z ⟶ ((TopCat.toSSet.obj (TopCat.of ↥V)).chainComplex Z).X (n + 1) :=
    -∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (TopCat.toSSet.obj (TopCat.of ↥V)).ιChainComplex (v0 i)
  have huX : u ≫ (SSet.chainComplexMap iU Z).f (n + 1) =
      (-1 : ℤ) ^ (n + 2) • (TopCat.toSSet.obj P.snd).ιChainComplex (t (Fin.last (n + 2))) := by
    simp only [u, Preadditive.zsmul_comp]
    congr 1
    refine (SSet.ι_chainComplexMap_f (f := iU) (R := Z) (x := u0)).trans ?_
    congr 1
    exact PU.toSSet_map_app_liftSimplex _ huR
  have hvX : v ≫ (SSet.chainComplexMap iV Z).f (n + 1) =
      -∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (TopCat.toSSet.obj P.snd).ιChainComplex (t i.castSucc) := by
    simp only [v, Preadditive.neg_comp, Preadditive.sum_comp, Preadditive.zsmul_comp]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine (SSet.ι_chainComplexMap_f (f := iV) (R := Z) (x := v0 i)).trans ?_
    congr 1
    exact PV.toSSet_map_app_liftSimplex _ (hvR i)
  have hSsplit : S = ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      (TopCat.toSSet.obj P.snd).ιChainComplex (t i.castSucc) +
      (-1 : ℤ) ^ (n + 2) • (TopCat.toSSet.obj P.snd).ιChainComplex (t (Fin.last (n + 2))) := by
    simp only [S]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
  have hWU : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.inter_subset_left (t := V))))) Z).f n ≫
      (SSet.chainComplexMap iU Z).f n = (SSet.chainComplexMap iW Z).f n := by
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp]
    simp only [iU, iW]
    erw [← Functor.map_comp]
    rfl
  have hWV : (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
      (ContinuousMap.inclusion (Set.inter_subset_right (s := U))))) Z).f n ≫
      (SSet.chainComplexMap iV Z).f n = (SSet.chainComplexMap iW Z).f n := by
    rw [← HomologicalComplex.comp_f, ← Functor.map_comp]
    simp only [iV, iW]
    erw [← Functor.map_comp]
    rfl
  have hu : u ≫ ((TopCat.toSSet.obj (TopCat.of ↥U)).chainComplex Z).d (n + 1) n =
      wc ≫ ((TopCat.toSSet.obj W).chainComplex Z).iCycles n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
          (ContinuousMap.inclusion (Set.inter_subset_left (t := V))))) Z).f n := by
    rw [← cancel_mono ((SSet.chainComplexMap iU Z).f n), Category.assoc,
      ← HomologicalComplex.Hom.comm, reassoc_of% huX, hlast, Category.assoc, Category.assoc, hWU]
  have hv : v ≫ ((TopCat.toSSet.obj (TopCat.of ↥V)).chainComplex Z).d (n + 1) n =
      wc ≫ ((TopCat.toSSet.obj W).chainComplex Z).iCycles n ≫
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom
          (ContinuousMap.inclusion (Set.inter_subset_right (s := U))))) Z).f n := by
    rw [← cancel_mono ((SSet.chainComplexMap iV Z).f n), Category.assoc,
      ← HomologicalComplex.Hom.comm, reassoc_of% hvX, Category.assoc, Category.assoc, hWV, ← hlast]
    rw [hSsplit, Preadditive.add_comp] at hS
    rw [Preadditive.neg_comp]
    exact neg_eq_of_add_eq_zero_left ((add_comm _ _).trans hS)
  -- The cycle of small simplices and the Mayer–Vietoris connecting morphism.
  obtain ⟨z, hz⟩ := SSet.exists_cycle_of_chain_lifts Z sq.toCommSq n
    (wc ≫ ((TopCat.toSSet.obj W).chainComplex Z).iCycles n) u v
    (hu.trans (Category.assoc _ _ _).symm) (hv.trans (Category.assoc _ _ _).symm)
  have hδ := SSet.homologyπ_mayerVietorisδ_of_chain_lifts Z sq n z wc u v hz hu hv
  let SX : Z ⟶ ((TopCat.toSSet.obj X).chainComplex Z).X (n + 1) := S
  have hSX : SX ≫ ((TopCat.toSSet.obj X).chainComplex Z).d (n + 1) n = 0 := hS
  have hzS : z ≫ HomologicalComplex.cyclesMap
      (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι Z) (n + 1) =
      ((TopCat.toSSet.obj X).chainComplex Z).liftCycles SX n (by simp) hSX := by
    rw [← cancel_mono (HomologicalComplex.iCycles _ (n + 1))]
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i]
    rw [HomologicalComplex.liftCycles_i, ← reassoc_of% hz]
    simp only [Preadditive.sub_comp, Category.assoc, ← HomologicalComplex.comp_f,
      ← Functor.map_comp, TopCat.toSmallSingularSubcomplex_ι]
    change u ≫ (SSet.chainComplexMap iU Z).f (n + 1) - v ≫ (SSet.chainComplexMap iV Z).f (n + 1) = S
    rw [huX, hvX, hSsplit]
    abel
  have hLHS : z ≫ HomologicalComplex.cyclesMap
      (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι Z) (n + 1) ≫
      ((TopCat.toSSet.obj X).chainComplex Z).homologyπ (n + 1) ≫
      TopCat.mayerVietorisδ Z (X := X) (isOpen_complRay p) (isOpen_complRay (-p))
        (complRay_union_complRay_neg p) (n + 1) n rfl =
      wc ≫ ((TopCat.toSSet.obj W).chainComplex Z).homologyπ n := by
    have hm := TopCat.homologyMap_ι_comp_mayerVietorisδ Z (X := X) (isOpen_complRay p)
      (isOpen_complRay (-p)) (complRay_union_complRay_neg p) (n + 1) n rfl
    rw [← HomologicalComplex.homologyπ_naturality_assoc, hm]
    exact hδ
  have hT : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).map
      (TopCat.ofHom (complZeroOrthogonalInclusion p)) = SSet.homologyMap Tm Z n :=
    ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic Z n hHom
  let MV := TopCat.mayerVietorisδ Z (X := X) (isOpen_complRay p) (isOpen_complRay (-p))
    (complRay_union_complRay_neg p) (n + 1) n rfl
  let Fm := ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj Z).map
    (TopCat.ofHom (complZeroOrthogonalInclusion p))
  let LR := ((TopCat.toSSet.obj PG.snd).chainComplex Z).liftCycles rs _ rfl hrs ≫
    ((TopCat.toSSet.obj PG.snd).chainComplex Z).homologyπ n
  have key : ((TopCat.toSSet.obj X).chainComplex Z).liftCycles SX n (by simp) hSX ≫
        ((TopCat.toSSet.obj X).chainComplex Z).homologyπ (n + 1) ≫ MV =
      ((-1 : ℤ) ^ n) • (((TopCat.toSSet.obj PG.snd).chainComplex Z).liftCycles rs _ rfl hrs ≫
        ((TopCat.toSSet.obj PG.snd).chainComplex Z).homologyπ n ≫ SSet.homologyMap Tm Z n) := by
    rw [HomologicalComplex.homologyπ_naturality, ← reassoc_of% hzS]
    refine hLHS.trans ?_
    simp only [wc, Preadditive.zsmul_comp, Category.assoc]
  have hR : LR ≫ Fm = ((TopCat.toSSet.obj PG.snd).chainComplex Z).liftCycles rs _ rfl hrs ≫
      ((TopCat.toSSet.obj PG.snd).chainComplex Z).homologyπ n ≫ SSet.homologyMap Tm Z n :=
    (congrArg (fun φ => LR ≫ φ) hT).trans (Category.assoc _ _ _)
  have full := (eq_whisker eL MV).trans ((Category.assoc _ _ _).trans (key.trans
    (congrArg (((-1 : ℤ) ^ n) • ·) (hR.symm.trans (eq_whisker eR Fm).symm))))
  exact congrArg (fun φ => φ.hom (ULift.up 1)) full

end HodgeAtoms
